import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cylindrical construction on actual Minkowski space. No QFT axiom is added. -/
namespace Cylinder285
open Set

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev M := ℝ × E

def Cyl (c : E) (T a : ℝ) : Set M :=
  {p | |p.1| < T ∧ ‖p.2 - c‖ < a}

def K (c : E) (r : ℝ) : Set M :=
  {p | |p.1| + ‖p.2 - c‖ < r}

def Apart (d : ℝ) (A B : Set M) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, |p.1 - q.1| < ‖p.2 - q.2‖ ∧ d^2 ≤ ‖p.2 - q.2‖^2 - (p.1-q.1)^2

theorem cylOpen (c : E) (T a : ℝ) : IsOpen (Cyl c T a) := by
  exact (isOpen_lt (continuous_fst.abs) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const)

theorem cylNonempty (c : E) {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    (Cyl c T a).Nonempty := by
  exact ⟨(0,c), by simpa [Cyl] using And.intro hT ha⟩

theorem inclusion {c b : E} {r R : ℝ} (h : ‖c-b‖ ≤ R-r) :
    K c r ⊆ K b R := by
  rintro p hp
  have ha := norm_sub_le_norm_sub_add_norm_sub p.2 c b
  change |p.1| + ‖p.2 - c‖ < r at hp
  change |p.1| + ‖p.2 - b‖ < R
  linarith

theorem fronts {c b : E} {T a g : ℝ} (hcb : 2*(T+a) + g ≤ ‖c-b‖)
    {p q : M} (hp : p ∈ Cyl c T a) (hq : q ∈ Cyl b T a) :
    |p.1-q.1| < 2*T ∧ 2*T+g < ‖p.2-q.2‖ := by
  rcases hp with ⟨pt,px⟩
  rcases hq with ⟨qt,qx⟩
  constructor
  · rw [abs_lt] at pt qt ⊢
    constructor <;> linarith
  · have h₁ := norm_sub_le_norm_sub_add_norm_sub c p.2 b
    have h₂ := norm_sub_le_norm_sub_add_norm_sub p.2 q.2 b
    rw [norm_sub_rev c p.2] at h₁
    linarith

theorem apart {c b : E} {T a g d : ℝ} (hg : 0 < g)
    (hcb : 2*(T+a) + g ≤ ‖c-b‖) (hd : d^2 ≤ 4*T*g + g^2) :
    Apart d (Cyl c T a) (Cyl b T a) := by
  intro p hp q hq
  obtain ⟨ht,hx⟩ := fronts hcb hp hq
  have ht0 := abs_nonneg (p.1-q.1)
  have htx : (p.1-q.1)^2 ≤ (2*T)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ ht0 ht.le 2
  have hxx : (2*T+g)^2 ≤ ‖p.2-q.2‖^2 := pow_le_pow_left₀ (by linarith) hx.le 2
  exact ⟨by linarith, by linarith⟩

noncomputable def center (e : E) (R g : ℝ) : E := (R+g/2) • e

theorem centerDist {e : E} (he : ‖e‖ = 1) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 < g) :
    ‖center e R g - center (-e) R g‖ = 2*R + g := by
  simp only [center, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, he,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R + g/2 + (R + g/2) by linarith)]
  ring

theorem nested {e : E} (he : ‖e‖ = 1) {R r : ℝ} (hr : r ≤ R) (g : ℝ) :
    K (center e r g) r ⊆ K (center e R g) R := by
  apply inclusion
  rw [center, center, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonpos]
  · linarith
  · linarith

theorem geometry {e : E} (he : ‖e‖ = 1) {r g a : ℝ} (hr : 0 < r)
    (hg : 0 < g) (ha : 0 < a) (d : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∃ c b : E,
      Apart d (Cyl c T a) (Cyl b T a) ∧
      K (center e r g) r ⊆ K c (T+a) ∧
      K (center (-e) r g) r ⊆ K b (T+a) := by
  let T := max r (d^2/(4*g))
  have h₁ : r ≤ T := le_max_left _ _
  have h₂ : d^2/(4*g) ≤ T := le_max_right _ _
  have h₃ := (div_le_iff₀ (by positivity : 0 < 4*g)).mp h₂
  refine ⟨T, by linarith, center e (T+a) g, center (-e) (T+a) g, ?_, ?_, ?_⟩
  · apply apart hg (centerDist he (by linarith : 0 ≤ T+a) hg).ge
    linarith [sq_nonneg g]
  · exact nested he (by linarith) g
  · exact nested (by simpa using he : ‖-e‖ = 1) (by linarith) g

/-- For CHSH the additional inputs are the finite tube identity
and a fixed small-gap violation. -/
theorem reduction (P : Set M → Set M → Prop)
    (mono : ∀ {A B C D : Set M}, A ⊆ C → B ⊆ D → P A B → P C D)
    (tube : ∀ c b : E, ∀ T a : ℝ, 0 < T → 0 < a →
      P (K c (T+a)) (K b (T+a)) → P (Cyl c T a) (Cyl b T a))
    (seed : ∃ (e : E) (r g : ℝ), ‖e‖ = 1 ∧ 0 < r ∧ 0 < g ∧
      P (K (center e r g) r) (K (center (-e) r g) r))
    {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃ A B : Set M, IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
      Apart d A B ∧ P A B := by
  obtain ⟨e,r,g,he,hr,hg,hP⟩ := seed
  obtain ⟨T,hT,c,b,hsep,h₁,h₂⟩ := geometry he hr hg ha d
  exact ⟨Cyl c T a, Cyl b T a, cylOpen _ _ _, cylNonempty _ hT ha, cylOpen _ _ _,
    cylNonempty _ hT ha, hsep, tube c b T a hT ha (mono h₁ h₂ hP)⟩

theorem growth {d h H u x : ℝ} (hh : 0 < h) (hu : 0 ≤ u)
    (huH : u ≤ H) (hux : u < x) (hgap : x-u ≤ h)
    (hd : d^2 ≤ x^2-u^2) : (d^2-h^2)/(2*h) ≤ H := by
  rw [div_le_iff₀ (by positivity)]
  have h₁ : x^2 ≤ (u+h)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_right huH hh.le]

#print axioms cylOpen
#print axioms cylNonempty
#print axioms inclusion
#print axioms fronts
#print axioms apart
#print axioms centerDist
#print axioms nested
#print axioms geometry
#print axioms reduction
#print axioms growth

end Cylinder285
