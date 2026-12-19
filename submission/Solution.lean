import Mathlib

/-!
# PC-285. A violation at arbitrary positive minimum spacelike interval

This proof constructs a cyclic Weyl representation and compact smooth smearing
functions explicitly. The measurements are finite polynomials in Weyl unitaries.
The two spacetime regions are slabs with a finite time span.

The initial definitions follow Physics Commons (OpenRSI-Physics), problem PC-285.
https://openrsi.foundation/openrsi-physics/#commons/p/PC-285
Original question: IQOQI Vienna, Open Quantum Problem 12.
-/

-- Official

open scoped InnerProductSpace ComplexConjugate

abbrev Spacetime : Type := ℝ × EuclideanSpace ℝ (Fin 3)

def SpacelikeSeparatedAtLeast (d : ℝ) (O₁ O₂ : Set Spacetime) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, |x.1 - y.1| < ‖x.2 - y.2‖ ∧ d ^ 2 ≤ ‖x.2 - y.2‖ ^ 2 - (x.1 - y.1) ^ 2

def RealTestFunction : Type :=
  {F : Spacetime → ℝ // ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F}

instance : Add RealTestFunction where
  add F G := ⟨F.1 + G.1, F.2.1.add G.2.1, F.2.2.add G.2.2⟩

noncomputable def dispersion (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (m ^ 2 + ‖p‖ ^ 2)

noncomputable def oneParticle (m : ℝ) (F : RealTestFunction)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x : Spacetime,
    Complex.exp (Complex.I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) * (F.1 x : ℂ)

noncomputable def oneParticleInner (m : ℝ) (F G : RealTestFunction) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), conj (oneParticle m F p) * oneParticle m G p *
    ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)

structure FreeFieldVacuum (m : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
    weyl : RealTestFunction → (H →L[ℂ] H)
    vacuum : H
    weyl_mem_unitary : ∀ F, weyl F ∈ unitary (H →L[ℂ] H)
    weyl_mul : ∀ F G, weyl F * weyl G =
    Complex.exp (-(Complex.I * ((oneParticleInner m F G).im : ℂ))) • weyl (F + G)
    vacuum_norm : ‖vacuum‖ = 1
    vacuum_weyl : ∀ F, ⟪vacuum, weyl F vacuum⟫_ℂ =
    ((Real.exp (-((oneParticleInner m F F).re / 2)) : ℝ) : ℂ)
    cyclic : (Submodule.span ℂ (Set.range fun F => weyl F vacuum)).topologicalClosure = ⊤

noncomputable def commutantOf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' := by simp

noncomputable def generatedVNA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H :=
  (commutantOf S).commutant

noncomputable def localAlgebra {m : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FreeFieldVacuum m H) (O : Set Spacetime) : VonNeumannAlgebra H :=
  generatedVNA {T | ∃ F : RealTestFunction, tsupport F.1 ⊆ O ∧ T = V.weyl F}

noncomputable def chshVacuumValue {m : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : FreeFieldVacuum m H)
    (A₀ A₁ B₀ B₁ : H →L[ℂ] H) : ℝ :=
  (⟪V.vacuum, (A₀ * B₀) V.vacuum⟫_ℂ + ⟪V.vacuum, (A₀ * B₁) V.vacuum⟫_ℂ +
    ⟪V.vacuum, (A₁ * B₀) V.vacuum⟫_ℂ - ⟪V.vacuum, (A₁ * B₁) V.vacuum⟫_ℂ).re

-- Test

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace

namespace PC285

abbrev PSpace := EuclideanSpace ℝ (Fin 3)
abbrev ShellSpace := Lp ℂ 2 (volume : Measure PSpace)
def scale (a : ℝ) (F : RealTestFunction) : RealTestFunction :=
  ⟨fun x => a * F.1 x, contDiff_const.mul F.2.1,
    F.2.2.mul_left (f := fun _ => a)⟩

@[simp] theorem scale_apply (a : ℝ) (F : RealTestFunction) (x : Spacetime) :
    (scale a F).1 x = a * F.1 x := rfl
@[simp] theorem test_add_apply (F G : RealTestFunction) (x : Spacetime) :
    (F + G).1 x = F.1 x + G.1 x := rfl

def weight (m : ℝ) (p : PSpace) : ℝ := 1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p)
def shellFn (m : ℝ) (F : RealTestFunction) (p : PSpace) : ℂ :=
  oneParticle m F p * (Real.sqrt (weight m p) : ℂ)

end PC285
end

-- Planar

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology FourierTransform InnerProductSpace ComplexConjugate
namespace PC285

structure Cut where
  val : ℝ → ℝ
  sm : ContDiff ℝ ∞ val
  cp : HasCompactSupport val

instance : CoeFun Cut (fun _ => ℝ → ℝ) := ⟨Cut.val⟩
def Cut.ft (f : Cut) (p : ℝ) : ℂ := 𝓕 (fun x : ℝ => (f x : ℂ)) p
def omega (m p : ℝ) : ℝ := Real.sqrt (m^2+p^2)

inductive Planar
  | atom (f g : Cut)
  | move (s y : ℝ) (A : Planar)
  | sum (A B : Planar)
  | mul (a : ℝ) (A : Planar)

def Planar.val : Planar → ℝ → ℝ → ℝ
  | .atom f g, t, x => f t * g x
  | .move s y A, t, x => A.val (t-s) (x-y)
  | .sum A B, t, x => A.val t x + B.val t x
  | .mul a A, t, x => a * A.val t x

def Planar.ft : Planar → ℝ → ℝ → ℂ
  | .atom f g, r, p => f.ft (-r) * g.ft p
  | .move s y A, r, p => Complex.exp (I * ((2*π*(s*r-y*p) : ℝ) : ℂ)) * A.ft r p
  | .sum A B, r, p => A.ft r p + B.ft r p
  | .mul a A, r, p => (a : ℂ) * A.ft r p

def Planar.onShell (A : Planar) (m p : ℝ) : ℂ := A.ft (omega m p) p

def Planar.fits (A : Planar) (a b : ℝ) : Prop :=
  ∀ t x : ℝ, A.val t x ≠ 0 → |t| ≤ a ∧ b ≤ x

def planeCost (m : ℝ) (F : ℝ → ℂ) : ℝ :=
  ∫ p : ℝ, ‖F p‖^2 / omega m p

def planePair (m : ℝ) (F G : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ, conj (F p) * G p / (omega m p : ℂ)

end PC285
end

-- Cartesian

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Cartesian

abbrev Vec2 := ℝ × ℝ
abbrev Vec3 := ℝ × Vec2

def split : PSpace ≃ᵐ Vec3 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))

theorem split_vol : MeasurePreserving split := by
  let ha := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let hb := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let hc := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hc).comp (hb.comp ha)

theorem split_def (x : PSpace) : split x = (x 0,x 1,x 2) := by rfl
theorem back_def (x : Vec3) :
    ((split.symm x) 0,(split.symm x) 1,(split.symm x) 2) = x := by
  rw [← split_def, MeasurableEquiv.apply_symm_apply]

theorem sq_norm (x : PSpace) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

theorem prod_dot (x p : PSpace) :
    ⟪p,x⟫_ℝ = x 0 * p 0 + x 1 * p 1 + x 2 * p 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, add_assoc]

def regroup : Spacetime ≃ᵐ Vec2 × Vec2 :=
  ((MeasurableEquiv.refl ℝ).prodCongr split).trans MeasurableEquiv.prodAssoc.symm

theorem regroup_vol : MeasurePreserving regroup := by
  exact (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Vec2)).symm.comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod split_vol)

theorem reg_def (x : Spacetime) : regroup x = ((x.1,x.2 0),(x.2 1,x.2 2)) := by rfl

end Cartesian

end PC285
end

-- AxisScale

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Cartesian

def sgn (σ : ℝ) (_hσ : |σ| = 1) : ℝ ≃ᵐ ℝ :=
  if σ = 1 then MeasurableEquiv.refl _ else MeasurableEquiv.neg _

theorem sgn_val (σ : ℝ) (hσ : |σ| = 1) (p : ℝ) : sgn σ hσ p = σ * p := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with h|h
  · subst σ; simp [sgn]
  · subst σ; norm_num [sgn]

theorem sgn_vol (σ : ℝ) (hσ : |σ| = 1) : MeasurePreserving (sgn σ hσ) := by
  unfold sgn
  split_ifs
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg _

theorem flip_integral (σ : ℝ) (hσ : |σ| = 1) (f : Vec2 → ℂ) :
    (∫ z : Vec2, f (z.1,σ*z.2)) = ∫ z : Vec2, f z := by
  have h : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (sgn σ hσ)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (sgn_vol σ hσ)
  rw [← h.integral_comp' f]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change f (z.1,σ*z.2) = f (z.1,sgn σ hσ z.2)
  rw [sgn_val]

theorem scale_integral (f : Vec2 → ℂ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ z : Vec2, f (z.1/a,z.2/a)) = (a:ℂ)^2 * ∫ z : Vec2, f z := by
  have hh := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Vec2) f ha
  simpa only [Vec2, smul_eq_mul, Module.finrank_prod, Module.finrank_self,
    Complex.real_smul, Complex.ofReal_pow, show (1:ℕ)+1=2 by rfl,
    div_eq_mul_inv, mul_comm _ a⁻¹, Prod.smul_def] using hh

end Cartesian

end PC285
end

-- PaperLift

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Real Topology
namespace PC285

theorem Planar.val_smooth (A : Planar) {t x : Spacetime → ℝ}
    (ht : ContDiff ℝ ∞ t) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z => A.val (t z) (x z)) := by
  induction A generalizing t x with
  | atom f g => exact (f.sm.comp ht).mul (g.sm.comp hx)
  | move s y A ih => exact ih (ht.sub contDiff_const) (hx.sub contDiff_const)
  | sum A B ih ij => exact (ih ht hx).add (ij ht hx)
  | mul c A ih => exact contDiff_const.mul (ih ht hx)

theorem Planar.val_compact (A : Planar) :
    HasCompactSupport (fun z : ℝ × ℝ => A.val z.1 z.2) := by
  induction A with
  | atom f g =>
    apply HasCompactSupport.of_support_subset_isCompact (IsCompact.prod f.cp g.cp)
    rintro ⟨t,x⟩ h
    change f t * g x ≠ 0 at h
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  | move s y A ih =>
    apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (f := fun z : ℝ × ℝ => z+(s,y)) ih (by fun_prop))
    rintro ⟨t,x⟩ h
    exact ⟨(t,x)-(s,y), subset_tsupport _ h, sub_add_cancel _ _⟩
  | sum A B ih ij => exact ih.add ij
  | mul c A ih => exact ih.mul_left (f := fun _ => c)

def liftVal (A : Planar) (g : Cut) (σ l : ℝ) (z : Spacetime) : ℝ :=
  l / (2*π)^4 * A.val (z.1/(2*π)) (σ * (z.2 0/(2*π))) *
    g (l * z.2 1/(2*π)) * g (l * z.2 2/(2*π))

theorem liftVal_smooth (A : Planar) (g : Cut) (σ l : ℝ) :
    ContDiff ℝ ∞ (liftVal A g σ l) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun z : Spacetime => z.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd (E := ℝ))
  have hg (i : Fin 3) : ContDiff ℝ ∞ (fun z : Spacetime => g (l * z.2 i/(2*π))) :=
    g.sm.comp ((contDiff_const.mul (h i)).div_const _)
  have ha := A.val_smooth (contDiff_fst.div_const (2*π))
    ((contDiff_const (c := σ)).mul ((h 0).div_const (2*π)))
  exact ((contDiff_const.mul ha).mul (hg 1)).mul (hg 2)


theorem liftVal_compact (A : Planar) (g : Cut) (σ l : ℝ) (hs : σ ≠ 0) (hl : 0 < l) :
    HasCompactSupport (liftVal A g σ l) := by
  let J : (ℝ × ℝ) × ℝ × ℝ → Spacetime := fun z =>
    (z.1.1 * (2*π), WithLp.toLp 2 ![z.1.2 * (2*π) / σ, z.2.1 * (2*π) / l, z.2.2 * (2*π) / l])
  have hj : Continuous J := by
    apply Continuous.prodMk (by fun_prop)
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image (IsCompact.prod A.val_compact (IsCompact.prod g.cp g.cp)) hj)
  rintro ⟨t,x⟩ h
  change liftVal A g σ l (t,x) ≠ 0 at h
  simp only [liftVal] at h
  refine ⟨((t/(2*π), σ * (x 0/(2*π))), l * x 1/(2*π), l * x 2/(2*π)), ?_, ?_⟩
  · exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
      subset_tsupport _ (right_ne_zero_of_mul h)⟩
  · have hp := Real.pi_pos
    apply Prod.ext
    · simp only [J]
      field_simp
    · ext i
      fin_cases i <;> simp [J] <;> field_simp

def liftTest (A : Planar) (g : Cut) (σ l : ℝ) (hs : σ ≠ 0) (hl : 0 < l) :
    RealTestFunction :=
  ⟨liftVal A g σ l, liftVal_smooth A g σ l, liftVal_compact A g σ l hs hl⟩

theorem liftTest_apply (A : Planar) (g : Cut) (σ l : ℝ) (hs : σ ≠ 0) (hl : 0 < l)
    (z : Spacetime) :
    (liftTest A g σ l hs hl).1 z =
      l / (2*π)^4 * A.val (z.1/(2*π)) (σ * (z.2 0/(2*π))) *
      g (l * z.2 1/(2*π)) * g (l * z.2 2/(2*π)) := rfl


def slab (a c σ : ℝ) : Set Spacetime := {z | |z.1| < a ∧ c < σ * z.2 0}

theorem slab_open (a c σ : ℝ) : IsOpen (slab a c σ) := by
  have h : Continuous (fun z : Spacetime => z.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul h))

theorem slab_nonempty {a c σ : ℝ} (ha : 0 < a) (hs : σ ≠ 0) :
    (slab a c σ).Nonempty := by
  refine ⟨(0, WithLp.toLp 2 (fun _ : Fin 3 => (c+1)/σ)), ?_, ?_⟩
  · simpa using ha
  · change c < σ * ((c+1)/σ)
    rw [mul_div_cancel₀ _ hs]
    linarith

theorem slab_contains {a c b T σ l : ℝ} (A : Planar) (g : Cut) (hs : σ ≠ 0)
    (hl : 0 < l) (hfit : A.fits (b/4+T) (b/2+T))
    (ha : 2*π*(b/4+T) < a) (hc : c < 2*π*(b/2+T)) :
    tsupport (liftTest A g σ l hs hl).1 ⊆ slab a c σ := by
  let K : Set Spacetime :=
    {z | |z.1| ≤ 2*π*(b/4+T) ∧ 2*π*(b/2+T) ≤ σ * z.2 0}
  have h : Continuous (fun z : Spacetime => z.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
  have hk : IsClosed K := (isClosed_le continuous_fst.abs continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul h))
  have hu : Function.support (liftTest A g σ l hs hl).1 ⊆ K := by
    intro z hz
    rw [Function.mem_support, liftTest_apply] at hz
    have hz' := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
    obtain ⟨ht, hx⟩ := hfit _ _ hz'
    have hp : 0 < 2*π := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm _ (2*π)] at ht
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm _ (2*π)] at hx
    exact ⟨ht, hx⟩
  exact (closure_minimal hu hk).trans (fun _ hz =>
    ⟨lt_of_le_of_lt hz.1 ha, lt_of_lt_of_le hc hz.2⟩)


theorem slab_distance {d a c : ℝ} (ha : 0 < a) (hac : a < c)
    (hgap : d^2 ≤ (2*c)^2 - (2*a)^2) :
    SpacelikeSeparatedAtLeast d (slab a c (-1)) (slab a c 1) := by
  intro x hx y hy
  have ht : |x.1-y.1| < 2*a := by
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith only [hx.1, hy.1])
  have hx0 : c < -x.2 0 := by simpa using hx.2
  have hy0 : c < y.2 0 := by simpa using hy.2
  have hs : 2*c ≤ ‖x.2-y.2‖ := by
    apply le_trans _ (PiLp.norm_apply_le (x.2-y.2) 0)
    change 2*c ≤ ‖x.2 0 - y.2 0‖
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (show 2*c ≤ y.2 0 - x.2 0 by linarith).trans (le_abs_self _)
  refine ⟨by linarith only [ht, hs, hac], ?_⟩
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
  rw [sq_abs] at hx2
  exact hgap.trans (sub_le_sub (pow_le_pow_left₀ (by linarith) hs 2) hx2)

theorem choose_slabs (d b : ℝ) (hd : 0 < d) (hb : 0 < b) :
    ∃ (T : ℝ) (L R : Set Spacetime), 0 < T ∧
      IsOpen L ∧ L.Nonempty ∧ IsOpen R ∧ R.Nonempty ∧
      SpacelikeSeparatedAtLeast d L R ∧
      ∀ (A : Planar) (g : Cut) (l : ℝ) (hl : 0 < l), A.fits (b/4+T) (b/2+T) →
      tsupport (liftTest A g (-1) l (by norm_num) hl).1 ⊆ L ∧
      tsupport (liftTest A g 1 l one_ne_zero hl).1 ⊆ R := by
  let T := d^2 / b
  let a := 2*π*(b/4+T) + b/4
  let c := a + b/4
  have ht : 0 < T := by unfold T; positivity
  have ha : 0 < a := by unfold a; positivity
  have hac : a < c := by unfold c; linarith
  have hπb := mul_lt_mul_of_pos_right Real.pi_gt_three hb
  have hπt := mul_lt_mul_of_pos_right Real.pi_gt_three ht
  have h1 : 2*π*(b/4+T) < a := by unfold a; linarith
  have h2 : c < 2*π*(b/2+T) := by unfold c a; linarith
  have h3 : T ≤ c+a := by unfold c a; linarith
  have hgap : d^2 ≤ (2*c)^2 - (2*a)^2 := by
    calc
      _ = b * T := by unfold T; field_simp
      _ ≤ b * (c+a) := mul_le_mul_of_nonneg_left h3 hb.le
      _ = _ := by unfold c; ring
  refine ⟨T, slab a c (-1), slab a c 1, ht, slab_open _ _ _,
    slab_nonempty ha (by norm_num), slab_open _ _ _, slab_nonempty ha one_ne_zero,
    slab_distance ha hac hgap, ?_⟩
  intro A g l hl hfit
  exact ⟨slab_contains A g _ hl hfit h1 h2, slab_contains A g _ hl hfit h1 h2⟩

end PC285
end

-- PlanarIntegral

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Xform

def char (y : ℝ) := Complex.exp (I * ((2*π*y : ℝ) : ℂ))

theorem char_add (x y : ℝ) : char (x+y) = char x * char y := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def solo (f : Cut) (p x : ℝ) := char (-(x*p)) * (f x : ℂ)
def flat (A : Planar) (r p : ℝ) (z : ℝ × ℝ) :=
  char (z.1*r-z.2*p) * (A.val z.1 z.2 : ℂ)

theorem solo_int (f : Cut) (p : ℝ) : Integrable (solo f p) := by
  have hc : Continuous (solo f p) := by
    have hf := f.sm.continuous
    unfold solo char
    fun_prop
  have hs : HasCompactSupport (fun x => (f x : ℂ)) :=
    f.cp.comp_left (g := Complex.ofReal) (by simp)
  exact hc.integrable_of_hasCompactSupport (hs.mul_left (f := fun x => char (-(x*p))))

theorem solo_ft (f : Cut) (p : ℝ) : (∫ x : ℝ, solo f p x) = f.ft p := by
  rw [Cut.ft,Real.fourier_real_eq]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [solo,char,Circle.smul_def,Real.fourierChar_apply]
  rw [mul_comm I, smul_eq_mul]

theorem flat_atom (f g : Cut) (r p : ℝ) :
    flat (.atom f g) r p = fun z : ℝ × ℝ => solo f (-r) z.1 * solo g p z.2 := by
  funext z
  simp only [flat,Planar.val,solo,Complex.ofReal_mul]
  rw [show z.1*r-z.2*p = -(z.1*(-r)) + -(z.2*p) by ring,char_add]
  ring

theorem flat_move (A : Planar) (r p s y : ℝ) :
    flat (.move s y A) r p = fun z => char (s*r-y*p) * flat A r p (z-(s,y)) := by
  funext z
  simp only [flat,Planar.val,Prod.fst_sub,Prod.snd_sub]
  rw [← mul_assoc, ← char_add]
  congr 2
  ring


theorem flat_sum (A B : Planar) (r p : ℝ) :
    flat (.sum A B) r p = fun z => flat A r p z + flat B r p z := by
  funext z
  simp only [flat, Planar.val, Complex.ofReal_add, mul_add]

theorem flat_mul (A : Planar) (r p a : ℝ) :
    flat (.mul a A) r p = fun z => (a : ℂ) * flat A r p z := by
  funext z
  simp only [flat, Planar.val, Complex.ofReal_mul]
  ring

theorem flat_int (A : Planar) (r p : ℝ) : Integrable (flat A r p) := by
  induction A with
  | atom f g =>
    rw [flat_atom]
    exact (solo_int f _).mul_prod (solo_int g _)
  | move s y A ih =>
    rw [flat_move]
    exact (ih.comp_sub_right (s,y)).const_mul _
  | sum A B ha hb =>
    rw [flat_sum]
    exact ha.add hb
  | mul a A ih =>
    rw [flat_mul]
    exact ih.const_mul _

theorem flat_ft (A : Planar) (r p : ℝ) :
    (∫ z : ℝ × ℝ, flat A r p z) = A.ft r p := by
  induction A with
  | atom f g =>
    rw [flat_atom, Measure.volume_eq_prod, integral_prod_mul, solo_ft, solo_ft, Planar.ft]
  | move s y A ih =>
    rw [flat_move, integral_const_mul, integral_sub_right_eq_self, ih]
    rfl
  | sum A B ha hb =>
    rw [flat_sum, integral_add (flat_int A _ _) (flat_int B _ _), ha, hb, Planar.ft]
  | mul a A ih =>
    rw [flat_mul, integral_const_mul, ih, Planar.ft]
end Xform

end PC285
end

-- PlanarBasic

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology FourierTransform SchwartzMap ComplexConjugate

namespace PC285

def Cut.schwartz (f : Cut) : 𝓢(ℝ, ℂ) :=
  (f.cp.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.sm)

theorem Cut.ft_eq (f : Cut) (p : ℝ) : f.ft p = (𝓕 f.schwartz) p := rfl

theorem Cut.ft_continuous (f : Cut) : Continuous f.ft :=
  (𝓕 f.schwartz).continuous

theorem Cut.ft_sq (f : Cut) : Integrable (fun p => ‖f.ft p‖^2) :=
  ((𝓕 f.schwartz).memLp 2 volume).norm.integrable_sq

theorem Cut.ft_bound (f : Cut) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f.ft p‖ ≤ C := by
  exact ⟨∫ x : ℝ, ‖(f x : ℂ)‖, by positivity,
    fun p => Real.norm_fourier_le_integral_norm (fun x : ℝ => (f x : ℂ)) p⟩

theorem Cut.ft_moment (f : Cut) (n : ℕ) :
    Integrable (fun p : ℝ => ‖p‖^n * ‖f.ft p‖^2) := by
  obtain ⟨C,_,hb⟩ := f.ft_bound
  have hi := ((𝓕 f.schwartz).integrable_pow_mul volume n).mul_const C
  refine hi.mono' ((continuous_id.norm.pow _).mul
    (f.ft_continuous.norm.pow 2)).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb p) (by positivity)

theorem Cut.omega_ft_sq (f : Cut) (m : ℝ) :
    Integrable (fun p => omega m p * ‖f.ft p‖^2) := by
  have hi := (f.ft_sq.const_mul |m|).add (f.ft_moment 1)
  have hω : Continuous (omega m) := by unfold omega; fun_prop
  refine hi.mono' (hω.mul (f.ft_continuous.norm.pow 2)).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  have hb : omega m p ≤ |m| + |p| := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_abs m, sq_abs p, mul_nonneg (abs_nonneg m) (abs_nonneg p)]⟩
  have hp : 0 ≤ omega m p := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [Pi.add_apply, pow_one, Real.norm_eq_abs, add_mul] using
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖f.ft p‖)

theorem Planar.ft_continuous (A : Planar) :
    Continuous (fun x : ℝ × ℝ => A.ft x.1 x.2) := by
  induction A with
  | atom f g =>
    exact (f.ft_continuous.comp (show Continuous (fun v : ℝ × ℝ => -v.1) from continuous_fst.neg)).mul (g.ft_continuous.comp continuous_snd)
  | move s y A ih =>
    simp only [Planar.ft]
    exact Continuous.mul (by fun_prop) ih
  | sum A B ih jh => exact ih.add jh
  | mul a A ih => exact continuous_const.mul ih

theorem Planar.shell_continuous (A : Planar) (m : ℝ) :
    Continuous (A.onShell m) := by
  have h : Continuous (omega m) := by unfold omega; fun_prop
  exact A.ft_continuous.comp (h.prodMk continuous_id)

theorem Planar.ft_bound_Lp (A : Planar) :
    ∃ b : ℝ → ℝ, MemLp b 2 volume ∧ ∀ r p, ‖A.ft r p‖ ≤ b p := by
  induction A with
  | atom f g =>
    obtain ⟨C,_,hf⟩ := f.ft_bound
    refine ⟨fun p => C * ‖g.ft p‖, ((𝓕 g.schwartz).memLp 2 volume).norm.const_mul C,
      fun r p => ?_⟩
    rw [Planar.ft, norm_mul]
    exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
  | move s y A ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨b,hb,fun r p => ?_⟩
    rw [Planar.ft, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact he r p
  | sum A B ih jh =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨c,hc,hf⟩ := jh
    exact ⟨b+c,hb.add hc,fun r p =>
      (norm_add_le _ _).trans (add_le_add (he r p) (hf r p))⟩
  | mul a A ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨_,hb.const_mul ‖(a : ℂ)‖,fun r p => ?_⟩
    rw [Planar.ft, norm_mul]
    exact mul_le_mul_of_nonneg_left (he r p) (norm_nonneg _)

theorem Planar.ft_bound (A : Planar) :
    ∃ b : ℝ → ℝ, Integrable (fun x => (b x)^2) ∧ ∀ r p, ‖A.ft r p‖ ≤ b p := by
  obtain ⟨b,hb,he⟩ := A.ft_bound_Lp
  exact ⟨b,hb.integrable_sq,he⟩

theorem Planar.shell_sq (A : Planar) (m : ℝ) :
    Integrable (fun p => ‖A.onShell m p‖^2) := by
  obtain ⟨b,hb,he⟩ := A.ft_bound
  refine hb.mono' ((A.shell_continuous m).norm.pow 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (he _ _) 2

end PC285
end

-- Transverse

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

open Cartesian

def bent (m l : ℝ) (z : Vec3) := Real.sqrt (m^2 + (z.1^2 + (l*z.2.1)^2 + (l*z.2.2)^2))

def density (g : Cut) (y : Vec2) : ℝ := ‖g.ft y.1‖^2 * ‖g.ft y.2‖^2

def rawPair (m l σ τ : ℝ) (A B : Planar) (g : Cut) : ℂ :=
  ∫ z : Vec3, conj (A.ft (bent m l z) (σ*z.1)) * B.ft (bent m l z) (τ*z.1) /
    (bent m l z : ℂ) * (density g z.2 : ℂ)

def area (g : Cut) : ℝ := (∫ x : ℝ, ‖g.ft x‖^2)^2

end PC285
end

-- Transform

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Xform
open Cartesian

def long (A : Planar) (r p σ : ℝ) (z : Vec2) : ℂ :=
  flat A r (σ*p) (z.1/(2*π),σ*(z.2/(2*π)))

def across (g : Cut) (q r l : ℝ) (z : Vec2) : ℂ :=
  solo g (q/l) (z.1/((2*π)/l)) * solo g (r/l) (z.2/((2*π)/l))

theorem long_int (A : Planar) (r p σ : ℝ) (hs : |σ| = 1) :
    (∫ z : Vec2, long A r p σ z) = ((2*π : ℝ) : ℂ)^2 * A.ft r (σ*p) := by
  have h := scale_integral (fun z => flat A r (σ*p) (z.1,σ*z.2)) (2*π) (by positivity)
  rw [flip_integral σ hs (flat A r (σ*p)), flat_ft] at h
  exact h

theorem across_int (g : Cut) (q r l : ℝ) (hl : 0 < l) :
    (∫ z : Vec2, across g q r l z) =
    (((2*π)/l : ℝ) : ℂ)^2 * (g.ft (q/l) * g.ft (r/l)) := by
  have h := scale_integral (fun z => solo g (q/l) z.1 * solo g (r/l) z.2)
    ((2*π)/l) (by positivity)
  rw [Measure.volume_eq_prod,integral_prod_mul (solo g (q/l)) (solo g (r/l)),solo_ft,solo_ft] at h
  exact h


private theorem bracket (r p q v t x y z σ l : ℝ) (hs : |σ| = 1) (hl : 0 < l) :
    r * t - (x*p + y*q + z*v) =
    2*π * ((t/(2*π)*r - σ*(x/(2*π))*(σ*p)) +
      (-(y/(2*π/l)*(q/l)) + -(z/(2*π/l)*(v/l)))) := by
  have hp := Real.pi_pos
  have hh : σ^2 = 1 := by rw [← sq_abs, hs, one_pow]
  field_simp
  ring_nf
  rw [hh]
  ring

private theorem transform_kernel (A : Planar) (g : Cut) (m σ l : ℝ) (hs : |σ| = 1)
    (h0 : σ ≠ 0) (hl : 0 < l) (p : PSpace) (x : Spacetime) :
    Complex.exp (I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) *
      ((liftTest A g σ l h0 hl).1 x : ℂ) =
    ((l/(2*π)^4 : ℝ) : ℂ) * (long A (dispersion m p) (p 0) σ (regroup x).1 *
      across g (p 1) (p 2) l (regroup x).2) := by
  rw [prod_dot, bracket _ _ _ _ _ _ _ _ σ l hs hl, liftTest_apply, reg_def]
  simp only [long,across,flat,solo]
  have hh (u : ℝ) : u / (2*π/l) = l * u / (2*π) := by rw [div_div_eq_mul_div,mul_comm u]
  simp only [hh]
  have he (u : ℝ) : Complex.exp (I * ((2*π*u : ℝ) : ℂ)) = char u := rfl
  rw [he, char_add, char_add]
  push_cast
  ring

theorem transform (A : Planar) (g : Cut) (m σ l : ℝ) (hs : |σ| = 1)
    (h0 : σ ≠ 0) (hl : 0 < l) (p : PSpace) :
    oneParticle m (liftTest A g σ l h0 hl) p =
      (l : ℂ)⁻¹ * (A.ft (dispersion m p) (σ*p 0) * (g.ft (p 1/l) * g.ft (p 2/l))) := by
  let F := long A (dispersion m p) (p 0) σ
  let G := across g (p 1) (p 2) l
  have hv := regroup_vol.integral_comp' (fun z => F z.1 * G z.2)
  change (∫ x, F (regroup x).1 * G (regroup x).2) =
    ∫ z : Vec2 × Vec2, F z.1 * G z.2 ∂volume.prod volume at hv
  rw [integral_prod_mul] at hv
  unfold oneParticle
  simp_rw [transform_kernel A g m σ l hs h0 hl p]
  rw [integral_const_mul,hv]
  unfold F G
  rw [long_int _ _ _ _ hs, across_int _ _ _ _ hl]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp

end Xform

end PC285
end

-- ChangeScale

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Cartesian

def rescale (l : ℝ) (z : Vec3) := split.symm (z.1,l • z.2)

theorem rescale_integral {l : ℝ} (hl : 0 < l) (f : PSpace → ℂ) :
    (∫ p : PSpace, f p) = (l : ℂ)^2 * ∫ z : Vec3, f (rescale l z) := by
  let u : ℝˣ := (isUnit_iff_ne_zero.mpr hl.ne').unit
  let e : Vec3 ≃ᵐ Vec3 := (MeasurableEquiv.refl ℝ).prodCongr
    (Homeomorph.smul u : Vec2 ≃ₜ Vec2).toMeasurableEquiv
  have hm : Measure.map e (volume : Measure Vec3) =
      ENNReal.ofReal (l^2)⁻¹ • (volume : Measure Vec3) := by
    change Measure.map (Prod.map id (fun z : Vec2 => l • z))
      ((volume : Measure ℝ).prod (volume : Measure Vec2)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,
      Measure.map_addHaar_smul _ hl.ne',Measure.prod_smul_right]
    simp only [Vec2, Module.finrank_prod, Module.finrank_self,
      show (1:ℕ)+1=2 by rfl, abs_of_pos (by positivity : 0 < (l^2)⁻¹)]
    rfl
  have he := integral_map_equiv (μ := (volume : Measure Vec3)) e (f ∘ split.symm)
  rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, Complex.ofReal_inv,Complex.ofReal_pow] at he
  change ((l:ℂ) ^ 2)⁻¹ * (∫ z, f (split.symm z)) = ∫ z : Vec3, f (rescale l z) at he
  rw [split_vol.symm.integral_comp' f] at he
  rw [← he,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact pow_ne_zero _ (by exact_mod_cast hl.ne')

theorem rescale_xyz (l : ℝ) (z : Vec3) :
    rescale l z 0 = z.1 ∧ rescale l z 1 = l*z.2.1 ∧ rescale l z 2 = l*z.2.2 := by
  have h := back_def (z.1,l • z.2)
  exact ⟨congrArg Prod.fst h,congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2) h⟩

theorem rescale_disp (m l : ℝ) (z : Vec3) :
    dispersion m (rescale l z) = bent m l z := by
  obtain ⟨h0,h1,h2⟩ := rescale_xyz l z
  rw [dispersion,sq_norm,h0,h1,h2,bent]

end Cartesian

end PC285
end

-- Transfer

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

open Cartesian Xform

def shellFactor : ℝ := 1 / (2 * (2 * Real.pi)^3)
theorem shellFactor_pos : 0 < shellFactor := by unfold shellFactor; positivity

private theorem cancel_scales (a b u v : ℂ) (l w : ℝ) (hl : 0 < l) :
    (l : ℂ)^2 * (conj ((l:ℂ)⁻¹ * (a * (u * v))) * ((l:ℂ)⁻¹ * (b * (u*v))) *
      ((1 / (2 * (2 * Real.pi)^3 * w) : ℝ) : ℂ)) =
    (shellFactor : ℂ) * (conj a * b / (w : ℂ) * ((‖u‖^2 * ‖v‖^2 : ℝ) : ℂ)) := by
  have h0 : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h1 (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul (‖u‖^2), h1, h1]
  simp only [map_mul,map_inv₀,Complex.conj_ofReal,shellFactor, Complex.ofReal_div, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem lift_inner (m l σ τ : ℝ) (A B : Planar) (g : Cut) (hl : 0 < l)
    (hs : |σ| = 1) (ht : |τ| = 1) (hs' : σ ≠ 0) (ht' : τ ≠ 0) :
    oneParticleInner m (liftTest A g σ l hs' hl) (liftTest B g τ l ht' hl) =
    (shellFactor : ℂ) * rawPair m l σ τ A B g := by
  unfold oneParticleInner rawPair
  rw [rescale_integral hl,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  obtain ⟨h0,h1,h2⟩ := rescale_xyz l z
  rw [transform A g m σ l hs hs' hl, transform B g m τ l ht ht' hl,
    h0,h1,h2,mul_div_cancel_left₀ _ hl.ne',mul_div_cancel_left₀ _ hl.ne',rescale_disp]
  exact cancel_scales _ _ _ _ _ _ hl

end PC285
end

-- DCT

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate

namespace PC285
open Cartesian

theorem exists_area : ∃ g : Cut, 0 < area g := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : Cut := ⟨b,b.contDiff,b.hasCompactSupport⟩
  have h : 0 < ∫ x : ℝ, g x := by
    apply g.sm.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero g.cp
      (fun _ => b.nonneg) (x := 0)
    change b 0 ≠ 0
    exact (b.one_of_mem_closedBall (by simp [b])).trans_ne one_ne_zero
  have hz : g.ft 0 ≠ 0 := by
    have he : g.ft 0 = Complex.ofReal (∫ x : ℝ, g x) := by
      rw [Cut.ft, Real.fourier_real_eq, ← integral_complex_ofReal]
      simp
    rw [he]
    exact Complex.ofReal_ne_zero.mpr h.ne'
  refine ⟨g, sq_pos_of_pos ?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero (g.ft_continuous.norm.pow 2)
    g.ft_sq (fun _ => sq_nonneg _) (x := 0) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

theorem raw_real (m l : ℝ) (A : Planar) (g : Cut) :
    (rawPair m l (-1) 1 A A g).im = 0 := by
  let e : Vec3 ≃ᵐ Vec3 := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl Vec2)
  have h : MeasurePreserving e :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure Vec2))
  apply Complex.conj_eq_iff_im.mp
  unfold rawPair
  rw [← integral_conj, ← h.integral_comp' (fun z =>
    conj (A.ft (bent m l z) (-1*z.1)) * A.ft (bent m l z) (1*z.1) /
      (bent m l z : ℂ) * (density g z.2 : ℂ))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : e z = (-z.1,z.2) := rfl
  simp only [he, bent, neg_sq, neg_mul, one_mul, neg_neg, map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

namespace TransverseLimit

theorem bent_lb {m : ℝ} (hm : 0 < m) (l : ℝ) (z : Vec3) : m ≤ bent m l z :=
  (Real.sqrt_sq hm.le).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

theorem density_int (g : Cut) : Integrable (density g) := g.ft_sq.mul_prod g.ft_sq

theorem density_integral (g : Cut) : (∫ y, density g y) = area g := by
  unfold density area
  rw [Measure.volume_eq_prod, sq]
  exact integral_prod_mul (fun x => ‖g.ft x‖^2) (fun x => ‖g.ft x‖^2)

def integrand (m σ τ : ℝ) (A B : Planar) (g : Cut) (l : ℝ) (z : Vec3) :=
  conj (A.ft (bent m l z) (σ*z.1)) * B.ft (bent m l z) (τ*z.1) /
      (bent m l z : ℂ) * (density g z.2 : ℂ)

theorem cont {m : ℝ} (hm : 0 < m) (σ τ : ℝ) (A B : Planar) (g : Cut) :
    Continuous (Function.uncurry (integrand m σ τ A B g)) := by
  have hc : Continuous (fun p : ℝ × Vec3 => bent m p.1 p.2) := by
    unfold bent
    fun_prop
  have ha := A.ft_continuous.comp
    (hc.prodMk (show Continuous (fun p : ℝ × Vec3 => σ*p.2.1) by fun_prop))
  have hb := B.ft_continuous.comp
    (hc.prodMk (show Continuous (fun p : ℝ × Vec3 => τ*p.2.1) by fun_prop))
  have hv : Continuous (fun p : ℝ × Vec3 => (bent m p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp hc
  have hd : Continuous (density g) :=
    ((g.ft_continuous.comp continuous_fst).norm.pow 2).mul
      ((g.ft_continuous.comp continuous_snd).norm.pow 2)
  exact ((ha.star.mul hb).div hv
    (fun p => Complex.ofReal_ne_zero.mpr (hm.trans_le (bent_lb hm p.1 p.2)).ne')).mul
      (Complex.continuous_ofReal.comp (hd.comp (continuous_snd.comp continuous_snd)))


theorem dominated {m σ τ : ℝ} (hm : 0 < m) (hs : |σ| = 1) (ht : |τ| = 1)
    (A B : Planar) (g : Cut) :
    ∃ D : Vec3 → ℝ, Integrable D ∧
      ∀ l z, ‖integrand m σ τ A B g l z‖ ≤ D z := by
  obtain ⟨a,ha,ha'⟩ := A.ft_bound
  obtain ⟨b,hb,hb'⟩ := B.ft_bound
  have hs' : σ ≠ 0 := by intro h; simp [h] at hs
  have ht' : τ ≠ 0 := by intro h; simp [h] at ht
  let d := fun p : ℝ => ((a (σ*p))^2+(b (τ*p))^2) / m
  have hi : Integrable d :=
    ((ha.comp_mul_left' hs').add (hb.comp_mul_left' ht')).div_const m
  refine ⟨_,hi.mul_prod (density_int g),fun l z => ?_⟩
  have hω := bent_lb hm l z
  have hg : 0 ≤ density g z.2 := by unfold density; positivity
  unfold integrand
  rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (hm.le.trans hω), Complex.norm_real, Real.norm_of_nonneg hg]
  apply mul_le_mul_of_nonneg_right _ hg
  refine div_le_div₀ (by positivity) ?_ hm hω
  have hA := ha' (bent m l z) (σ*z.1)
  have hB := hb' (bent m l z) (τ*z.1)
  refine (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)).trans ?_
  nlinarith [sq_nonneg (a (σ*z.1) - b (τ*z.1)), sq_nonneg (a (σ*z.1)), sq_nonneg (b (τ*z.1))]


theorem value_zero (m σ τ : ℝ) (hs : |σ| = 1) (ht : |τ| = 1)
    (A B : Planar) (g : Cut) :
    (∫ z, integrand m σ τ A B g 0 z) =
      planePair m (fun p => A.onShell m (σ*p)) (fun p => B.onShell m (τ*p)) *
        (area g : ℂ) := by
  have he {s : ℝ} (h : |s| = 1) (p : ℝ) : omega m (s*p) = omega m p := by
    unfold omega
    rw [mul_pow, ← sq_abs s, h, one_pow, one_mul]
  let f := fun p : ℝ => conj (A.onShell m (σ*p)) * B.onShell m (τ*p) / (omega m p : ℂ)
  have hi : integrand m σ τ A B g 0 = fun z => f z.1 * (density g z.2 : ℂ) := by
    funext z
    simp only [integrand, f, Planar.onShell, he hs, he ht]
    simp [bent,omega]
  rw [hi, Measure.volume_eq_prod, integral_prod_mul f (fun y => (density g y : ℂ)),
    integral_complex_ofReal, density_integral]
  rfl

end TransverseLimit
open TransverseLimit

theorem raw_limit (m σ τ : ℝ) (hm : 0 < m) (hs : |σ| = 1) (ht : |τ| = 1)
    (A B : Planar) (g : Cut) :
    Tendsto (fun l : ℝ => rawPair m l σ τ A B g) (𝓝 0)
      (𝓝 (planePair m (fun p => A.onShell m (σ*p)) (fun p => B.onShell m (τ*p)) *
        (area g : ℂ))) := by
  obtain ⟨D,hD,hb⟩ := dominated hm hs ht A B g
  have hc := cont hm σ τ A B g
  rw [← value_zero m σ τ hs ht A B g]
  exact tendsto_integral_filter_of_dominated_convergence
    (F := integrand m σ τ A B g) D
    (Eventually.of_forall fun l =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun l => ae_of_all _ (hb l)) hD
    (ae_of_all _ fun z => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

end PC285
end

-- PlaneDiff

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology ComplexConjugate
namespace PC285

def reflected (m σ : ℝ) (A : Planar) (p : ℝ) := A.onShell m (σ*p)

private theorem coeff_integrable {m : ℝ} (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf2 : Integrable (fun p => ‖f p‖^2))
    (hg2 : Integrable (fun p => ‖g p‖^2)) :
    Integrable (fun p => conj (f p) * g p / (omega m p : ℂ)) := by
  have hω : Continuous (omega m) := by unfold omega; fun_prop
  have hp (p : ℝ) : 0 < omega m p := by unfold omega; positivity
  refine ((hf2.add hg2).div_const m).mono'
    ((hf.star.mul hg).div (Complex.continuous_ofReal.comp hω) (fun p => ?_)).aestronglyMeasurable ?_
  · change (omega m p : ℂ) ≠ 0
    exact_mod_cast (hp p).ne'
  filter_upwards with p
  rw [norm_div, norm_mul, norm_conj, Complex.norm_real, Real.norm_of_nonneg (hp p).le, Pi.add_apply]
  have hl : m ≤ omega m p := by
    apply le_of_sq_le_sq _ (hp p).le
    rw [omega, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (div_le_div_of_nonneg_left (by positivity) hm hl).trans
  apply div_le_div_of_nonneg_right _ hm.le
  nlinarith [sq_nonneg (‖f p‖-‖g p‖)]

private theorem plane_id (m : ℝ) (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf2 : Integrable (fun p => ‖f p‖^2))
    (hg2 : Integrable (fun p => ‖g p‖^2)) :
    (planePair m f f).re + (planePair m g g).re - 2 * (planePair m f g).re =
      planeCost m (fun p => g p - f p) ∧
    (planePair m f f).re + (planePair m g g).re + 2 * (planePair m f g).re =
      planeCost m (fun p => g p + f p) := by
  have h1 := coeff_integrable hm hf hf hf2 hf2
  have h2 := coeff_integrable hm hg hg hg2 hg2
  have h3 := coeff_integrable hm hf hg hf2 hg2
  have h4 : Integrable (fun p => conj (conj (f p) * g p / (omega m p : ℂ))) := by
    refine h3.mono (Complex.continuous_conj.comp_aestronglyMeasurable h3.1) ?_
    filter_upwards with p
    exact le_of_eq (norm_conj _)
  have hd : planePair m f f + planePair m g g -
      (planePair m f g + conj (planePair m f g)) =
      (planeCost m (fun p => g p - f p) : ℂ) := by
    unfold planePair planeCost
    erw [← integral_conj, ← integral_add h1 h2, ← integral_add h3 h4,
      ← integral_sub (h1.add h2) (h3.add h4), ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Pi.add_apply, map_div₀, map_mul,
      Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_div,
      Complex.ofReal_pow, ← Complex.conj_mul', map_sub]
    ring
  have hs : planePair m f f + planePair m g g +
      (planePair m f g + conj (planePair m f g)) =
      (planeCost m (fun p => g p + f p) : ℂ) := by
    unfold planePair planeCost
    erw [← integral_conj, ← integral_add h1 h2, ← integral_add h3 h4,
      ← integral_add (h1.add h2) (h3.add h4), ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Pi.add_apply, map_div₀, map_mul,
      Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_div,
      Complex.ofReal_pow, ← Complex.conj_mul', map_add]
    ring
  constructor
  · simpa only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re,
      two_mul] using congrArg Complex.re hd
  · simpa only [Complex.add_re, Complex.conj_re, Complex.ofReal_re,
      two_mul] using congrArg Complex.re hs


theorem plane_diff (m : ℝ) (hm : 0 < m) (A : Planar) :
    (planePair m (reflected m (-1) A) (reflected m (-1) A)).re +
    (planePair m (reflected m 1 A) (reflected m 1 A)).re -
    2 * (planePair m (reflected m (-1) A) (reflected m 1 A)).re =
    planeCost m (fun p => A.onShell m p - A.onShell m (-p)) := by
  unfold reflected
  simp only [neg_one_mul, one_mul]
  exact (plane_id m hm ((A.shell_continuous m).comp continuous_neg)
    (A.shell_continuous m) (A.shell_sq m).comp_neg (A.shell_sq m)).1

theorem plane_sum (m : ℝ) (hm : 0 < m) (A : Planar) :
    (planePair m (reflected m (-1) A) (reflected m (-1) A)).re +
    (planePair m (reflected m 1 A) (reflected m 1 A)).re +
    2 * (planePair m (reflected m (-1) A) (reflected m 1 A)).re =
    planeCost m (fun p => A.onShell m p + A.onShell m (-p)) := by
  unfold reflected
  simp only [neg_one_mul, one_mul]
  exact (plane_id m hm ((A.shell_continuous m).comp continuous_neg)
    (A.shell_continuous m) (A.shell_sq m).comp_neg (A.shell_sq m)).2

end PC285
end

-- Converge

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Slices

def gain (g : Cut) := shellFactor * area g

def cr (m l σ τ : ℝ) (A B : Planar) (g : Cut) :=
  shellFactor * (rawPair m l σ τ A B g).re

def ci (m l σ τ : ℝ) (A B : Planar) (g : Cut) :=
  shellFactor * (rawPair m l σ τ A B g).im

def negCost (m l : ℝ) (A : Planar) (g : Cut) :=
  cr m l (-1) (-1) A A g + cr m l 1 1 A A g - 2 * cr m l (-1) 1 A A g

def posCost (m l : ℝ) (A : Planar) (g : Cut) :=
  cr m l (-1) (-1) A A g + cr m l 1 1 A A g + 2 * cr m l (-1) 1 A A g

theorem cr_limit (m σ τ : ℝ) (hm : 0 < m) (hs : |σ| = 1) (ht : |τ| = 1)
    (A B : Planar) (g : Cut) : Tendsto (fun l => cr m l σ τ A B g) (𝓝 0)
    (𝓝 (gain g * (planePair m (reflected m σ A) (reflected m τ B)).re)) := by
  have h := (Complex.continuous_re.tendsto _).comp (raw_limit m σ τ hm hs ht A B g)
  simp only [Function.comp_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h
  unfold cr gain reflected
  rw [mul_assoc, mul_comm (area g)]
  exact h.const_mul shellFactor

theorem ci_limit (m : ℝ) (hm : 0 < m) (A B : Planar) (g : Cut) :
    Tendsto (fun l => ci m l 1 1 A B g) (𝓝 0)
    (𝓝 (gain g * (planePair m (A.onShell m) (B.onShell m)).im)) := by
  have h := (Complex.continuous_im.tendsto _).comp
    (raw_limit m 1 1 hm (by simp) (by simp) A B g)
  simp only [Function.comp_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, one_mul] at h
  unfold ci gain
  rw [mul_assoc, mul_comm (area g)]
  exact h.const_mul shellFactor


theorem neg_limit (m : ℝ) (hm : 0 < m) (A : Planar) (g : Cut) :
    Tendsto (fun l => negCost m l A g) (𝓝 0)
    (𝓝 (gain g * planeCost m (fun p => A.onShell m p - A.onShell m (-p)))) := by
  have h1 := cr_limit m (-1) (-1) hm (by simp) (by simp) A A g
  have h2 := cr_limit m 1 1 hm (by simp) (by simp) A A g
  have h3 := cr_limit m (-1) 1 hm (by simp) (by simp) A A g
  rw [← plane_diff m hm A]
  convert (h1.add h2).sub (h3.const_mul 2) using 2
  · rfl
  ring


theorem pos_limit (m : ℝ) (hm : 0 < m) (A : Planar) (g : Cut) :
    Tendsto (fun l => posCost m l A g) (𝓝 0)
    (𝓝 (gain g * planeCost m (fun p => A.onShell m p + A.onShell m (-p)))) := by
  have h1 := cr_limit m (-1) (-1) hm (by simp) (by simp) A A g
  have h2 := cr_limit m 1 1 hm (by simp) (by simp) A A g
  have h3 := cr_limit m (-1) 1 hm (by simp) (by simp) A A g
  rw [← plane_sum m hm A]
  convert (h1.add h2).add (h3.const_mul 2) using 2
  · rfl
  ring

end Slices

end PC285
end

-- Packet

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

structure Packet (m : ℝ) where
  k : RealTestFunction → ShellSpace
  add : ∀ F G, k (F+G) = k F + k G
  scaleK : ∀ a F, k (scale a F) = (a : ℂ) • k F
  innerK : ∀ F G, oneParticleInner m F G = ⟪k F, k G⟫_ℂ

theorem scale_sum (a b : ℝ) (F : RealTestFunction) :
    scale a F + scale b F = scale (a+b) F := by
  apply Subtype.ext
  funext x
  change a * F.1 x + b * F.1 x = (a+b) * F.1 x
  ring

@[simp] theorem scale_one (F : RealTestFunction) : scale 1 F = F := by
  apply Subtype.ext
  funext x
  exact one_mul _

theorem swap_sum (F G : RealTestFunction) : F + G = G + F := by
  apply Subtype.ext
  funext x
  exact add_comm (F.1 x) (G.1 x)

namespace Packet
variable {m : ℝ} (B : Packet m)

theorem diag (F : RealTestFunction) :
    oneParticleInner m F F = (↑(‖B.k F‖^2) : ℂ) := by
  rw [B.innerK, inner_self_eq_norm_sq_to_K]
  simp

include B in
theorem scaled (a b : ℝ) (F G : RealTestFunction) :
    oneParticleInner m (scale a F) (scale b G) =
      (a : ℂ) * (b : ℂ) * oneParticleInner m F G := by
  rw [B.innerK, B.scaleK, B.scaleK, inner_smul_left, inner_smul_right, B.innerK]
  simp [mul_assoc]

include B in
theorem scale_left (a : ℝ) (F G : RealTestFunction) :
    oneParticleInner m (scale a F) G = (a : ℂ) * oneParticleInner m F G := by
  simpa using B.scaled a 1 F G

include B in
theorem skew (F G : RealTestFunction) :
    (oneParticleInner m G F).im = -(oneParticleInner m F G).im := by
  rw [B.innerK, B.innerK, ← inner_conj_symm, Complex.conj_im]

include B in
theorem parallel (a b : ℝ) (F : RealTestFunction) :
    (oneParticleInner m (scale a F) (scale b F)).im = 0 := by
  rw [B.scaled, B.diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

end Packet

end PC285
end

-- WeylCalc

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

theorem unit_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (v : H) : ‖U v‖ = ‖v‖ := by
  have he : ⟪U v,U v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hU.1, one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have he' : ‖U v‖^2 = ‖v‖^2 := by exact_mod_cast he
  nlinarith [norm_nonneg (U v), norm_nonneg v]

namespace Packet
variable {m : ℝ} (B : Packet m) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (V : FreeFieldVacuum m H)

include B in
theorem add_law (a b : ℝ) (F : RealTestFunction) :
    V.weyl (scale a F) * V.weyl (scale b F) = V.weyl (scale (a+b) F) := by
  rw [V.weyl_mul, B.parallel, scale_sum]
  simp

include B in
theorem weyl_zero (F : RealTestFunction) : V.weyl (scale 0 F) = 1 := by
  have h := B.add_law V 0 1 F
  rw [zero_add, scale_one] at h
  have he := congrArg (fun T => T * star (V.weyl F)) h
  simpa only [mul_assoc, (V.weyl_mem_unitary F).2, mul_one] using he

include B in
theorem weyl_star (F : RealTestFunction) : star (V.weyl F) = V.weyl (scale (-1) F) := by
  have h := B.add_law V 1 (-1) F
  rw [scale_one, add_neg_cancel, B.weyl_zero] at h
  have he := congrArg (fun T => star (V.weyl F) * T) h
  simpa only [← mul_assoc, (V.weyl_mem_unitary F).1, one_mul, mul_one] using he.symm

include B in
theorem weyl_pow (F : RealTestFunction) (n : ℕ) :
    V.weyl F ^ n = V.weyl (scale n F) := by
  induction n with
  | zero => simp [B.weyl_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, ← B.add_law V n 1 F, scale_one]

include B in
theorem weyl_comm (F G : RealTestFunction) (h : (oneParticleInner m F G).im = 0) :
    Commute (V.weyl F) (V.weyl G) := by
  change V.weyl F * V.weyl G = V.weyl G * V.weyl F
  rw [V.weyl_mul, V.weyl_mul, B.skew F G, h, swap_sum F G]
  simp

theorem vacuum_decay (F : RealTestFunction) :
    ⟪V.vacuum, V.weyl F V.vacuum⟫_ℂ = ↑(Real.exp (-(‖B.k F‖^2 / 2))) := by
  rw [V.vacuum_weyl, B.diag, Complex.ofReal_re]

theorem pow_pair (F : RealTestFunction) (a b : ℕ) :
    ⟪(V.weyl F ^ a) V.vacuum,(V.weyl F ^ b) V.vacuum⟫_ℂ =
    ↑(Real.exp (-((b:ℝ) - a)^2 * (‖B.k F‖^2 / 2))) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, B.weyl_pow, B.weyl_pow, B.weyl_star]
  have hs : scale (-1) (scale a F) = scale (-(a : ℝ)) F := by
    apply Subtype.ext
    funext x
    simp
  rw [hs, B.add_law, B.vacuum_decay, B.scaleK, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  congr 2
  ring

end Packet

end PC285
end

-- Moment

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Packet
variable {m : ℝ} (B : Packet m) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (V : FreeFieldVacuum m H)


private theorem diff_pow_unity (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (v : H) : ‖((U - star U)^5) v‖ = ‖((U^2 - 1)^5 : H →L[ℂ] H) v‖ := by
  have hc : Commute U (star U) := hU.2.trans hU.1.symm
  have he : U^2 - 1 = U*(U-star U) := by rw [mul_sub, hU.2,sq]
  rw [he, ((Commute.refl U).sub_right hc).mul_pow, mul_apply_eq_comp]
  exact (unit_norm (show U^5 ∈ unitary (H →L[ℂ] H) from pow_mem hU 5) _).symm

omit [CompleteSpace H] in
private theorem expand_five (U : H →L[ℂ] H) (v : H) :
    ((U^2 - 1)^5 : H →L[ℂ] H) v = (U^10) v - (5 : ℂ) • (U^8) v + (10 : ℂ) • (U^6) v -
      (10 : ℂ) • (U^4) v + (5 : ℂ) • (U^2) v - (U^0) v := by
  have h : (U^2 - 1)^5 = U^10 - (5:ℕ) • U^8 + (10:ℕ) • U^6 -
      (10:ℕ) • U^4 + (5:ℕ) • U^2 - U^0 := by
    noncomm_ring
  have h5 (x : H) : (5:ℕ) • x = (5:ℂ) • x := by
    simpa using (Nat.cast_smul_eq_nsmul ℂ 5 x).symm
  have h10 (x : H) : (10:ℕ) • x = (10:ℂ) • x := by
    simpa using (Nat.cast_smul_eq_nsmul ℂ 10 x).symm
  rw [h]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, h5, h10]

private theorem moment_bound (x : ℝ) (hx : 0 ≤ x) :
    252 - 420*Real.exp (-4*x) + 240*Real.exp (-16*x) - 90*Real.exp (-36*x) +
      20*Real.exp (-64*x) - 2*Real.exp (-100*x) ≤ 252 := by
  have h1 : Real.exp (-16*x) ≤ Real.exp (-4*x) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-64*x) ≤ Real.exp (-36*x) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-4*x),Real.exp_pos (-36*x), Real.exp_pos (-100*x)]


include B in
set_option maxHeartbeats 3000000 in
theorem moment_ten (F : RealTestFunction) :
    ‖((V.weyl F - star (V.weyl F))^5) V.vacuum‖^2 ≤ 252 := by
  rw [diff_pow_unity _ (V.weyl_mem_unitary F), expand_five]
  let x := ‖B.k F‖^2 / 2
  suffices he : ∀ u : H, ‖u‖^2 = (⟪u,u⟫_ℂ).re by
    rw [he]
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      inner_smul_left, inner_smul_right, B.pow_pair, map_ofNat, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    have hm := moment_bound x (by unfold x; positivity)
    unfold x at hm
    norm_num at hm ⊢
    ring_nf at hm ⊢
    linarith only [hm]
  intro u
  rw [inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

end Packet

end PC285
end

-- WeylPair

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Packet
variable {m : ℝ} (B : Packet m) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (V : FreeFieldVacuum m H)


include B in
theorem weyl_anti (F G : RealTestFunction) (h : (oneParticleInner m F G).im = π/2) :
    V.weyl F * V.weyl G = -(V.weyl G * V.weyl F) := by
  rw [V.weyl_mul, V.weyl_mul, B.skew F G, h, swap_sum F G]
  have h1 : -(I * ((π/2 : ℝ) : ℂ)) = -(π : ℂ) / 2 * I := by push_cast; ring
  have h2 : -(I * ((-(π/2) : ℝ) : ℂ)) = (π : ℂ) / 2 * I := by push_cast; ring
  rw [h1, h2, Complex.exp_neg_pi_div_two_mul_I, Complex.exp_pi_div_two_mul_I, neg_smul]

theorem weyl_pair (F G : RealTestFunction) (h : (oneParticleInner m F G).im = 0) :
    ⟪V.weyl F V.vacuum,V.weyl G V.vacuum⟫_ℂ = ↑(Real.exp (-(‖B.k F - B.k G‖^2 / 2))) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, B.weyl_star, V.weyl_mul, B.scale_left]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h,
    mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_smul]
  rw [B.vacuum_decay, B.add, B.scaleK]
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,neg_add_eq_sub]
  rw [norm_sub_rev]

theorem weyl_near (F G : RealTestFunction) (h : (oneParticleInner m F G).im = 0)
    (he : ‖B.k F - B.k G‖^2 ≤ 1 / 100000000) :
    ‖V.weyl F V.vacuum - V.weyl G V.vacuum‖ ≤ 1/10000 := by
  have h0 := Real.add_one_le_exp (-(‖B.k F - B.k G‖^2 / 2))
  have h1 := norm_sub_sq (𝕜 := ℂ) (V.weyl F V.vacuum) (V.weyl G V.vacuum)
  rw [unit_norm (V.weyl_mem_unitary F), unit_norm (V.weyl_mem_unitary G), V.vacuum_norm,
    B.weyl_pair V F G h] at h1
  simp only [Complex.ofReal_re, RCLike.re_to_complex] at h1
  nlinarith

end Packet

end PC285
end

-- BellSpec

noncomputable section
open scoped InnerProductSpace

namespace PC285
abbrev BellOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cosOp (U : BellOp H) : BellOp H := (1/2 : ℂ) • (U + star U)

def cubic (A : BellOp H) : BellOp H := (1/2 : ℂ) • (A + A + A - A^3)

def P (U : BellOp H) : BellOp H := cubic (cubic (cubic (cosOp U)))

def bellPlus (A B : BellOp H) : BellOp H := ((Real.sqrt 2 : ℂ)⁻¹) • (A+B)

def bellMinus (A B : BellOp H) : BellOp H := ((Real.sqrt 2 : ℂ)⁻¹) • (A-B)

end PC285
end

-- Bell

noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap

namespace PC285

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U V A B : BellOp H}

theorem sa_move (hA : IsSelfAdjoint A) (x y : H) :
    ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  have h : adjoint A = A := (star_eq_adjoint A).symm.trans hA.star_eq
  simpa only [h] using adjoint_inner_left A y x

omit [CompleteSpace H] in
theorem contraction_apply (hA : ‖A‖ ≤ 1) (x : H) : ‖A x‖ ≤ ‖x‖ := by
  exact (A.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg x))

theorem cosOp_sa (U : BellOp H) : IsSelfAdjoint (cosOp U) := by
  change star (cosOp U) = cosOp U
  simp [cosOp, add_comm]

theorem cosOp_contr (hU : U ∈ unitary (BellOp H)) : ‖cosOp U‖ ≤ 1 := by
  nontriviality H
  have hu := CStarRing.norm_of_mem_unitary hU
  rw [cosOp, norm_smul]
  have t := norm_add_le U (star U)
  rw [norm_star, hu] at t
  rw [norm_div, norm_one, Complex.norm_ofNat]
  linarith

theorem cubic_sa (hA : IsSelfAdjoint A) : IsSelfAdjoint (cubic A) := by
  change star (cubic A) = cubic A
  simp [cubic, hA.star_eq]

def defect (A : BellOp H) : BellOp H := 1 - A^2

theorem cubic_gap (ha : IsSelfAdjoint A) (hc : ‖A‖ ≤ 1) (x : H) :
    ‖x‖^2 - ‖cubic A x‖^2 ≤ ‖defect A x‖^2 ∧ ‖cubic A x‖^2 ≤ ‖x‖^2 := by
  let w := x - A (A x)
  have e : cubic A x = A x + (1/2 : ℂ) • A w := by
    simp only [cubic, smul_apply, add_apply, sub_apply, w, map_sub,
      pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    module
  have h1 : (⟪A x,A w⟫_ℂ).re = ‖x‖^2 - ‖A x‖^2 - ‖w‖^2 := by
    have h2 : A (A x) = x - w := by unfold w; abel
    rw [← sa_move ha, h2, inner_sub_left]
    have h3 : ⟪x,w⟫_ℂ = ⟪x,x⟫_ℂ - ⟪A x,A x⟫_ℂ := by
      unfold w
      rw [inner_sub_right, sa_move ha]
    rw [h3]
    rw [Complex.sub_re, Complex.sub_re]
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hD : defect A x = w := by simp [defect, w, pow_two]
  rw [e, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, norm_div,
    norm_one, Complex.norm_ofNat, RCLike.re_to_complex, hD]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, h1]
  constructor <;> nlinarith [contraction_apply hc w, norm_nonneg (A w)]

theorem cubic_contr (ha : IsSelfAdjoint A) (hc : ‖A‖ ≤ 1) : ‖cubic A‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact le_of_sq_le_sq (cubic_gap ha hc x).2 (norm_nonneg _)

theorem P_sa (U : BellOp H) : IsSelfAdjoint (P U) :=
  cubic_sa (cubic_sa (cubic_sa (cosOp_sa U)))

theorem P_contr (hU : U ∈ unitary (BellOp H)) : ‖P U‖ ≤ 1 :=
  cubic_contr (cubic_sa (cubic_sa (cosOp_sa U)))
    (cubic_contr (cubic_sa (cosOp_sa U)) (cubic_contr (cosOp_sa U) (cosOp_contr hU)))


theorem defect_cubic_le (ha : IsSelfAdjoint A) (hc : ‖A‖ ≤ 1) (x : H) :
    ‖defect (cubic A) x‖ ≤ ‖(defect A ^2) x‖ := by
  let w := (defect A ^2) x
  have e : defect (cubic A) x = w - (1/4 : ℂ) • A (A w) := by
    simp only [w, defect, cubic, smul_apply, add_apply, sub_apply, map_sub,
      map_add, map_smul, pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    module
  have h2 : ‖w - (1/4 : ℂ) • A (A w)‖^2 ≤ ‖w‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← sa_move ha, norm_smul, norm_div,
      norm_one, Complex.norm_ofNat, RCLike.re_to_complex]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im]
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    nlinarith [contraction_apply hc (A w), norm_nonneg (A (A w))]
  rw [e]
  exact le_of_sq_le_sq h2 (norm_nonneg _)

omit [CompleteSpace H] in
theorem defect_cubic_comm (A : BellOp H) :
    Commute (defect A ^ 2) (defect (cubic A)) := by
  have h : Commute A (cubic A) := by
    unfold cubic
    rw [commute_iff_eq, mul_smul_comm, smul_mul_assoc]
    congr 1
    noncomm_ring
  have hl : Commute (defect A ^ 2) (cubic A) :=
    ((Commute.one_left _).sub_left (h.pow_left 2)).pow_left 2
  exact (Commute.one_right _).sub_right (hl.pow_right 2)

theorem defect_twice_le (ha : IsSelfAdjoint A) (hc : ‖A‖ ≤ 1) (x : H) :
    ‖defect (cubic (cubic A)) x‖ ≤ ‖(defect A ^4) x‖ := by
  apply (defect_cubic_le (cubic_sa ha) (cubic_contr ha hc) x).trans
  rw [pow_two, mul_apply_eq_comp]
  apply (defect_cubic_le ha hc _).trans
  rw [← mul_apply_eq_comp, (defect_cubic_comm A).eq,
    mul_apply_eq_comp]
  apply (defect_cubic_le ha hc _).trans
  rw [← mul_apply_eq_comp, ← pow_add]

theorem defect_cosOp (hU : U ∈ unitary (BellOp H)) :
    defect (cosOp U) = (-1/4 : ℂ) • ((U - star U)^2) := by
  have h1 : star U * U = 1 := hU.1
  have h2 : U * star U = 1 := hU.2
  simp only [defect, cosOp, pow_two, smul_mul_assoc, mul_smul_comm, add_mul,
    mul_add, mul_sub, sub_mul, h1, h2]
  module

theorem P_gap (hU : U ∈ unitary (BellOp H)) {v : H} (hv : ‖v‖ = 1) :
    1 - ‖P U v‖^2 ≤ ‖((U - star U)^5) v‖^2 /1024 := by
  have ha := cosOp_sa U
  have hc := cosOp_contr hU
  have hgap := (cubic_gap (cubic_sa (cubic_sa ha))
    (cubic_contr (cubic_sa ha) (cubic_contr ha hc)) v).1
  rw [hv, one_pow] at hgap
  apply hgap.trans
  apply (pow_le_pow_left₀ (norm_nonneg _) (defect_twice_le ha hc v) 2).trans
  have hnon : Nontrivial H := ⟨v, 0, by intro h; simp [h] at hv⟩
  have hu := CStarRing.norm_of_mem_unitary hU
  have hbound : ‖U-star U‖ ≤ 2 := by
    have h := norm_sub_le U (star U)
    rw [norm_star, hu] at h
    linarith
  have hpow : ‖(U-star U)^3‖ ≤ 8 := by
    apply (norm_pow_le _ 3).trans
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 3).trans (by norm_num)
  have h1 := ((U-star U)^3).le_opNorm (((U-star U)^5) v)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  rw [← mul_apply_eq_comp, ← pow_add, show 3+5 = (8:ℕ) by decide] at h2
  rw [defect_cosOp hU, smul_pow, smul_apply, norm_smul,
    norm_pow, norm_div, norm_neg, norm_one, Complex.norm_ofNat,
    ← pow_mul, show 2*4 = (8:ℕ) by decide]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h2 2]


private theorem star_anti (hU : U ∈ unitary (BellOp H)) (h : U*V = -(V*U)) :
    star U * V = -(V * star U) := by
  have h1 : star U * U = 1 := hU.1
  have h2 : U * star U = 1 := hU.2
  calc
    star U * V = star U * V * (U * star U) := by rw [h2, mul_one]
    _ = star U * (V * U) * star U := by simp only [mul_assoc]
    _ = -(V * star U) := by
      rw [show V * U = -(U * V) by rw [h, neg_neg]]
      simp only [mul_neg, neg_mul, ← mul_assoc, h1, one_mul]

private theorem cos_anti (hU : U ∈ unitary (BellOp H)) (h : U*V = -(V*U)) :
    cosOp U * V = -(V * cosOp U) := by
  rw [cosOp, smul_mul_assoc, mul_smul_comm, ← smul_neg, add_mul, mul_add,
    h, star_anti hU h, neg_add]

omit [CompleteSpace H] in
private theorem cubic_anti (h : A * B = -(B * A)) :
    cubic A * B = -(B * cubic A) := by
  have h3 : A^3 * B = -(B*A^3) := by
    have h2 : A^2 * B = B * A^2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc A B A, h, neg_mul, neg_neg, mul_assoc]
    rw [pow_succ, mul_assoc, h, mul_neg, ← mul_assoc, h2, mul_assoc]
  rw [cubic, smul_mul_assoc, mul_smul_comm, ← smul_neg, sub_mul, add_mul,
    add_mul, mul_sub, mul_add, mul_add, h3, h]
  abel

omit [CompleteSpace H] in
private theorem flip_anti (h : A * B = -(B * A)) : B*A = -(A*B) := by rw [h, neg_neg]

theorem P_anti (hU : U ∈ unitary (BellOp H)) (hV : V ∈ unitary (BellOp H))
    (h : U*V = -(V*U)) : P U * P V = -(P V * P U) := by
  have h0 := flip_anti (cos_anti hV (flip_anti (cos_anti hU h)))
  have h1 := cubic_anti (flip_anti h0)
  have h2 := cubic_anti h1
  have h3 := cubic_anti h2
  have h4 := cubic_anti (flip_anti h3)
  have h5 := cubic_anti h4
  have h6 := cubic_anti h5
  unfold P
  exact h6

theorem P_mem {M : VonNeumannAlgebra H} (hU : U ∈ M) : P U ∈ M := by
  let S := M.toStarSubalgebra
  have hc (T : BellOp H) (hT : T ∈ S) : cubic T ∈ S :=
    S.smul_mem (S.sub_mem (S.add_mem (S.add_mem hT hT) hT) (S.pow_mem hT 3)) _
  have h : U ∈ S := hU
  have hs : star U ∈ S := star_mem h
  exact hc _ (hc _ (hc _ (S.smul_mem (S.add_mem h hs) _)))


theorem bellPlus_sa (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (bellPlus A B) := by
  change star (bellPlus A B) = bellPlus A B
  simp [bellPlus, hA.star_eq, hB.star_eq]

theorem bellMinus_sa (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (bellMinus A B) := by
  change star (bellMinus A B) = bellMinus A B
  simp [bellMinus, hA.star_eq, hB.star_eq]

theorem bellPlus_contr (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ca : ‖A‖ ≤ 1) (cb : ‖B‖ ≤ 1) (h : A*B = -(B*A)) :
    ‖bellPlus A B‖ ≤ 1 := by
  have hsq : ‖A+B‖^2 ≤ 2 := by
    rw [pow_two, ← CStarRing.norm_star_mul_self, (hA.add hB).star_eq]
    have heq : (A+B)*(A+B) = A*A + B*B := by
      rw [add_mul, mul_add, mul_add, h]
      abel
    rw [heq]
    apply (norm_add_le _ _).trans
    have h1 := (norm_mul_le A A).trans ((mul_le_mul_of_nonneg_right ca (norm_nonneg _)).trans (by simpa using ca))
    have h2 := (norm_mul_le B B).trans ((mul_le_mul_of_nonneg_right cb (norm_nonneg _)).trans (by simpa using cb))
    linarith
  have hb : ‖A+B‖ ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [bellPlus, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt 2), mul_one]
  exact hb

theorem bellMinus_contr (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ca : ‖A‖ ≤ 1) (cb : ‖B‖ ≤ 1) (h : A*B = -(B*A)) :
    ‖bellMinus A B‖ ≤ 1 := by
  have e : A*(-B) = -((-B)*A) := by rw [mul_neg, neg_mul, h]
  simpa only [bellMinus, bellPlus, sub_eq_add_neg] using
    bellPlus_contr hA hB.neg ca ((norm_neg B).trans_le cb) e

theorem bellPlus_mem {M : VonNeumannAlgebra H} (hA : A ∈ M) (hB : B ∈ M) :
    bellPlus A B ∈ M := by
  let S := M.toStarSubalgebra
  exact S.smul_mem (S.add_mem hA hB) _

theorem bellMinus_mem {M : VonNeumannAlgebra H} (hA : A ∈ M) (hB : B ∈ M) :
    bellMinus A B ∈ M := by
  let S := M.toStarSubalgebra
  exact S.smul_mem (S.sub_mem hA hB) _


theorem unitary_star_commute (hU : U ∈ unitary (BellOp H)) (h : Commute U V) :
    Commute (star U) V := by
  have h1 : star U * U = 1 := hU.1
  have h2 : U * star U = 1 := hU.2
  rw [commute_iff_eq]
  calc
    star U * V = star U * V * (U * star U) := by rw [h2, mul_one]
    _ = star U * (V * U) * star U := by simp only [mul_assoc]
    _ = V * star U := by rw [h.symm.eq, ← mul_assoc, h1, one_mul]

theorem cosOp_commute (hU : U ∈ unitary (BellOp H)) (hV : V ∈ unitary (BellOp H))
    (h : Commute U V) : Commute (cosOp U) (cosOp V) := by
  have hc (T S : BellOp H) (hu : T ∈ unitary (BellOp H)) (hc : Commute T S) :
      Commute (cosOp T) S := by
    rw [commute_iff_eq, cosOp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      hc.eq, (unitary_star_commute hu hc).eq]
  exact (hc V (cosOp U) hV (hc U V hU h).symm).symm

theorem cosOp_close (hU : U ∈ unitary (BellOp H)) (hV : V ∈ unitary (BellOp H))
    (h : Commute U V) (x : H) : ‖cosOp U x - cosOp V x‖ ≤ ‖U x - V x‖ := by
  nontriviality H
  have hs : ‖star U x - star V x‖ ≤ ‖U x - V x‖ := by
    have he : star U - star V = star U * (star V * (V-U)) := by
      have hu : star U * U = 1 := hU.1
      have hv : star V * V = 1 := hV.1
      rw [mul_sub, hv, mul_sub, mul_one, (unitary_star_commute hV h.symm).eq,
        ← mul_assoc, hu, one_mul]
    rw [← sub_apply, he, mul_apply_eq_comp, mul_apply_eq_comp, sub_apply]
    apply (contraction_apply (le_of_eq ((norm_star U).trans (CStarRing.norm_of_mem_unitary hU))) _).trans
    exact (contraction_apply (le_of_eq ((norm_star V).trans (CStarRing.norm_of_mem_unitary hV))) _).trans (le_of_eq (norm_sub_rev _ _))
  rw [cosOp, cosOp, smul_apply, smul_apply, ← smul_sub, norm_smul,
    norm_div, norm_one, Complex.norm_ofNat, add_apply, add_apply,
    show U x + star U x - (V x + star V x) = U x - V x + (star U x - star V x) by abel]
  linarith [norm_add_le (U x - V x) (star U x - star V x)]

omit [CompleteSpace H] in
theorem cubic_commute (h : Commute A B) : Commute (cubic A) (cubic B) := by
  have hc (T S : BellOp H) (hc : Commute T S) : Commute (cubic T) S := by
    rw [commute_iff_eq, cubic, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      add_mul, add_mul, mul_add, mul_add, (hc.pow_left 3).eq, hc.eq]
  exact (hc B (cubic A) (hc A B h).symm).symm

omit [CompleteSpace H] in
theorem cubic_close (ca : ‖A‖ ≤ 1) (cb : ‖B‖ ≤ 1)
    (h : Commute A B) (x : H) : ‖cubic A x - cubic B x‖ ≤ 3 * ‖A x - B x‖ := by
  let d := A x - B x
  have he : (A^3) x - (B^3) x = A (A d) + B (A d) + B (B d) := by
    have hc (y : H) : B (A y) = A (B y) := by
      rw [← mul_apply_eq_comp, h.symm.eq, mul_apply_eq_comp]
    simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, d, map_sub, hc]
    abel
  have ht : ‖(A^3) x - (B^3) x‖ ≤ 3 * ‖d‖ := by
    rw [he]
    linarith [norm_add_le (A (A d)) (B (A d)), norm_add_le (A (A d) + B (A d)) (B (B d)),
      contraction_apply ca (A d), contraction_apply cb (A d), contraction_apply cb (B d),
      contraction_apply ca d, contraction_apply cb d]
  have hq : cubic A x - cubic B x =
      (1/2 : ℂ) • (d+d+d-((A^3) x - (B^3) x)) := by
    simp only [cubic, smul_apply, add_apply, sub_apply, d]
    module
  rw [hq, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  change _ ≤ 3 * ‖d‖
  linarith [norm_sub_le (d+d+d) ((A^3) x - (B^3) x),
    norm_add_le d d, norm_add_le (d+d) d]


theorem P_close (hU : U ∈ unitary (BellOp H)) (hV : V ∈ unitary (BellOp H))
    (h : Commute U V) (x : H) : ‖P U x - P V x‖ ≤ 27 * ‖U x - V x‖ := by
  have h0 := cosOp_close hU hV h x
  have c0 := cosOp_commute hU hV h
  have a0 := cosOp_contr hU
  have b0 := cosOp_contr hV
  have h1 := cubic_close a0 b0 c0 x
  have c1 := cubic_commute c0
  have a1 := cubic_contr (cosOp_sa U) a0
  have b1 := cubic_contr (cosOp_sa V) b0
  have h2 := cubic_close a1 b1 c1 x
  have c2 := cubic_commute c1
  have a2 := cubic_contr (cubic_sa (cosOp_sa U)) a1
  have b2 := cubic_contr (cubic_sa (cosOp_sa V)) b1
  have h3 := cubic_close a2 b2 c2 x
  unfold P
  linarith only [h0, h1, h2, h3]


variable {m : ℝ} {S T : BellOp H}

theorem bell_identity (W : FreeFieldVacuum m H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (S T : BellOp H) :
    chshVacuumValue W A B (bellPlus S T) (bellMinus S T) =
      2 * (Real.sqrt 2)⁻¹ *
        ((⟪A W.vacuum, S W.vacuum⟫_ℂ).re + (⟪B W.vacuum, T W.vacuum⟫_ℂ).re) := by
  simp only [chshVacuumValue, mul_apply_eq_comp, ← sa_move hA, ← sa_move hB, bellPlus,
    bellMinus, smul_apply, add_apply, sub_apply, inner_smul_right, inner_add_right,
    inner_sub_right, Complex.add_re, Complex.sub_re, Complex.mul_re,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem bell_cross (W : FreeFieldVacuum m H) (hU : U ∈ unitary (BellOp H))
    (hS : S ∈ unitary (BellOp H)) (h : Commute U S)
    (hd : ‖U W.vacuum - S W.vacuum‖ ≤ 1/10000)
    (hb : 73/100 ≤ ‖P U W.vacuum‖^2) :
    72/100 ≤ (⟪P U W.vacuum, P S W.vacuum⟫_ℂ).re := by
  have h1 := P_close hU hS h W.vacuum
  have h2 := (contraction_apply (P_contr hU) W.vacuum).trans (le_of_eq W.vacuum_norm)
  have h3 := re_inner_le_norm (𝕜 := ℂ) (P U W.vacuum) (P U W.vacuum - P S W.vacuum)
  have h4 := h3.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  rw [inner_sub_right, RCLike.re_to_complex, Complex.sub_re, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h4
  linarith only [hd, hb, h1, h4]


theorem bell_violation (W : FreeFieldVacuum m H) {L R : VonNeumannAlgebra H}
    {U V S T : BellOp H}
    (hU : U ∈ unitary (BellOp H)) (hV : V ∈ unitary (BellOp H))
    (hS : S ∈ unitary (BellOp H)) (hT : T ∈ unitary (BellOp H))
    (uL : U ∈ L) (vL : V ∈ L) (sR : S ∈ R) (tR : T ∈ R)
    (hst : S*T = -(T*S)) (hus : Commute U S) (hvt : Commute V T)
    (dus : ‖U W.vacuum - S W.vacuum‖ ≤ 1/10000)
    (dvt : ‖V W.vacuum - T W.vacuum‖ ≤ 1/10000)
    (bu : 73/100 ≤ ‖P U W.vacuum‖^2) (bv : 73/100 ≤ ‖P V W.vacuum‖^2) :
    ∃ a b c d : H →L[ℂ] H,
      a ∈ L ∧ b ∈ L ∧ c ∈ R ∧ d ∈ R ∧
      IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ IsSelfAdjoint c ∧ IsSelfAdjoint d ∧
      ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ 2 < |chshVacuumValue W a b c d| := by
  have h := P_anti hS hT hst
  have hs := P_sa S
  have ht := P_sa T
  have cs := P_contr hS
  have ct := P_contr hT
  refine ⟨P U, P V, bellPlus (P S) (P T), bellMinus (P S) (P T),
    P_mem uL, P_mem vL, bellPlus_mem (P_mem sR) (P_mem tR),
    bellMinus_mem (P_mem sR) (P_mem tR), P_sa U, P_sa V,
    bellPlus_sa hs ht, bellMinus_sa hs ht, P_contr hU, P_contr hV,
    bellPlus_contr hs ht cs ct h, bellMinus_contr hs ht cs ct h, ?_⟩
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [bell_identity W (P_sa U) (P_sa V), mul_assoc,
    lt_mul_iff_one_lt_right (by norm_num : (0:ℝ) < 2),
    ← div_eq_inv_mul, one_lt_div (by positivity : 0 < Real.sqrt 2)]
  have hsqrt : Real.sqrt 2 < 144/100 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hsqrt, bell_cross W hU hS hus dus bu, bell_cross W hV hT hvt dvt bv]

end PC285
end

-- Shell

/-!
The Fourier integral on the mass shell decays by integration by parts twice
in time. This works directly with the product norm of the spacetime domain.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace PC285
namespace Shell

def plane (m : ℝ) (p : PSpace) (x : Spacetime) : ℂ :=
  Complex.exp (Complex.I * ((dispersion m p * x.1 - ⟪p,x.2⟫_ℝ : ℝ) : ℂ))

def test (F : RealTestFunction) (x : Spacetime) := (F.1 x : ℂ)
def timeD (f : Spacetime → ℂ) (x : Spacetime) := fderiv ℝ f x (1,0)
def amp (m : ℝ) (p : PSpace) (f : Spacetime → ℂ) :=
  ∫ x : Spacetime, plane m p x * f x

theorem sm_test (F : RealTestFunction) : ContDiff ℝ ∞ (test F) :=
  Complex.ofRealCLM.contDiff.comp F.2.1

theorem cp_test (F : RealTestFunction) : HasCompactSupport (test F) :=
  F.2.2.comp_left (g := Complex.ofReal) (by simp)

theorem sm_timeD {f : Spacetime → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (timeD f) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem cp_timeD {f : Spacetime → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (timeD f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : Spacetime →L[ℝ] ℂ => L (1,0)) rfl

theorem norm_plane (m : ℝ) (p : PSpace) (x : Spacetime) :
    ‖plane m p x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem cont_disp (m : ℝ) : Continuous (dispersion m) := by
  unfold dispersion
  fun_prop

theorem sm_plane (m : ℝ) (p : PSpace) : ContDiff ℝ ∞ (plane m p) := by
  have h : ContDiff ℝ ∞ (fun x : Spacetime => dispersion m p * x.1 - ⟪p,x.2⟫_ℝ) := by
    exact (contDiff_const.mul contDiff_fst).sub ((innerSL ℝ p).contDiff.comp contDiff_snd)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

theorem time_plane (m : ℝ) (p : PSpace) (x : Spacetime) :
    timeD (plane m p) x = plane m p x * (Complex.I * (dispersion m p : ℂ)) := by
  have hd := ((sm_plane m p).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have hr := ((hasDerivAt_id' x.1).const_mul (dispersion m p)).sub_const ⟪p,x.2⟫_ℝ
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hr
  have he := (hc.const_mul Complex.I).cexp
  have hh : HasDerivAt (fun s => plane m p (s,x.2)) (timeD (plane m p) x) x.1 := hd
  rw [← hh.deriv]
  simpa [plane, Function.comp_def] using he.deriv

theorem integrable_prod {m : ℝ} {p : PSpace} {f : Spacetime → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => plane m p x * f x) :=
  ((sm_plane m p).continuous.mul hs.continuous).integrable_of_hasCompactSupport
    (hc.mul_left (f := plane m p))

theorem ibp {f : Spacetime → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (m : ℝ) (p : PSpace) :
    amp m p (timeD f) = -(Complex.I * (dispersion m p : ℂ) * amp m p f) := by
  have hi : Integrable (fun x => timeD (plane m p) x * f x) :=
    ((sm_timeD (sm_plane m p)).continuous.mul hs.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := timeD (plane m p)))
  let _ : (volume : Measure Spacetime).IsAddHaarMeasure := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure PSpace)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := ((1,0) : Spacetime)) (f := plane m p) (g := f) hi
    (integrable_prod (sm_timeD hs) (cp_timeD hc)) (integrable_prod hs hc)
    (fun x _ => (sm_plane m p).differentiable (by simp) x)
    (fun x _ => hs.differentiable (by simp) x)
  refine h.trans ?_
  unfold amp
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change timeD (plane m p) x * f x = _
  rw [time_plane]
  ring

theorem particle_cont (m : ℝ) (F : RealTestFunction) : Continuous (oneParticle m F) := by
  have hs := sm_test F
  have hc := cp_test F
  change Continuous (fun p : PSpace => ∫ x : Spacetime, plane m p x * test F x)
  apply continuous_of_dominated (bound := fun x => ‖test F x‖)
    (fun p => (integrable_prod (p := p) (m := m) hs hc).aestronglyMeasurable) _
    (hs.continuous.integrable_of_hasCompactSupport hc).norm
  · refine ae_of_all _ fun x => ?_
    have h := cont_disp m
    unfold plane
    fun_prop
  · intro p
    exact ae_of_all _ fun x => by simp [norm_plane]

theorem decay (m : ℝ) (F : RealTestFunction) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PSpace,
      dispersion m p ^ 2 * ‖oneParticle m F p‖ ≤ C := by
  let g := timeD (timeD (test F))
  refine ⟨∫ x, ‖g x‖, by positivity, fun p => ?_⟩
  have h : ‖amp m p g‖ ≤ ∫ x, ‖g x‖ := by
    unfold amp
    simpa only [norm_mul, norm_plane, one_mul] using
      norm_integral_le_integral_norm (μ := volume) (fun x => plane m p x * g x)
  have h0 : 0 ≤ dispersion m p := Real.sqrt_nonneg _
  change dispersion m p ^ 2 * ‖amp m p (test F)‖ ≤ _
  unfold g at h
  rw [ibp (sm_timeD (sm_test F)) (cp_timeD (cp_test F)), ibp (sm_test F) (cp_test F)] at h
  simpa only [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg h0,
    one_mul, ← mul_assoc, ← sq] using h


theorem disp_bounds (m : ℝ) (hm : 0 < m) (p : PSpace) :
    m ≤ dispersion m p ∧ ‖p‖ ≤ dispersion m p := by
  constructor
  · exact (Real.sqrt_sq hm.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (sq_nonneg _)))
  · exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem disp_pos (m : ℝ) (hm : 0 < m) (p : PSpace) : 0 < dispersion m p :=
  hm.trans_le (disp_bounds m hm p).1

theorem weight_pos (m : ℝ) (hm : 0 < m) (p : PSpace) : 0 < weight m p := by
  have h := disp_pos m hm p
  unfold weight
  positivity

theorem shell_cont (m : ℝ) (hm : 0 < m) (F : RealTestFunction) :
    Continuous (shellFn m F) := by
  have hw : Continuous (weight m) := by
    unfold weight
    refine continuous_const.div (continuous_const.mul (cont_disp m)) ?_
    intro p
    have h := disp_pos m hm p
    change 2 * (2 * Real.pi)^3 * dispersion m p ≠ 0
    positivity
  exact (particle_cont m F).mul (Complex.continuous_ofReal.comp hw.sqrt)

theorem envelope (m : ℝ) (hm : 0 < m) (F : RealTestFunction) :
    ∃ D : ℝ, ∀ p, ‖shellFn m F p‖ ^ 2 ≤ D * ((1 + ‖p‖) ^ 4)⁻¹ := by
  obtain ⟨C,hC,hd⟩ := decay m F
  let W := 1 / (2 * (2 * Real.pi)^3 * m)
  refine ⟨(((m⁻¹ + 1)^2 * C) * Real.sqrt W)^2, fun p => ?_⟩
  obtain ⟨hω, hp⟩ := disp_bounds m hm p
  have hw : weight m p ≤ W := by
    unfold weight W
    gcongr
  have hw' := Real.sqrt_le_sqrt hw
  have h₁ : 1 + ‖p‖ ≤ (m⁻¹+1) * dispersion m p := by
    rw [add_mul, one_mul]
    exact add_le_add ((inv_mul_cancel₀ hm.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hm.le))) hp
  have h₂ : (1 + ‖p‖)^2 * ‖oneParticle m F p‖ ≤ (m⁻¹+1)^2 * C := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₁ 2) (norm_nonneg _)) ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd p) (sq_nonneg _)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h₃ : ‖shellFn m F p‖ * (1+‖p‖)^2 ≤ ((m⁻¹+1)^2 * C) * Real.sqrt W := by
    rw [shellFn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_comm _ ((1+‖p‖)^2), ← mul_assoc]
    exact mul_le_mul h₂ hw' (Real.sqrt_nonneg _) (by positivity)
  simpa only [mul_pow, ← pow_mul, show 2*2=4 by rfl] using
    pow_le_pow_left₀ (by positivity) h₃ 2

end Shell
open Shell

theorem shell_memLp (m : ℝ) (hm : 0 < m) (F : RealTestFunction) :
    MemLp (shellFn m F) 2 volume := by
  have hc := shell_cont m hm F
  obtain ⟨D,hD⟩ := envelope m hm F
  have hi : Integrable (fun p : PSpace => ((1 + ‖p‖)^4)⁻¹) := by
    have h := integrable_one_add_norm (E := PSpace) (μ := volume)
      (show (Module.finrank ℝ PSpace : ℝ) < (4 : ℕ) by norm_num [PSpace])
    have hh : ∀ p : PSpace, 0 ≤ 1 + ‖p‖ := fun p => by positivity
    simpa only [Real.rpow_neg (hh _), Real.rpow_natCast] using h
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  refine (hi.const_mul D).mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hD p

def k (m : ℝ) (hm : 0 < m) (F : RealTestFunction) : ShellSpace :=
  (shell_memLp m hm F).toLp _

theorem k_ae (m : ℝ) (hm : 0 < m) (F : RealTestFunction) :
    (k m hm F : PSpace → ℂ) =ᵐ[volume] shellFn m F :=
  (shell_memLp m hm F).coeFn_toLp



theorem oneParticle_add (m : ℝ) (F G : RealTestFunction) (p : PSpace) :
    oneParticle m (F+G) p = oneParticle m F p + oneParticle m G p := by
  change amp m p (test (F+G)) = amp m p (test F) + amp m p (test G)
  unfold amp
  rw [← integral_add (integrable_prod (sm_test F) (cp_test F))
    (integrable_prod (sm_test G) (cp_test G))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [test, mul_add]

theorem oneParticle_scale (m a : ℝ) (F : RealTestFunction) (p : PSpace) :
    oneParticle m (scale a F) p = (a : ℂ) * oneParticle m F p := by
  unfold oneParticle
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [scale_apply, Complex.ofReal_mul]
  ring

theorem k_add (m : ℝ) (hm : 0 < m) (F G : RealTestFunction) :
    k m hm (F + G) = k m hm F + k m hm G := by
  apply Lp.ext
  filter_upwards [k_ae m hm (F+G), k_ae m hm F, k_ae m hm G,
    Lp.coeFn_add (k m hm F) (k m hm G)] with p hs hf hg h
  simp only [h, Pi.add_apply, hs, hf, hg, shellFn, oneParticle_add, add_mul]

theorem k_scale (m : ℝ) (hm : 0 < m) (a : ℝ) (F : RealTestFunction) :
    k m hm (scale a F) = (a : ℂ) • k m hm F := by
  apply Lp.ext
  filter_upwards [k_ae m hm (scale a F), k_ae m hm F,
    Lp.coeFn_smul (a : ℂ) (k m hm F)] with p hs hf h
  simp only [h, Pi.smul_apply, hs, hf, shellFn, oneParticle_scale, smul_eq_mul, mul_assoc]

theorem k_inner (m : ℝ) (hm : 0 < m) (F G : RealTestFunction) :
    oneParticleInner m F G = ⟪k m hm F, k m hm G⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [k_ae m hm F, k_ae m hm G] with p hf hg
  change _ * (weight m p : ℂ) = _
  rw [hf, hg]
  have h : (Real.sqrt (weight m p) : ℂ)^2 = (weight m p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (weight_pos m hm p).le
  simp only [shellFn, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  rw [← h]
  ring

end PC285
end

-- Coherent

noncomputable section
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder Topology
open Matrix Filter

namespace PC285.Coherent

variable {X K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Gram positivity on arbitrary index sets, tested on finite supports. -/
theorem gram_psd (k : X → K) : (Matrix.gram ℂ k).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram _ _, fun x => ?_⟩
  let f := x.sum fun i a => a • k i
  have h : 0 ≤ ⟪f,f⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
  unfold f at h
  rw [Finsupp.sum_inner] at h
  simp only [Finsupp.inner_sum] at h
  simpa only [inner_smul_left, inner_smul_right,
    Complex.star_def, Matrix.gram_apply, mul_assoc, mul_left_comm, mul_comm] using h

theorem power_psd (A : Matrix X X ℂ) (hA : A.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => A i j ^ n).PosSemidef := by
  induction n with
  | zero =>
    have h : (Matrix.of fun i j => A i j ^ 0) = Matrix.gram ℂ (fun _ : X => (1 : ℂ)) := by
      ext i j
      simp
    exact h.symm ▸ gram_psd _
  | succ n ih =>
    simpa only [pow_succ, Matrix.hadamard, Matrix.of_apply] using ih.hadamard hA

/-- Entrywise exponential, via Schur products and finite sums. -/
theorem exponential_psd (A : Matrix X X ℂ) (hA : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j)).PosSemidef := by
  let P (n : ℕ) := ∑ m ∈ Finset.range n,
    ((m.factorial : ℂ)⁻¹) • (Matrix.of fun i j => A i j ^ m)
  have hp (n : ℕ) : (P n).PosSemidef := by
    refine Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun m _ =>
      ((power_psd A hA m).smul ?_).nonneg)
    positivity
  have hlim (i j : X) : Tendsto (fun n => P n i j) atTop (𝓝 (Complex.exp (A i j))) := by
    simp only [P, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_comm (_ : ℂ)⁻¹, ← div_eq_mul_inv, Complex.exp]
    exact (Complex.exp' (A i j)).tendsto_limit
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, ← Complex.exp_conj]
    rw [← Complex.star_def, hA.1.apply]
  · refine ge_of_tendsto (x := atTop) (f := fun n => x.sum fun i a =>
      x.sum fun j b => star a * P n i j * b) ?_ (Eventually.of_forall fun n => (hp n).2 x)
    simp only [Finsupp.sum, Matrix.of_apply]
    exact tendsto_finsetSum x.support fun i _ => tendsto_finsetSum x.support fun j _ =>
      (tendsto_const_nhds.mul (hlim i j)).mul tendsto_const_nhds

def amplitude (x : K) : ℂ := Complex.exp (-(⟪x,x⟫_ℂ / 2))

def kernel (k : X → K) : Matrix X X ℂ :=
  Matrix.of fun i j => conj (amplitude (k i)) * amplitude (k j) * Complex.exp ⟪k i,k j⟫_ℂ

theorem kernel_psd (k : X → K) : (kernel k).PosSemidef := by
  have h := (gram_psd (fun i => amplitude (k i))).hadamard
    (exponential_psd _ (gram_psd k))
  convert h using 1
  ext i j
  simp [kernel, Matrix.hadamard, mul_comm]

end PC285.Coherent

-- KernelSpace

noncomputable section
open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Matrix UniformSpace

namespace PC285.Coherent

variable {X : Type}

@[instance_reducible] private def preCore (A : Matrix X X ℂ) (hA : A.PosSemidef) :
    PreInnerProductSpace.Core ℂ (X →₀ ℂ) where
  inner f g := f.sum fun i x => g.sum fun j y => star x * A i j * y
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    congr! 6
    simp only [← Complex.star_def, star_mul, star_star, hA.1.apply, mul_comm, mul_assoc]
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;>
      simp only [star_mul, ← Complex.star_def, Finsupp.mul_sum, ← mul_assoc, star_zero, zero_mul] <;>
      simp [mul_comm]
  re_inner_nonneg x := (Complex.nonneg_iff.mp (hA.2 x)).1

/-- Completing the span of point masses automatically divides out all zero-norm
relations. Every second realization of the same Gram matrix in the completion
is the image of the first by a linear isometry. -/
theorem kernel_space (A : Matrix X X ℂ) (hA : A.PosSemidef) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (v : X → H), (∀ i j, ⟪v i, v j⟫_ℂ = A i j) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ ∧
      ∀ w : X → H, (∀ i j, ⟪w i, w j⟫_ℂ = A i j) →
        ∃ L : H →ₗᵢ[ℂ] H, ∀ i, L (v i) = w i := by
  let : PreInnerProductSpace.Core ℂ (X →₀ ℂ) := preCore A hA
  let : SeminormedAddCommGroup (X →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (X →₀ ℂ) := .ofCore _
  let v : X → Completion (X →₀ ℂ) := fun i => (↑(Finsupp.single i (1 : ℂ)) : Completion (X →₀ ℂ))
  have hd (f g : X →₀ ℂ) :
      ⟪f,g⟫_ℂ = f.sum fun i x => g.sum fun j y => star x * A i j * y := rfl
  refine ⟨Completion (X →₀ ℂ), inferInstance, inferInstance, inferInstance, v, ?_, ?_, ?_⟩
  · intro i j
    unfold v
    rw [Completion.inner_coe, hd]
    simp
  · let S := (Submodule.span ℂ (Set.range v)).topologicalClosure
    change S = ⊤
    refine top_unique fun h _ => ?_
    refine Completion.induction_on h (Submodule.isClosed_topologicalClosure _) ?_
    intro f
    induction f using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg =>
      rw [Completion.coe_add]
      exact S.add_mem hf hg
    | single i a =>
      have hs : Finsupp.single i a = a • Finsupp.single i (1 : ℂ) := by simp
      rw [hs, Completion.coe_smul]
      exact S.smul_mem a (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩))
  · intro w hw
    let L : (X →₀ ℂ) →ₗ[ℂ] Completion (X →₀ ℂ) := Finsupp.linearCombination ℂ w
    have hL (f g : X →₀ ℂ) : ⟪L f, L g⟫_ℂ = ⟪f,g⟫_ℂ := by
      simp only [L, Finsupp.linearCombination_apply, hd]
      rw [Finsupp.sum_inner]
      simp only [Finsupp.inner_sum]
      simp only [inner_smul_left, inner_smul_right, hw, Complex.star_def, mul_comm]
    let U : (X →₀ ℂ) →ₗᵢ[ℂ] Completion (X →₀ ℂ) :=
      { toLinearMap := L
        norm_map' := fun f => by
          rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hL, ← norm_eq_sqrt_re_inner] }
    refine ⟨U.fromCompletion, fun i => ?_⟩
    rw [show v i = (↑(Finsupp.single i (1 : ℂ)) : Completion (X →₀ ℂ)) from rfl,
      LinearIsometry.fromCompletion_apply_coe]
    change Finsupp.linearCombination ℂ w (Finsupp.single i (1 : ℂ)) = _
    simp

end PC285.Coherent

-- Vacuum

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace PC285

namespace Coherent

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def phase (x y : K) := Complex.exp ((⟪y,x⟫_ℂ - ⟪x,y⟫_ℂ) / 2)

theorem phase_im (x y : K) :
    phase x y = Complex.exp (-(Complex.I * ((⟪x,y⟫_ℂ).im : ℂ))) := by
  unfold phase
  apply congrArg Complex.exp
  rw [← inner_conj_symm y x, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
  generalize ⟪x,y⟫_ℂ = z
  apply Complex.ext <;> simp
  ring

theorem translated {X : Type} (k : X → K) (x : K) (i j : X) :
    conj (phase x (k i)) * (phase x (k j) * kernel (fun a => x + k a) i j) =
    kernel k i j := by
  simp only [phase, kernel, Matrix.of_apply, amplitude, ← Complex.exp_conj, map_div₀,
    map_neg, map_add, map_sub, map_ofNat, inner_conj_symm, inner_add_left, inner_add_right,
    ← Complex.exp_add]
  congr 1
  ring

theorem cocycle (x y z : K) :
    phase y z * phase x (y + z) = phase x y * phase (x + y) z := by
  simp only [phase, inner_add_left, inner_add_right, ← Complex.exp_add]
  congr 1
  ring

private def nullTest : RealTestFunction :=
  ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero⟩

private def negTest (F : RealTestFunction) : RealTestFunction :=
  ⟨fun x => -F.1 x, F.2.1.neg, F.2.2.neg⟩

private theorem add_null (F : RealTestFunction) : F + nullTest = F := by
  apply Subtype.ext
  funext x
  exact add_zero (F.1 x)

private theorem add_neg (F : RealTestFunction) : F + negTest F = nullTest := by
  apply Subtype.ext
  funext x
  exact add_neg_cancel (F.1 x)

private theorem add_assocT (F G J : RealTestFunction) :
    F + (G + J) = (F + G) + J := by
  apply Subtype.ext
  funext x
  exact (add_assoc (F.1 x) (G.1 x) (J.1 x)).symm

end Coherent

open Coherent

theorem exists_vacuum {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (m : ℝ) (k : RealTestFunction → K)
    (hadd : ∀ F G, k (F+G) = k F + k G)
    (hinn : ∀ F G, oneParticleInner m F G = ⟪k F,k G⟫_ℂ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (FreeFieldVacuum m H) := by
  obtain ⟨H, hH, iH, cH, v, hv, hd, hU⟩ := kernel_space (kernel k) (kernel_psd k)
  have hz : k nullTest = 0 := by
    have h := hadd nullTest nullTest
    rw [add_null] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hn (F) : k (negTest F) = -k F := by
    have h := hadd F (negTest F)
    rw [add_neg, hz] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hW (F : RealTestFunction) : ∃ L : H →ₗᵢ[ℂ] H,
      ∀ G, L (v G) = phase (k F) (k G) • v (F+G) := by
    apply hU (fun G => phase (k F) (k G) • v (F+G))
    intro G J
    rw [inner_smul_left, inner_smul_right, hv]
    simpa only [kernel, Matrix.of_apply, hadd] using translated k (k F) G J
  choose L hL using hW
  let W (F : RealTestFunction) := (L F).toContinuousLinearMap
  have act (F G) : W F (v G) = phase (k F) (k G) • v (F+G) := hL F G
  have dense := Submodule.dense_iff_topologicalClosure_eq_top.mpr hd
  have hmul (F G) : W F * W G = phase (k F) (k G) • W (F+G) := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨J, rfl⟩
    change W F (W G (v J)) = phase (k F) (k G) • W (F+G) (v J)
    simp only [act, map_smul, smul_smul, hadd, cocycle, add_assocT]
  have hzero : W nullTest = 1 := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨J, rfl⟩
    have h : nullTest + J = J := by
      apply Subtype.ext
      funext x
      exact zero_add (J.1 x)
    simp [act, h, hz, phase]
  have hunit (F) : W F ∈ unitary (H →L[ℂ] H) := by
    have hs : star (W F) * W F = 1 := by
      rw [star_eq_adjoint]
      exact (L F).adjoint_comp_self
    have hr : W F * W (negTest F) = 1 := by
      rw [hmul, Coherent.add_neg, hzero, hn]
      simp [phase]
    have hstar : star (W F) = W (negTest F) := by
      calc
        _ = star (W F) * (W F * W (negTest F)) := by rw [hr, mul_one]
        _ = _ := by rw [← mul_assoc, hs, one_mul]
    exact ⟨hs, hstar.symm ▸ hr⟩
  have hero (F) : W F (v nullTest) = v F := by
    simp [act, add_null, hz, phase]
  refine ⟨H, hH, iH, cH, ⟨W, v nullTest, hunit, ?_, ?_, ?_, ?_⟩⟩
  · intro F G
    rw [hmul, phase_im, hinn]
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hv]
    simp [kernel, hz, amplitude]
  · intro F
    rw [hero, hv, hinn]
    simp [kernel, hz, amplitude, Complex.ofReal_exp, inner_self_eq_norm_sq_to_K]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · simpa only [hero] using hd

end PC285

-- ShellVacuum

namespace PC285

/-- The free massive scalar field in the vacuum representation for the mass
shell and normalization specified in the problem. -/
theorem massive_vacuum (m : ℝ) (hm : 0 < m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (FreeFieldVacuum m H) :=
  exists_vacuum m (k m hm) (k_add m hm) (k_inner m hm)

end PC285

-- WeylFinal

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

def bundleK (m : ℝ) (hm : 0 < m) : Packet m :=
  ⟨k m hm,k_add m hm,k_scale m hm,k_inner m hm⟩

def Bridge (m d : ℝ) (hm : 0 < m) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
  ∃ (L R : Set Spacetime) (F G S T : RealTestFunction),
    IsOpen L ∧ L.Nonempty ∧ IsOpen R ∧ R.Nonempty ∧ SpacelikeSeparatedAtLeast d L R ∧
    tsupport F.1 ⊆ L ∧ tsupport G.1 ⊆ L ∧ tsupport S.1 ⊆ R ∧ tsupport T.1 ⊆ R ∧
    c ≤ (oneParticleInner m S T).im ∧
    (oneParticleInner m F S).im = 0 ∧ (oneParticleInner m G T).im = 0 ∧
    ‖k m hm F - k m hm S‖^2 ≤ δ ∧ ‖k m hm G + k m hm T‖^2 ≤ δ

theorem weyl_local {m : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FreeFieldVacuum m H) {L : Set Spacetime} {F : RealTestFunction}
    (hf : tsupport F.1 ⊆ L) : V.weyl F ∈ localAlgebra V L := by
  rw [localAlgebra, generatedVNA, VonNeumannAlgebra.mem_commutant_iff]
  intro X hX
  rw [commutantOf] at hX
  exact ((StarSubalgebra.mem_centralizer_iff ℂ |>.mp hX (V.weyl F) ⟨F,hf,rfl⟩).1).symm

theorem scale_local {L : Set Spacetime} {F : RealTestFunction}
    (hf : tsupport F.1 ⊆ L) (a : ℝ) : tsupport (scale a F).1 ⊆ L := by
  refine Set.Subset.trans (closure_mono ?_) hf
  intro x hx
  exact fun h => hx (by rw [scale_apply,h,mul_zero])

theorem gauge_bound {c d : ℝ} (hc : 0 < c) (hd : c ≤ d) :
    (π / 2 / d)^2 * (c^2 / 400000000) ≤ 1/100000000 := by
  have hdp : 0 < d := hc.trans_le hd
  have h : π / 2 / d * c ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hdp]
    nlinarith [Real.pi_le_four]
  have hn : 0 ≤ π / 2 / d * c := by positivity
  nlinarith [show (π/2/d * c)^2 ≤ 4 by nlinarith]

theorem big {m : ℝ} (B : Packet m) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : FreeFieldVacuum m H) (F : RealTestFunction) :
    73/100 ≤ ‖P (V.weyl F) V.vacuum‖^2 := by
  linarith [B.moment_ten V F, P_gap (V.weyl_mem_unitary F) V.vacuum_norm]

theorem bridge_implies_answer (hb : ∀ m : ℝ, ∀ hm : 0 < m, ∀ d : ℝ, 0 < d → Bridge m d hm) :
    ∀ m : ℝ, 0 < m → ∀ d : ℝ, 0 < d →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (V : FreeFieldVacuum m H)
        (O₁ O₂ : Set Spacetime),
        IsOpen O₁ ∧ O₁.Nonempty ∧ IsOpen O₂ ∧ O₂.Nonempty ∧
        SpacelikeSeparatedAtLeast d O₁ O₂ ∧
        ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
          A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
          B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
          IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
          ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
          2 < |chshVacuumValue V A₀ A₁ B₀ B₁| := by
  intro m hm d hd
  obtain ⟨H,hg,hi,hc,⟨V⟩⟩ := massive_vacuum m hm
  let B := bundleK m hm
  obtain ⟨c,hcp,hc⟩ := hb m hm d hd
  obtain ⟨L,R,F,G,S,T,hlo,hln,hro,hrn,hsp,hF,hG,hS,hT,hq,hfs,hgt,hd1,hd2⟩ :=
    hc (min (1/100000000) (c^2/400000000)) (by positivity)
  refine ⟨H,hg,hi,‹CompleteSpace H›,V,L,R,hlo,hln,hro,hrn,hsp,?_⟩
  let a := π / 2 / (oneParticleInner m S T).im
  have hst : (oneParticleInner m S (scale a T)).im = π / 2 := by
    have hs := B.scaled 1 a S T
    rw [scale_one,Complex.ofReal_one,one_mul] at hs
    rw [hs, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact div_mul_cancel₀ _ (hcp.trans_le hq).ne'
  have hgt' : (oneParticleInner m (scale (-a) G) (scale a T)).im = 0 := by
    rw [B.scaled, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_im, hgt]
    ring
  have hdt : ‖B.k (scale (-a) G) - B.k (scale a T)‖^2 ≤ 1 / 100000000 := by
    rw [B.scaleK, B.scaleK, Complex.ofReal_neg, neg_smul, sub_eq_add_neg, ← neg_add,
      ← smul_add, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (hd2.trans (min_le_right _ _)) (sq_nonneg a)).trans
      (gauge_bound hcp hq)
  exact bell_violation V (V.weyl_mem_unitary F) (V.weyl_mem_unitary (scale (-a) G))
    (V.weyl_mem_unitary S) (V.weyl_mem_unitary (scale a T))
    (weyl_local V hF) (weyl_local V (scale_local hG (-a))) (weyl_local V hS)
    (weyl_local V (scale_local hT a)) (B.weyl_anti V S _ hst)
    (B.weyl_comm V F S hfs) (B.weyl_comm V _ _ hgt')
    (B.weyl_near V F S hfs (hd1.trans (min_le_left _ _))) (B.weyl_near V _ _ hgt' hdt)
    (big B V _) (big B V _)

end PC285
end

-- Connect

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

namespace Slices

theorem kernel_ri (m l σ τ : ℝ) (A B : Planar) (g : Cut) (hl : 0 < l)
    (hs : |σ| = 1) (ht : |τ| = 1) (hs' : σ ≠ 0) (ht' : τ ≠ 0) :
    (oneParticleInner m (liftTest A g σ l hs' hl) (liftTest B g τ l ht' hl)).re =
      cr m l σ τ A B g ∧
    (oneParticleInner m (liftTest A g σ l hs' hl) (liftTest B g τ l ht' hl)).im =
      ci m l σ τ A B g := by
  rw [lift_inner _ _ _ _ _ _ _ _ hs ht]
  simp [cr,ci,Complex.mul_re,Complex.mul_im]

def minus (A : Planar) (g : Cut) (l : ℝ) (hl : 0 < l) :=
  liftTest A g (-1) l (by norm_num) hl

def plus (A : Planar) (g : Cut) (l : ℝ) (hl : 0 < l) :=
  liftTest A g 1 l one_ne_zero hl

theorem lift_real (m l : ℝ) (hl : 0 < l) (A : Planar) (g : Cut) :
    (oneParticleInner m (minus A g l hl) (plus A g l hl)).im = 0 := by
  unfold minus plus
  rw [(kernel_ri _ _ _ _ _ _ _ _ (by simp) (by simp) _ _).2,ci,raw_real,mul_zero]

theorem norms_match (m l : ℝ) (hm : 0 < m) (hl : 0 < l) (A : Planar) (g : Cut) :
    ‖k m hm (minus A g l hl) - k m hm (plus A g l hl)‖^2 = negCost m l A g ∧
    ‖k m hm (minus A g l hl) + k m hm (plus A g l hl)‖^2 = posCost m l A g := by
  have hdiag (F : RealTestFunction) : ‖k m hm F‖^2 = (oneParticleInner m F F).re := by
    rw [(bundleK m hm).diag,Complex.ofReal_re]
    rfl
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex, ← k_inner m hm, hdiag]
  unfold minus plus
  rw [(kernel_ri m l (-1) (-1) A A g hl (by simp) (by simp) _ _).1,
    (kernel_ri m l 1 1 A A g hl (by simp) (by simp) _ _).1,
    (kernel_ri m l (-1) 1 A A g hl (by simp) (by simp) _ _).1,negCost,posCost]
  constructor <;> ring


theorem obtain_scale (m δ : ℝ) (hm : 0 < m) (R S : Planar) (g : Cut)
    (hg : 0 < gain g) (hp : 1/4 < (planePair m (R.onShell m) (S.onShell m)).im)
    (hr : planeCost m (fun p => R.onShell m p - R.onShell m (-p)) < δ / gain g)
    (hs : planeCost m (fun p => S.onShell m p + S.onShell m (-p)) < δ / gain g) :
    ∃ l : ℝ, 0 < l ∧ gain g / 4 < ci m l 1 1 R S g ∧
      negCost m l R g < δ ∧ posCost m l S g < δ := by
  have hi := (ci_limit m hm R S g).eventually_const_lt
    (show gain g / 4 < _ by nlinarith)
  have hn := (neg_limit m hm R g).eventually_lt_const
    (show _ < δ by rw [mul_comm]; exact (lt_div_iff₀ hg).mp hr)
  have hj := (pos_limit m hm S g).eventually_lt_const
    (show _ < δ by rw [mul_comm]; exact (lt_div_iff₀ hg).mp hs)
  have he : ∀ᶠ (l : ℝ) in 𝓝[>] 0, 0 < l ∧ gain g / 4 < ci m l 1 1 R S g ∧
      negCost m l R g < δ ∧ posCost m l S g < δ :=
    (show ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l from self_mem_nhdsWithin).and
      ((hi.and (hn.and hj)).filter_mono nhdsWithin_le_nhds)
  exact he.exists

end Slices

end PC285
end

-- SqueezeCore

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Real Topology FourierTransform SchwartzMap
namespace PC285.Squeeze

def cfun (f : Cut) := fun x : ℝ => (f x : ℂ)

theorem csm (f : Cut) : ContDiff ℝ ∞ (cfun f) :=
  Complex.ofRealCLM.contDiff.comp f.sm

theorem ccp (f : Cut) : HasCompactSupport (cfun f) :=
  f.cp.comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem cint (f : Cut) : Integrable (cfun f) :=
  (csm f).continuous.integrable_of_hasCompactSupport (ccp f)

def ftSchwartz (f : Cut) : 𝓢(ℝ, ℂ) := 𝓕 ((ccp f).toSchwartzMap (csm f))

theorem ft_eq (f : Cut) : (ftSchwartz f : ℝ → ℂ) = f.ft := rfl

theorem ft_bound (f : Cut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f.ft p‖ ≤ C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (ftSchwartz f), ?_, ?_⟩
  · exact (norm_nonneg _).trans ((ftSchwartz f).norm_le_seminorm ℝ 0)
  · exact fun p => (ftSchwartz f).norm_le_seminorm ℝ p

theorem ft_weight (m : ℝ) (f : Cut) :
    Integrable (fun p : ℝ => (m + |p|) * ‖f.ft p‖) := by
  have a := ((ftSchwartz f).integrable (μ := volume)).norm.const_mul m
  have b := (ftSchwartz f).integrable_pow_mul volume 1
  simpa only [ft_eq, Real.norm_eq_abs, pow_one, add_mul] using! a.add b

def energy (m : ℝ) (f : Cut) := ∫ p : ℝ, (m + |p|) * ‖f.ft p‖^2

theorem energy_int (m : ℝ) (f : Cut) :
    Integrable (fun p : ℝ => (m + |p|) * ‖f.ft p‖^2) := by
  obtain ⟨C, -, hC⟩ := ft_bound f
  have h : Continuous f.ft := (ftSchwartz f).continuous
  have hs := (ft_weight m f).bdd_mul (c := C) h.norm.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa using hC p)
  simpa only [sq, mul_left_comm] using hs

def shrink (f : Cut) (r : ℝ) (hr : 0 < r) : Cut :=
  ⟨fun x => f (r⁻¹*x), f.sm.comp (contDiff_const.mul contDiff_id), by
    simpa only [smul_eq_mul] using f.cp.comp_smul (c := r⁻¹) (inv_ne_zero hr.ne')⟩

theorem ft_shrink (f : Cut) (r : ℝ) (hr : 0 < r) (p : ℝ) :
    (shrink f r hr).ft p = (r : ℂ) * f.ft (r*p) := by
  simp only [Cut.ft, Real.fourier_real_eq]
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => 𝐞 (-(x * (r*p))) • (f x : ℂ)) r⁻¹
  rw [inv_inv, abs_of_pos hr, Complex.real_smul] at h
  convert h using 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp [shrink]
  rw [show r⁻¹*x*(r*p) = x*p by field_simp]

theorem energy_shrink (m : ℝ) (hm : 0 < m) (f : Cut) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) : energy m (shrink f r hr) ≤ energy m f := by
  let d := fun p : ℝ => (m + |p|) * ‖f.ft p‖^2
  have hd : Integrable d := energy_int m f
  calc
    _ ≤ ∫ p : ℝ, r * d (r*p) := by
      apply integral_mono (energy_int _ _) ((hd.comp_mul_left' hr.ne').const_mul r)
      intro p
      simp only [ft_shrink, norm_mul, Complex.norm_real, Real.norm_eq_abs, d,
        abs_mul, abs_of_pos hr]
      have h := mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hr1))
        (mul_nonneg hr.le (sq_nonneg ‖f.ft (r*p)‖))
      linarith only [h]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rfl

theorem ft_integrable (f : Cut) (p : ℝ) :
    Integrable (fun x : ℝ => 𝐞 (-(x*p)) • (f x : ℂ)) := by
  simpa only [Real.inner_apply, mul_comm, cfun] using! (Real.fourierIntegral_convergent_iff p).mpr (cint f)

def average (f g : Cut) : Cut :=
  ⟨fun x => (1/2:ℝ)*(f x+g x), contDiff_const.mul (f.sm.add g.sm),
    (f.cp.add g.cp).mul_left⟩

theorem ft_average (f g : Cut) (p : ℝ) :
    (average f g).ft p = (1/2:ℂ)*(f.ft p + g.ft p) := by
  simp only [Cut.ft, Real.fourier_real_eq, average, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add]
  rw [← integral_add (ft_integrable f p) (ft_integrable g p), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [Circle.smul_def, mul_add, mul_comm, mul_assoc]

end PC285.Squeeze

-- SqueezeEnergy

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Real Topology
namespace PC285.Squeeze

/-- The shrinking copy has the same or lower energy. Its cross term with a
fixed copy is small by the supremum estimate for its rescaled transform. -/
theorem energy_average (m : ℝ) (hm : 0 < m) (f : Cut) :
    ∃ C : ℝ, ∀ (r : ℝ) (hr : 0 < r), r ≤ 1 →
       energy m (average f (shrink f r hr)) ≤ energy m f / 2 + r * C := by
  obtain ⟨B, -, hB⟩ := ft_bound f
  let K := fun p : ℝ => (m + |p|) * ‖f.ft p‖
  have hK : Integrable K := ft_weight _ _
  refine ⟨B / 2 * ∫ p, K p, fun r hr hr1 => ?_⟩
  let g := shrink f r hr
  have h : ∀ p, ‖g.ft p‖ ≤ r * B := by
    intro p
    unfold g
    rw [ft_shrink, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hB _) hr.le
  let D := fun (u : Cut) (p : ℝ) => (m + |p|) * ‖u.ft p‖^2
  have hi (u : Cut) : Integrable (D u) := energy_int _ _
  have hii : Integrable (fun p => 1/4 * D f p + 1/4 * D g p) :=
    ((hi f).const_mul (1/4:ℝ)).add ((hi g).const_mul (1/4:ℝ))
  calc
    _ ≤ ∫ p, 1/4 * D f p + 1/4 * D g p + (r*B/2) * K p := by
      apply integral_mono (energy_int _ _)
        (hii.add (hK.const_mul (r*B/2)))
      intro p
      change (m + |p|) * ‖(average f g).ft p‖^2 ≤ _
      rw [ft_average, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      have h1 := sq_le_sq₀ (norm_nonneg (f.ft p + g.ft p))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr (norm_add_le _ _)
      have h2 := mul_le_mul_of_nonneg_left (h p) (norm_nonneg (f.ft p))
      have hn : 0 ≤ m + |p| := by positivity
      dsimp only [D, K, Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left h1 hn, mul_le_mul_of_nonneg_left h2 hn]
    _ = 1/4 * energy m f + 1/4 * energy m g + (r*B/2) * ∫ p, K p := by
      rw [integral_add hii (hK.const_mul _),
        integral_add ((hi f).const_mul _) ((hi g).const_mul _)]
      simp only [integral_const_mul, energy, D]
    _ ≤ _ := by
      have hs : energy m g ≤ energy m f := energy_shrink m hm f r hr hr1
      linarith only [hs]

def Flat (f : Cut) : Prop :=
  (∀ x : ℝ, f (-x) = f x) ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, |x| < a → f x = 1

theorem flat_shrink {f : Cut} (hf : Flat f) (r : ℝ) (hr : 0 < r) :
    Flat (shrink f r hr) := by
  obtain ⟨hs, a, ha, h⟩ := hf
  refine ⟨fun x => ?_, r*a, by positivity, fun x hx => ?_⟩
  · simp [shrink, hs]
  · apply h
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hx

theorem flat_average {f g : Cut} (hf : Flat f) (hg : Flat g) :
    Flat (average f g) := by
  obtain ⟨hs, a, ha, h⟩ := hf
  obtain ⟨ht, b, hb, k⟩ := hg
  refine ⟨fun x => ?_, min a b, lt_min ha hb, fun x hx => ?_⟩
  · simp [average, hs, ht]
  · obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
    norm_num [average, h x h1, k x h2]

theorem small_factor (C δ : ℝ) (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * C < δ := by
  let r := min 1 (δ / (|C|+1))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  calc
    _ < r * (|C| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self C]) hr
    _ ≤ _ := (le_div_iff₀ (by positivity : 0 < |C| + 1)).mp (min_le_right _ _)

/-- Arbitrarily small inhomogeneous H^(1/2) cost at fixed central value. -/
theorem small_flat (m ε : ℝ) (hm : 0 < m) (he : 0 < ε) :
    ∃ f : Cut, Flat f ∧ energy m f < ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : Cut := ⟨b, b.contDiff, b.hasCompactSupport⟩
  have hf : Flat f := by
    refine ⟨b.neg, 1, by norm_num, fun x hx => b.one_of_mem_closedBall ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx.le
  let K := |energy m f| + 1
  have hK : 0 < K := by unfold K; positivity
  have aux (n : ℕ) : ∃ g : Cut, Flat g ∧ energy m g ≤ (3/4:ℝ)^n * K := by
    induction n with
    | zero =>
      refine ⟨f, hf, ?_⟩
      simp only [pow_zero, one_mul, K]
      linarith [le_abs_self (energy m f)]
    | succ n ih =>
      obtain ⟨g, hg, hge⟩ := ih
      obtain ⟨C,hC⟩ := energy_average m hm g
      obtain ⟨r, hr, hr1, hrC⟩ := small_factor C ((3/4:ℝ)^n * K / 4) (by positivity)
      refine ⟨average g (shrink g r hr), flat_average hg (flat_shrink hg r hr), ?_⟩
      rw [pow_succ]
      linarith only [hC r hr hr1, hrC, hge]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hK) (by norm_num : (3/4:ℝ) < 1)
  obtain ⟨g,hg,h⟩ := aux n
  exact ⟨g, hg, h.trans_lt ((lt_div_iff₀ hK).mp hn)⟩

end PC285.Squeeze

-- SqueezePair

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Real Topology FourierTransform
namespace PC285.Squeeze

theorem bounded (f : Cut) : ∃ R : ℝ, ∀ x : ℝ, R < |x| → f x = 0 := by
  obtain ⟨R,hR⟩ := f.cp.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => ?_⟩
  by_contra h
  have h' := hR (subset_tsupport _ h)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h'
  exact hx.not_ge h'

theorem fit (m δ a : ℝ) (hm : 0 < m) (he : 0 < δ) (ha : 0 < a) :
    ∃ f : Cut, Flat f ∧ energy m f < δ ∧ ∀ x : ℝ, a ≤ |x| → f x = 0 := by
  obtain ⟨f,hf,h⟩ := small_flat m δ hm he
  obtain ⟨R,hR⟩ := bounded f
  obtain ⟨r, hr, hr1, hrR⟩ := small_factor R a ha
  refine ⟨shrink f r hr, flat_shrink hf _ _, (energy_shrink _ hm _ _ hr hr1).trans_lt h,
    fun x hx => hR _ ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
  exact (lt_inv_mul_iff₀ hr).mpr (hrR.trans_le hx)

theorem right (u : Cut) (a : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, |x| < a → u x = 0) :
    ∃ f : Cut, (∀ x, f x = if 0 < x then u x else 0) ∧
      (∀ x, f x ≠ 0 → a ≤ x) := by
  let v := fun x : ℝ => if 0 < x then u x else 0
  have hz (x : ℝ) (hx : x < a) : v x = 0 := by
    unfold v
    split_ifs with hp
    · exact h _ (by rwa [abs_of_pos hp])
    · rfl
  have sm : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hp : 0 < x
    · refine u.sm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hp] with y hy
      exact ite_eq_left hy
    · have hx : x < a := (le_of_not_gt hp).trans_lt ha
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hx] with y hy
      exact hz y hy
  have cp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact u.cp.isCompact ?_
    intro x hx
    refine subset_tsupport _ ?_
    change u x ≠ 0
    change v x ≠ 0 at hx
    intro he
    exact hx (by simp [v, he])
  exact ⟨⟨v,sm,cp⟩, fun _ => rfl, fun x hx => le_of_not_gt fun ha => hx (hz x ha)⟩

theorem flat_deriv {v : Cut} {a : ℝ} (h : ∀ x : ℝ, |x| < a → v x = 1) :
    ∀ x : ℝ, |x| < a → deriv v.val x = 0 := by
  intro x hx
  have he : v.val =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact h y hy
  rw [he.deriv_eq, deriv_const]

theorem out_deriv {v : Cut} {a : ℝ} (h : ∀ x : ℝ, a ≤ |x| → v x = 0) :
    ∀ x : ℝ, a < |x| → deriv v.val x = 0 := by
  intro x hx
  have he : v.val =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h y (le_of_lt hy)
  rw [he.deriv_eq, deriv_const]

def slope (v : Cut) : Cut :=
  ⟨fun x => -deriv v.val x, (contDiff_infty_iff_deriv.mp v.sm).2.neg, v.cp.deriv.neg⟩

def gap (u w : Cut) : Cut :=
  ⟨fun x => u x - w x, u.sm.sub w.sm, u.cp.sub w.cp⟩

theorem integral_slope (v : Cut) (hv : Flat v) :
    (∫ x in Ioi (0:ℝ), slope v x) = 1 := by
  obtain ⟨R, hR⟩ := bounded v
  have ht : Tendsto v.val atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (hR _ (hx.trans_le (le_abs_self x))).symm
  obtain ⟨hd, hs⟩ := contDiff_infty_iff_deriv.mp v.sm
  have hi := hs.continuous.integrable_of_hasCompactSupport (μ := volume) v.cp.deriv
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => (hd x).hasDerivAt) hi.integrableOn ht
  obtain ⟨-, a, ha, h⟩ := hv
  change (∫ x in Ioi (0:ℝ), -deriv v.val x) = 1
  rw [integral_neg, he, h 0 (by simpa)]
  norm_num

/-- Three nested plateaus. The middle derivative is identically paired
with one on its support. The two outside plateaus cancel near zero. -/
theorem paired (m δ : ℝ) (hm : 0 < m) (he : 0 < δ) :
    ∃ (f g u v w : Cut) (b : ℝ), 0 < b ∧
      (∀ x, f x ≠ 0 → b ≤ x) ∧ (∀ x, g x ≠ 0 → b ≤ x) ∧
      (∫ x : ℝ, f x * g x) = 1 ∧
      (∀ x, f x - f (-x) = slope v x) ∧ (∀ x, g x + g (-x) = gap u w x) ∧
      energy m u < δ ∧ energy m v < δ ∧ energy m w < δ := by
  obtain ⟨u,⟨hu, a, ha, hu1⟩, eu⟩ := small_flat m δ hm he
  obtain ⟨v,hv, ev, hv0⟩ := fit m δ (a/2) hm he (by positivity)
  have hi := integral_slope v hv
  obtain ⟨hv,c,hc,hv1⟩ := hv
  obtain ⟨w,⟨hw,d,hd,hw1⟩, ew, hw0⟩ := fit m δ c hm he hc
  have hs (x : ℝ) (hx : |x| < c) : slope v x = 0 := by
    simp [slope, flat_deriv hv1 x hx]
  have hg (x : ℝ) (hx : |x| < min a d) : gap u w x = 0 := by
    simp [gap, hu1 _ (lt_min_iff.mp hx).1, hw1 _ (lt_min_iff.mp hx).2]
  obtain ⟨f,hf,bf⟩ := right _ _ hc hs
  obtain ⟨g,ht,bg⟩ := right _ _ (lt_min ha hd) hg
  refine ⟨f,g,u,v,w,min c (min a d), lt_min hc (lt_min ha hd),
    fun x h => (min_le_left _ _).trans (bf x h), fun x h => (min_le_right _ _).trans (bg x h),
    ?_, ?_, ?_, eu,ev,ew⟩
  · rw [← hi, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [hf, ht, Set.indicator, mem_Ioi]
    split_ifs
    · by_cases h : slope v x = 0
      · rw [h, zero_mul]
      have h1 : c ≤ |x| := le_of_not_gt fun hx => h (hs x hx)
      have h2 : |x| ≤ a/2 := le_of_not_gt fun hx => h (by simp [slope, out_deriv hv0 x hx])
      simp [gap, hu1 x (by linarith), hw0 x h1]
    · simp
  · intro x
    have hod : deriv v.val x = -deriv v.val (-x) := by
      simpa only [hv] using deriv_comp_neg v.val x
    rw [hf, hf]
    rcases lt_trichotomy 0 x with hx|hx|hx
    · simp [hx, not_lt.mpr (neg_nonpos.mpr hx.le)]
    · subst x
      simp [hs 0 (by simpa)]
    · simp [slope, hx, not_lt.mpr hx.le]
      linarith
  · intro x
    rw [ht, ht]
    rcases lt_trichotomy 0 x with hx|hx|hx
    · simp [hx, not_lt.mpr (neg_nonpos.mpr hx.le)]
    · subst x
      simp [hg 0 (by simpa using lt_min ha hd)]
    · simp [gap, hu, hw, hx, not_lt.mpr hx.le]

end PC285.Squeeze

-- Squeeze

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Real Topology FourierTransform

namespace PC285
namespace Squeeze

def mirror (f : Cut) : Cut :=
  ⟨fun x => f (-x), f.sm.comp contDiff_id.neg, by
    simpa using f.cp.comp_smul (c := (-1:ℝ)) (by norm_num)⟩

theorem ft_mirror (f : Cut) (p : ℝ) : (mirror f).ft p = f.ft (-p) := by
  change _ = 𝓕 (cfun f) (-p)
  rw [← Real.fourierInv_eq_fourier_neg (cfun f) p, Real.fourierInv_eq_fourier_comp_neg]
  rfl

theorem ft_sub (f g h : Cut) (he : ∀ x, f x - g x = h x) (p : ℝ) :
    f.ft p - g.ft p = h.ft p := by
  simp only [Cut.ft, Real.fourier_real_eq]
  rw [← integral_sub (ft_integrable f p) (ft_integrable g p)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [← he, smul_sub]

theorem ft_add (f g h : Cut) (he : ∀ x, f x + g x = h x) (p : ℝ) :
    f.ft p + g.ft p = h.ft p := by
  simp only [Cut.ft, Real.fourier_real_eq]
  rw [← integral_add (ft_integrable f p) (ft_integrable g p)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [← he, smul_add]

theorem ft_slope (v : Cut) (p : ℝ) :
    ‖(slope v).ft p‖ = 2*π * |p| * ‖v.ft p‖ := by
  have h (x : ℝ) : HasDerivAt (cfun v) ((deriv v.val x : ℝ) : ℂ) x :=
    ((contDiff_infty_iff_deriv.mp v.sm).1 x).hasDerivAt.ofReal_comp
  have hd : deriv (cfun v) = -cfun (slope v) := by
    ext x : 1
    rw [(h x).deriv]
    simp [cfun, slope]
  have hi : Integrable (deriv (cfun v)) := hd.symm ▸ (cint (slope v)).neg
  have he := congrFun (Real.fourier_deriv (cint v) (fun x => (h x).differentiableAt) hi) p
  rw [hd] at he
  have hn := congrArg norm he
  simp only [Real.fourier_real_eq, Pi.neg_apply, smul_neg, integral_neg, norm_neg,
    norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat, Complex.norm_I, mul_one] at hn
  simpa only [Cut.ft, Real.fourier_real_eq, cfun] using! hn

theorem omega_bounds (m : ℝ) (hm : 0 < m) (p : ℝ) :
    0 < omega m p ∧ |p| ≤ omega m p ∧ omega m p ≤ m + |p| := by
  unfold omega
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs p, mul_nonneg hm.le (abs_nonneg p)]⟩

theorem slope_est (m : ℝ) (hm : 0 < m) (v : Cut) :
    planeCost m (slope v).ft ≤ (2*π)^2 * energy m v := by
  unfold planeCost energy
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p =>
    div_nonneg (sq_nonneg _) (omega_bounds m hm p).1.le)
    ((energy_int m v).const_mul _) (ae_of_all _ fun p => ?_)
  dsimp
  rw [ft_slope, div_le_iff₀ (omega_bounds m hm p).1]
  have h : |p|^2 ≤ (m+|p|)*omega m p := by
    rw [sq]
    exact mul_le_mul (by linarith) (omega_bounds m hm p).2.1 (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*π)^2 * ‖v.ft p‖^2)]

theorem gap_est (m : ℝ) (hm : 0 < m) (u w : Cut) :
    (∫ p : ℝ, omega m p * ‖(gap u w).ft p‖^2) ≤
    2 * energy m u + 2 * energy m w := by
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((energy_int m u).const_mul _) ((energy_int m w).const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun p =>
    mul_nonneg (omega_bounds m hm p).1.le (sq_nonneg _))
    (((energy_int m u).const_mul 2).add ((energy_int m w).const_mul 2))
    (ae_of_all _ fun p => ?_)
  dsimp
  rw [← ft_sub u w (gap u w) (fun _ => rfl)]
  have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_sub_le (u.ft p) (w.ft p))
  have h1 : ‖u.ft p - w.ft p‖^2 ≤ 2*‖u.ft p‖^2 + 2*‖w.ft p‖^2 := by
    nlinarith only [h, sq_nonneg (‖u.ft p‖ - ‖w.ft p‖)]
  have h2 := mul_le_mul (omega_bounds m hm p).2.2 h1 (sq_nonneg _) (by positivity)
  linarith only [h2]

end Squeeze

open Squeeze

theorem squeezed_cuts (m ε : ℝ) (hm : 0 < m) (he : 0 < ε) :
    ∃ (f g : Cut) (b : ℝ), 0 < b ∧ (∀ x : ℝ, f x ≠ 0 → b ≤ x) ∧
      (∀ x : ℝ, g x ≠ 0 → b ≤ x) ∧ (∫ x : ℝ, f x * g x) = 1 ∧
      planeCost m (fun p => f.ft p - f.ft (-p)) < ε ∧
      (∫ p : ℝ, omega m p * ‖g.ft p + g.ft (-p)‖^2) < ε := by
  let δ := min (ε / (2*π)^2) (ε/4)
  obtain ⟨f,g,u,v,w,b,hb,hf,hg,hi,hs,ht,eu,ev,ew⟩ :=
    paired m δ hm (by unfold δ; positivity)
  refine ⟨f,g,b,hb,hf,hg,hi,?_,?_⟩
  · have h : (fun p => f.ft p - f.ft (-p)) = (Squeeze.slope v).ft := by
      funext p
      rw [← ft_mirror, ft_sub f (mirror f) _ hs]
    rw [h]
    exact (slope_est m hm v).trans_lt ((lt_div_iff₀' (by positivity : 0 < (2*π)^2)).mp
      (ev.trans_le (min_le_left _ _)))
  · have h (p : ℝ) : g.ft p + g.ft (-p) = (gap u w).ft p := by
      rw [← ft_mirror, ft_add g (mirror g) _ ht]
    simp_rw [h]
    exact (gap_est m hm u w).trans_lt (by linarith [show δ ≤ ε/4 from min_le_right _ _])

end PC285

-- Pulses

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology FourierTransform InnerProductSpace ComplexConjugate SchwartzMap
namespace PC285.Pulse

def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n:ℝ)+1)) / 2
  rOut := 1 / ((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def time (n : ℕ) : Cut :=
  ⟨(bump n).normed volume, (bump n).contDiff_normed, (bump n).hasCompactSupport_normed⟩

def diff (h : Cut) : Cut :=
  ⟨deriv h, (contDiff_infty_iff_deriv.mp h.sm).2, h.cp.deriv⟩

def left (n : ℕ) (f : Cut) := Planar.atom (time n) f
def right (n : ℕ) (g : Cut) :=
  Planar.mul (-(2 * π)⁻¹) (.atom (diff (time n)) g)

theorem time_radius : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem time_bound (n : ℕ) (p : ℝ) : ‖(time n).ft p‖ ≤ 1 := by
  apply (Real.norm_fourier_le_integral_norm (fun x : ℝ => ((time n) x : ℂ)) p).trans
  have h (x : ℝ) : ‖((time n) x : ℂ)‖ = (bump n).normed volume x := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg ((bump n).nonneg_normed _)
  simp_rw [h]
  exact le_of_eq (bump n).integral_normed

theorem time_limit (p : ℝ) : Tendsto (fun n => (time n).ft p) atTop (𝓝 1) := by
  let g : ℝ → ℂ := fun x => Complex.exp (((-2 * π * ⟪-x,p⟫_ℝ : ℝ) : ℂ) * I)
  have hg : Continuous g := by unfold g; fun_prop
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) time_radius hg 0
  have h0 : g 0 = 1 := by simp [g]
  rw [h0] at h
  apply h.congr'
  filter_upwards with n
  rw [convolution_def, Cut.ft, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  simp only [g, ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg, Complex.real_smul,
    smul_eq_mul]
  exact mul_comm _ _


theorem diff_ft (h : Cut) (p : ℝ) :
    (diff h).ft p = (2 * π * I * p) * h.ft p := by
  let F : ℝ → ℂ := fun x => (h x : ℂ)
  have hd : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp h.sm).1
  have hF : Differentiable ℝ F := fun x => (hd x).hasDerivAt.ofReal_comp.differentiableAt
  have de : deriv F = fun x => ((diff h) x : ℂ) := by
    funext x
    exact (hd x).hasDerivAt.ofReal_comp.deriv
  have integ (g : Cut) : Integrable (fun x => (g x : ℂ)) := by
    exact (Complex.ofRealCLM.continuous.comp g.sm.continuous).integrable_of_hasCompactSupport
      (g.cp.comp_left (g := Complex.ofRealCLM) (map_zero _))
  have dF : Integrable (deriv F) := by rw [de]; exact integ _
  have eq := Real.fourier_deriv (integ h) hF dF
  change 𝓕 (deriv F) = _ at eq
  rw [de] at eq
  exact congrFun eq p

theorem left_formula (n : ℕ) (f : Cut) (m p : ℝ) :
    (left n f).onShell m p = (time n).ft (-omega m p) * f.ft p := rfl

theorem right_formula (n : ℕ) (g : Cut) (m p : ℝ) :
    (right n g).onShell m p =
      I * (omega m p : ℂ) * (time n).ft (-omega m p) * g.ft p := by
  rw [right, Planar.onShell, Planar.ft, Planar.ft, diff_ft]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem fits {n : ℕ} {f g : Cut} {a b : ℝ} (ha : (bump n).rOut ≤ a)
    (hf : ∀ x : ℝ, f x ≠ 0 → b ≤ x)
    (hg : ∀ x : ℝ, g x ≠ 0 → b ≤ x) :
    (left n f).fits a b ∧ (right n g).fits a b := by
  have ht (t : ℝ) (h : t ∈ tsupport (time n)) : |t| ≤ a := by
    change t ∈ tsupport ((bump n).normed volume) at h
    rw [(bump n).tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact h.trans ha
  constructor
  · intro t x h
    rw [left, Planar.val] at h
    exact ⟨ht t (subset_tsupport _ (left_ne_zero_of_mul h)), hf x (right_ne_zero_of_mul h)⟩
  · intro t x h
    rw [right, Planar.val, Planar.val] at h
    have h' := right_ne_zero_of_mul h
    exact ⟨ht t (support_deriv_subset (left_ne_zero_of_mul h')), hg x (right_ne_zero_of_mul h')⟩


theorem pos {m : ℝ} (hm : 0 < m) (p : ℝ) : 0 < omega m p := by
  unfold omega
  positivity

theorem even (m p : ℝ) : omega m (-p) = omega m p := by simp [omega]

theorem plancherel (f g : Cut) (hfg : (∫ x : ℝ, f x * g x) = 1) :
    (∫ p, conj (f.ft p) * g.ft p) = 1 := by
  calc
    _ = ∫ p, ⟪(𝓕 f.schwartz) p, (𝓕 g.schwartz) p⟫_ℂ := by
      simp only [RCLike.inner_apply, Cut.ft_eq, mul_comm]
    _ = ∫ x, ⟪f.schwartz x, g.schwartz x⟫_ℂ :=
      SchwartzMap.integral_inner_fourier_fourier _ _
    _ = ∫ x : ℝ, ((f x * g x : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with x
      change ⟪(f x : ℂ), (g x : ℂ)⟫_ℂ = _
      rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    _ = 1 := by rw [integral_complex_ofReal, hfg, Complex.ofReal_one]

theorem pair_formula {m : ℝ} (hm : 0 < m) (n : ℕ) (f g : Cut) (p : ℝ) :
    conj ((left n f).onShell m p) * (right n g).onShell m p / (omega m p : ℂ) =
    I * conj (f.ft p) * g.ft p *
      (conj ((time n).ft (-omega m p)) * (time n).ft (-omega m p)) := by
  have hp : (omega m p : ℂ) ≠ 0 := by exact_mod_cast (pos hm p).ne'
  rw [left_formula, right_formula, map_mul]
  field_simp

theorem pair_tendsto {m : ℝ} (hm : 0 < m) (f g : Cut) (hfg : (∫ x : ℝ, f x * g x) = 1) :
    Tendsto (fun n => planePair m ((left n f).onShell m) ((right n g).onShell m))
      atTop (𝓝 I) := by
  have hi : (∫ p : ℝ, I * conj (f.ft p) * g.ft p) = I := by
    simp_rw [mul_assoc I]
    rw [integral_const_mul, plancherel f g hfg, mul_one]
  rw [← hi]
  unfold planePair
  refine tendsto_integral_of_dominated_convergence
    (fun p => ‖f.ft p‖^2 + ‖g.ft p‖^2) ?_ (f.ft_sq.add g.ft_sq) ?_ ?_
  · intro n
    have hω : Continuous (omega m) := by unfold omega; fun_prop
    exact (((((left n f).shell_continuous m).star).mul
      ((right n g).shell_continuous m)).div (Complex.continuous_ofReal.comp hω)
      (fun p => by change (omega m p : ℂ) ≠ 0; exact_mod_cast (pos hm p).ne')).aestronglyMeasurable
  · intro n
    filter_upwards with p
    rw [pair_formula hm, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, one_mul,
      norm_conj, norm_conj]
    apply (mul_le_of_le_one_right (by positivity) _).trans
    · nlinarith [sq_nonneg (‖f.ft p‖ - ‖g.ft p‖)]
    · nlinarith [time_bound n (-omega m p), norm_nonneg ((time n).ft (-omega m p))]
  · filter_upwards with p
    simp_rw [pair_formula hm]
    have ht := time_limit (-omega m p)
    simpa only [map_one, one_mul, mul_one, Function.comp_apply] using
      (tendsto_const_nhds (x := I * conj (f.ft p) * g.ft p)).mul
        ((Complex.continuous_conj.continuousAt.tendsto.comp ht).mul ht)


theorem left_mono {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Cut) :
    planeCost m (fun p => (left n f).onShell m p - (left n f).onShell m (-p)) ≤
    planeCost m (fun p => f.ft p - f.ft (-p)) := by
  have hω : Continuous (omega m) := by unfold omega; fun_prop
  unfold planeCost
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun p => div_nonneg (sq_nonneg _) (pos hm p).le
  · have hi := (f.ft_sq.add f.ft_sq.comp_neg).const_mul (2 / m)
    refine hi.mono' (((f.ft_continuous.sub (f.ft_continuous.comp continuous_neg)).norm.pow 2).div
      hω (fun p => (pos hm p).ne')).aestronglyMeasurable ?_
    filter_upwards with p
    have hp := pos hm p
    have hl : m ≤ omega m p := by
      apply le_of_sq_le_sq _ hp.le
      rw [omega, Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    apply (div_le_div_of_nonneg_left (sq_nonneg _) hm hl).trans
    rw [div_mul_eq_mul_div, Pi.add_apply]
    apply div_le_div_of_nonneg_right _ hm.le
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f.ft p) (f.ft (-p))) 2,
      sq_nonneg (‖f.ft p‖-‖f.ft (-p)‖)]
  · filter_upwards with p
    rw [left_formula, left_formula, even, ← mul_sub, norm_mul]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (time_bound n _)) 2)
      (pos hm p).le


theorem right_mono {m : ℝ} (hm : 0 < m) (n : ℕ) (g : Cut) :
    planeCost m (fun p => (right n g).onShell m p + (right n g).onShell m (-p)) ≤
    ∫ p, omega m p * ‖g.ft p + g.ft (-p)‖^2 := by
  have hω : Continuous (omega m) := by unfold omega; fun_prop
  unfold planeCost
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun p => div_nonneg (sq_nonneg _) (pos hm p).le
  · have hi := ((g.omega_ft_sq m).add (g.omega_ft_sq m).comp_neg).const_mul 2
    refine hi.mono' (hω.mul ((g.ft_continuous.add
      (g.ft_continuous.comp continuous_neg)).norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards with p
    have hp := pos hm p
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, even, ← mul_add, mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g.ft p) (g.ft (-p))) 2,
      sq_nonneg (‖g.ft p‖-‖g.ft (-p)‖)]
  · filter_upwards with p
    have hp := pos hm p
    rw [right_formula, right_formula, even, ← mul_add, norm_mul, norm_mul, norm_mul,
      norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    calc
      _ ≤ (omega m p * 1 * ‖g.ft p + g.ft (-p)‖)^2 := by
        gcongr
        exact time_bound _ _
      _ = _ := by ring

end PC285.Pulse

namespace PC285

theorem make_pulses (m ε : ℝ) (hm : 0 < m) (_he : 0 < ε)
    (f g : Cut) (b : ℝ) (hb : 0 < b)
    (hf : ∀ x : ℝ, f x ≠ 0 → b ≤ x) (hg : ∀ x : ℝ, g x ≠ 0 → b ≤ x)
    (hfg : (∫ x : ℝ, f x * g x) = 1)
    (h1 : planeCost m (fun p => f.ft p - f.ft (-p)) < ε)
    (h2 : (∫ p : ℝ, omega m p * ‖g.ft p + g.ft (-p)‖^2) < ε) :
    ∃ A B : Planar, A.fits (b/4) b ∧ B.fits (b/4) b ∧
      1/2 < (planePair m (A.onShell m) (B.onShell m)).im ∧
      planeCost m (fun p => A.onShell m p - A.onShell m (-p)) < ε ∧
      planeCost m (fun p => B.onShell m p + B.onShell m (-p)) < ε := by
  have ha := Pulse.time_radius.eventually (gt_mem_nhds (by positivity : 0 < b/4))
  have h := Complex.continuous_im.continuousAt.tendsto.comp (Pulse.pair_tendsto hm f g hfg)
  have he := h.eventually (lt_mem_nhds (show (1:ℝ)/2 < I.im by norm_num))
  obtain ⟨n, hn, hi⟩ := (ha.and he).exists
  have hs := Pulse.fits hn.le hf hg
  exact ⟨Pulse.left n f, Pulse.right n g, hs.1, hs.2, hi,
    (Pulse.left_mono hm n f).trans_lt h1, (Pulse.right_mono hm n g).trans_lt h2⟩

end PC285
end

-- Propagate

/-!
Uniformly bounded translation approximants for the one-dimensional mass
shell. The two-step recurrence factors into a unitary first difference
and a mass correction. This yields a pointwise bound uniform in momentum.
-/

noncomputable section
open Filter
open scoped Topology

namespace PC285.Propagation

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_inv (x : ℝ) : phase (-x) * phase x = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

theorem phase_pair (x : ℝ) : phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  simp only [phase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem phase_cancel (x : ℝ) :
    (2 * (Real.cos x : ℂ) - phase x) = phase (-x) := by
  rw [← phase_pair]; ring

def energy (a : ℝ) (u : ℝ) (y : ℕ → ℂ) (j : ℕ) : ℝ :=
  ‖y (j+1) - phase u * y j‖ + a * ‖y j‖

theorem step {a u D : ℝ} (ha : 0 ≤ a) (y : ℕ → ℂ) (j : ℕ)
    (hh : ‖y (j+2) - (2 * (Real.cos u : ℂ) + (a : ℂ)^2) * y (j+1) + y j‖ ≤ D) :
    energy a u y (j+1) ≤ Real.exp (2*a) * energy a u y j + D := by
  let g := y (j+1) - phase u * y j
  have hb : ‖y (j+1)‖ ≤ ‖g‖ + ‖y j‖ := by
    calc
      _ = ‖g + phase u * y j‖ := by dsimp [g]; rw [sub_add_cancel]
      _ ≤ ‖g‖ + ‖phase u * y j‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, phase_norm, one_mul]
  let e := y (j+2) - (2 * (Real.cos u : ℂ) + (a : ℂ)^2) * y (j+1) + y j
  have he : y (j+2) - phase u * y (j+1) =
      phase (-u) * g + (a : ℂ)^2 * y (j+1) + e := by
    have h0 := congrArg (fun z => z * y j) (phase_inv u)
    have h1 := congrArg (fun z => z * y (j+1)) (phase_pair u)
    unfold g e
    linear_combination h0 - h1
  have hc : ‖y (j+2) - phase u * y (j+1)‖ ≤ ‖g‖ + a^2 * ‖y (j+1)‖ + D := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hh)
    rw [norm_mul, phase_norm, one_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha]
  have hplus := mul_le_mul_of_nonneg_left hb (show 0 ≤ a^2 + a by positivity)
  have hbnd : (1+a)^2 ≤ Real.exp (2*a) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp a) _
  unfold energy
  change _ + a * ‖y (j+1)‖ ≤ _ * (‖g‖ + a * ‖y j‖) + _
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right hbnd (by positivity)) D)
  linarith [show 0 ≤ a * ‖g‖ by positivity, show 0 ≤ a^2 * ‖y j‖ by positivity,
    show 0 ≤ a^3 * ‖y j‖ by positivity]

theorem stable {a u D : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ D) (y : ℕ → ℂ)
    (h0 : y 0 = 0) (h1 : y 1 = 0)
    (hh : ∀ j : ℕ, ‖y (j+2) - (2 * (Real.cos u : ℂ) + (a : ℂ)^2) *
        y (j+1) + y j‖ ≤ D) (n : ℕ) :
    a * ‖y n‖ ≤ n * Real.exp (n * (2*a)) * D := by
  suffices he : energy a u y n ≤ n * Real.exp (n * (2*a)) * D by
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans he
  induction n with
  | zero => simp [energy, h0, h1]
  | succ n ih =>
    have hη : 1 ≤ Real.exp ((n:ℝ) * (2*a) + 2*a) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hη' := mul_le_mul_of_nonneg_right hη hd
    rw [Nat.cast_succ, add_mul _ 1 (2*a), one_mul, Real.exp_add]
    rw [Real.exp_add] at hη'
    exact (step ha y n (hh n)).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) D).trans
        (by linarith))

theorem cosine_est {u v a : ℝ} (h : u ^ 2 = v ^ 2 + a ^ 2) :
    |2 * Real.cos u + a^2 - 2 * Real.cos v| ≤ 2 * a^2 := by
  have h₁ : |2*(Real.cos u - Real.cos v)| ≤ a^2 := by
    rw [Real.cos_sub_cos]
    calc
      _ = |2*(-2:ℝ)| * (|Real.sin ((u+v)/2)| * |Real.sin ((u-v)/2)|) := by
        rw [← abs_mul, ← abs_mul]; congr 1; ring
      _ ≤ |2*(-2:ℝ)| * (|(u+v)/2| * |(u-v)/2|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs
          (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      _ = a^2 := by
        rw [← abs_mul, ← abs_mul, show 2*(-2:ℝ)*((u+v)/2*((u-v)/2)) = -(a^2) by nlinarith,
          abs_neg, abs_of_nonneg (sq_nonneg a)]
  rw [show 2*Real.cos u + a^2 - 2*Real.cos v = 2*(Real.cos u - Real.cos v) + a^2 by ring]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg a)]; linarith)

theorem cosine_fine {u v a : ℝ} (h : u ^ 2 = v ^ 2 + a ^ 2)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |2 * Real.cos u + a^2 - 2 * Real.cos v| ≤ u^4 + v^4 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (Real.cos_bound hu)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (Real.cos_bound hv)
  rw [Even.pow_abs (by decide : Even 4)] at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ u^4 by positivity, show 0 ≤ v^4 by positivity]


def travel (u v a : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => phase v
  | j+2 => (2 * (Real.cos u : ℂ) + (a : ℂ)^2) * travel u v a (j+1) - travel u v a j

theorem travel_bound {u v a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hd : |2 * Real.cos u + a^2 - 2 * Real.cos v| ≤ a^2*c) (n : ℕ) :
    ‖travel u v a n - phase (n*v)‖ ≤ n*a*Real.exp (2*(n*a))*c := by
  let y := fun j : ℕ => travel u v a j - phase (j*v)
  have h0 : y 0 = 0 := by simp [y, travel]
  have h1 : y 1 = 0 := by simp [y, travel]
  have hh (j : ℕ) : ‖y (j+2) - (2 * (Real.cos u : ℂ) + (a : ℂ)^2) *
      y (j+1) + y j‖ ≤ a^2 * c := by
    have he : y (j+2) - (2 * (Real.cos u : ℂ) + (a : ℂ)^2) * y (j+1) + y j =
        ((2*Real.cos u + a^2 - 2*Real.cos v : ℝ) : ℂ) * phase (((j:ℝ)+1)*v) := by
      have hi : phase ((j:ℝ)*v) = phase (((j:ℝ)+1)*v) * phase (-v) := by
        rw [← phase_add]; congr 1; ring
      have hj : phase (((j:ℝ)+2)*v) = phase (((j:ℝ)+1)*v) * phase v := by
        rw [← phase_add]; congr 1; ring
      dsimp only [y]
      rw [travel]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [hi, hj, ← phase_pair v]
      ring
    rw [he, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hd
  have hs := stable ha.le (mul_nonneg (sq_nonneg a) hc) y h0 h1 hh n
  apply le_of_mul_le_mul_left _ ha
  refine hs.trans_eq ?_
  rw [show (n:ℝ) * (2*a) = 2*(n*a) by ring]
  ring


def approx (m k p : ℝ) (n : ℕ) : ℂ :=
  travel (k/n * omega m p) (k/n * p) (k/n * m) n

theorem approx_generic {m k p c : ℝ} {n : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hn : 0 < n) (hc : 0 ≤ c)
    (hd : |2 * Real.cos (k/n*omega m p) + (k/n*m)^2 - 2 * Real.cos (k/n*p)| ≤
      (k/n*m)^2 * c) :
    ‖approx m k p n - phase (k*p)‖ ≤ k*m*Real.exp (2*(k*m))*c := by
  have h : (n:ℝ) * (k / n) = k := mul_div_cancel₀ _ (by positivity)
  have hs := travel_bound (show 0 < k/(n:ℝ)*m by positivity) hc hd n
  rw [← mul_assoc (n:ℝ) _ p, ← mul_assoc (n:ℝ) _ m, h] at hs
  exact hs

theorem dispersion_sq (m p h : ℝ) :
    (h * omega m p)^2 = (h*p)^2 + (h*m)^2 := by
  rw [mul_pow, omega, Real.sq_sqrt (by positivity)]
  ring

theorem approx_bound {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (p : ℝ)
    (n : ℕ) (hn : 0 < n) :
    ‖approx m k p n - phase (k*p)‖ ≤ k*m*Real.exp (2*(k*m))*2 := by
  apply approx_generic hm hk hn (by norm_num)
  rw [mul_comm _ (2:ℝ)]
  exact cosine_est (dispersion_sq _ _ _)

theorem approx_tendsto {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (p : ℝ) :
    Tendsto (approx m k p) atTop (𝓝 (phase (k*p))) := by
  let R := k*m*Real.exp (2*(k*m))
  have hz : Tendsto (fun n : ℕ => k/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz' : Tendsto (fun n : ℕ => R * ((k/(n:ℝ))^2 *
      ((omega m p)^4 + p^4) / m^2)) atTop (𝓝 0) := by
    simpa using ((((hz.pow 2).mul_const ((omega m p)^4+p^4)).div_const (m^2)).const_mul R)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz'
    (Eventually.of_forall fun n => norm_nonneg _) ?_
  have hs (w : ℝ) : ∀ᶠ n : ℕ in atTop, |k/n*w| ≤ 1 := by
    have ht := (hz.mul_const w).abs
    exact ht.eventually (ge_mem_nhds (by simp))
  filter_upwards [eventually_gt_atTop 0, hs (omega m p), hs p] with n hn hω hp
  apply approx_generic hm hk hn (by positivity)
  refine (cosine_fine (dispersion_sq _ _ _) hω hp).trans_eq ?_
  field_simp

open MeasureTheory
open scoped Real

def walk (m L h : ℝ) (A : Planar) : ℕ → Planar
  | 0 => A.move 0 L
  | 1 => A.move 0 (L-h)
  | j+2 =>
    let B := walk m L h A (j+1)
    ((B.move h 0).sum (B.move (-h) 0)).sum
      ((B.mul ((2*π*h*m)^2)).sum ((walk m L h A j).mul (-1)))

theorem fits_move {A : Planar} {a b c d s y : ℝ} (ha : A.fits a b)
    (ht : a + |s| ≤ c) (hx : d ≤ b+y) : (A.move s y).fits c d := by
  intro t x h
  obtain ⟨hu,hv⟩ := ha (t-s) (x-y) h
  exact ⟨by linarith [abs_sub_abs_le_abs_sub t s],by linarith⟩

theorem fits_mono {A : Planar} {a b c : ℝ} (ha : A.fits a b) (hc : a ≤ c) :
    A.fits c b := by
  intro t x h
  exact ⟨(ha t x h).1.trans hc,(ha t x h).2⟩

theorem fits_add {A B : Planar} {a b : ℝ} (hA : A.fits a b) (hB : B.fits a b) :
    (A.sum B).fits a b := by
  intro t x h
  by_cases e : A.val t x = 0
  · exact hB _ _ (by simpa [Planar.val, e] using h)
  exact hA _ _ e

theorem fits_mul {A : Planar} {a b : ℝ} (c : ℝ) (hA : A.fits a b) :
    (A.mul c).fits a b := by
  intro t x h
  exact hA t x (fun hx => h (by simp [Planar.val, hx]))

theorem walk_fits {m L h a b : ℝ} (hh : 0 ≤ h) {A : Planar} (ha : A.fits a b)
    (n : ℕ) : (walk m L h A n).fits (a+n*h) (b+L-h) := by
  induction n using Nat.twoStepInduction with
  | zero => exact fits_move ha (by simp) (by linarith)
  | one => exact fits_move ha (by simp [hh]) (by linarith)
  | more j ih jh =>
    rw [walk]
    apply fits_add
    · exact fits_add (fits_move jh (by rw [abs_of_nonneg hh]; push_cast; linarith)
        (by linarith)) (fits_move jh (by rw [abs_neg,abs_of_nonneg hh]; push_cast; linarith)
          (by linarith))
    · exact fits_add (fits_mul _ (fits_mono jh (by push_cast; linarith)))
        (fits_mul _ (fits_mono ih (by push_cast; linarith)))

theorem move_shell (A : Planar) (m p t x : ℝ) :
    (A.move t x).onShell m p =
      phase (2*π*(t*omega m p-x*p)) * A.onShell m p := by
  simp only [Planar.onShell, Planar.ft, phase]
  rw [mul_comm Complex.I]

theorem walk_shell (m L h : ℝ) (A : Planar) (p : ℝ) (n : ℕ) :
    (walk m L h A n).onShell m p =
      travel (2*π*h*omega m p) (2*π*h*p) (2*π*h*m) n *
        (phase (-(2*π*L*p)) * A.onShell m p) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [walk, move_shell, travel, one_mul]
    rw [show 2*π*(0*omega m p-L*p) = -(2*π*L*p) by ring]
  | one =>
    rw [walk, move_shell, travel, ← mul_assoc, ← phase_add]
    rw [show 2*π*(0*omega m p-(L-h)*p) = 2*π*h*p + -(2*π*L*p) by ring]
  | more j ih jh =>
    have hsum (B C : Planar) : (B.sum C).onShell m p = B.onShell m p + C.onShell m p := rfl
    have hmul (c : ℝ) (B : Planar) : (B.mul c).onShell m p = (c:ℂ) * B.onShell m p := rfl
    rw [walk, travel]
    simp only [hsum, hmul, move_shell, ih, jh, zero_mul, sub_zero, ← mul_assoc,
      mul_neg, neg_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
    rw [← phase_pair]
    ring


def push (m L : ℝ) (A : Planar) (n : ℕ) : Planar := walk m L (L/n) A n

theorem push_error (m L : ℝ) (A : Planar) (n : ℕ) (p : ℝ) :
    (push m L A n).onShell m p - A.onShell m p =
      (approx m (2*π*L) p n - phase (2*π*L*p)) *
        (phase (-(2*π*L*p)) * A.onShell m p) := by
  rw [push, walk_shell, ← mul_div_assoc, approx, sub_mul]
  congr 1
  rw [← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]

theorem omega_pos {m : ℝ} (hm : 0 < m) (p : ℝ) : m ≤ omega m p :=
  (Real.sqrt_sq hm.le).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem push_cost {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (A : Planar) :
    Tendsto (fun n => planeCost m (fun p =>
      (push m L A n).onShell m p - A.onShell m p)) atTop (𝓝 0) := by
  let k := 2*π*L
  have hk : 0 < k := by unfold k; positivity
  let C := k*m*Real.exp (2*(k*m))*2
  let f (n : ℕ) (p : ℝ) := ‖(push m L A n).onShell m p - A.onShell m p‖^2 / omega m p
  have hcont (n : ℕ) : Continuous (f n) :=
    ((((push m L A n).shell_continuous m).sub (A.shell_continuous m)).norm.pow 2).div
      (show Continuous (omega m) by unfold omega; fun_prop)
      (fun p => (hm.trans_le (omega_pos hm p)).ne')
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ p : ℝ ∂volume,
      ‖f n p‖ ≤ (C^2/m)*‖A.onShell m p‖^2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun p => ?_
    have hω := omega_pos hm p
    have hω' := hm.trans_le hω
    unfold f
    rw [Real.norm_of_nonneg (by positivity), push_error, norm_mul, norm_mul, phase_norm, one_mul]
    have hmp := mul_le_mul_of_nonneg_right (approx_bound hm hk p n hn) (norm_nonneg (A.onShell m p))
    have hpow := pow_le_pow_left₀ (by positivity) hmp 2
    refine le_trans (div_le_div₀ (sq_nonneg _) hpow hm hω) ?_
    change (C * ‖A.onShell m p‖)^2 / m ≤ _
    rw [mul_pow, div_mul_eq_mul_div]
  have hlim : ∀ᵐ p : ℝ ∂volume, Tendsto (fun n => f n p) atTop (𝓝 0) := by
    refine ae_of_all _ fun p => ?_
    have hz := (((((approx_tendsto hm hk p).sub_const (phase (k*p))).mul_const
      (phase (-(k*p)) * A.onShell m p)).norm.pow 2).div_const (omega m p))
    norm_num at hz
    simpa only [f, push_error, k, norm_mul, phase_norm, one_mul] using hz
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := f)
    (l := atTop) (f := fun _ => (0:ℝ)) _
    (Eventually.of_forall (fun n => (hcont n).aestronglyMeasurable)) hbound
    ((A.shell_sq m).const_mul (C^2/m)) hlim
  rw [integral_zero] at hi
  exact hi

end PC285.Propagation


namespace PC285
open Propagation

/-- Move the right-hand planar test into a half-slab at arbitrary
displacement, paying the same amount in the available time interval. -/
theorem push_plane (m a b L ε : ℝ) (hm : 0 < m) (hb : 0 < b) (hL : 0 < L)
    (he : 0 < ε) (A : Planar) (ha : A.fits a b) :
    ∃ B : Planar, B.fits (a+L) (b/2+L) ∧
      planeCost m (fun p => B.onShell m p - A.onShell m p) < ε := by
  have hz : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hs,hε⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hz.eventually (gt_mem_nhds (half_pos hb))).and
      ((push_cost hm hL A).eventually (gt_mem_nhds he)))).exists
  refine ⟨push m L A n, ?_, hε⟩
  have hh := walk_fits (m := m) (L := L) (h := L/n) (by positivity) ha n
  rw [mul_div_cancel₀ L (by positivity : (n:ℝ) ≠ 0)] at hh
  intro t x hx
  have hxx := hh t x hx
  exact ⟨hxx.1, by linarith [hxx.2]⟩

end PC285
end

-- Stability

/-!
Pointwise convergence of the shifted tests with global bounds independent
of momentum yields simultaneous convergence of the pairing and both costs.
-/
noncomputable section
open MeasureTheory Filter
open scoped Real Topology ComplexConjugate

namespace PC285
namespace Propagation

def cap (m L : ℝ) := 2*π*L*m*Real.exp (2*(2*π*L*m))*2 + 1

theorem push_bound {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (A : Planar)
    (p : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(push m L A n).onShell m p‖ ≤ cap m L * ‖A.onShell m p‖ := by
  have he := norm_sub_norm_le (push m L A n |>.onShell m p) (A.onShell m p)
  rw [push_error, norm_mul, norm_mul, phase_norm, one_mul] at he
  have hb := mul_le_mul_of_nonneg_right (approx_bound hm
    (show 0 < 2*π*L by positivity) p n hn) (norm_nonneg (A.onShell m p))
  unfold cap
  linarith

theorem push_lim {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (A : Planar) (p : ℝ) :
    Tendsto (fun n => (push m L A n).onShell m p) atTop (𝓝 (A.onShell m p)) := by
  have h := (((approx_tendsto hm (show 0 < 2*π*L by positivity) p).sub_const
      (phase (2*π*L*p))).mul_const (phase (-(2*π*L*p)) * A.onShell m p)).add_const (A.onShell m p)
  simpa only [sub_self, zero_mul, zero_add, ← push_error, sub_add_cancel] using h

theorem pair_lim {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (A B : Planar) :
    Tendsto (fun n => planePair m ((push m L A n).onShell m)
      ((push m L B n).onShell m)) atTop (𝓝 (planePair m (A.onShell m) (B.onShell m))) := by
  unfold planePair
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => (‖A.onShell m p‖^2 + ‖B.onShell m p‖^2) * (cap m L)^2 / m)
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    have hω : Continuous (omega m) := by unfold omega; fun_prop
    apply Continuous.div
    · exact ((push m L A n).shell_continuous m).star.mul ((push m L B n).shell_continuous m)
    · exact Complex.continuous_ofReal.comp hω
    · exact fun p => Complex.ofReal_ne_zero.mpr (hm.trans_le (omega_pos hm p)).ne'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun p => ?_
    have hw := omega_pos hm p
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (hm.le.trans hw)]
    refine div_le_div₀ (by positivity) ?_ hm hw
    have hA := push_bound hm hL A p hn
    have hB := push_bound hm hL B p hn
    refine (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)).trans ?_
    rw [mul_mul_mul_comm, ← sq, mul_comm ((cap m L)^2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖A.onShell m p‖ - ‖B.onShell m p‖),
        sq_nonneg ‖A.onShell m p‖, sq_nonneg ‖B.onShell m p‖]) (sq_nonneg _)
  · exact (((A.shell_sq m).add (B.shell_sq m)).mul_const _).div_const _
  · refine ae_of_all _ fun p => ?_
    exact (((push_lim hm hL A p).star).mul (push_lim hm hL B p)).div_const _


theorem reflect_lim {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (A : Planar)
    {s : ℂ} (hs : ‖s‖ = 1) :
    Tendsto (fun n => planeCost m (fun p =>
      (push m L A n).onShell m p + s * (push m L A n).onShell m (-p))) atTop
      (𝓝 (planeCost m (fun p => A.onShell m p + s * A.onShell m (-p)))) := by
  unfold planeCost
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => (‖A.onShell m p‖^2 + ‖A.onShell m (-p)‖^2) * (2*(cap m L)^2) / m)
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    have hω : Continuous (omega m) := by unfold omega; fun_prop
    have ha := (push m L A n).shell_continuous m
    exact ((ha.add (continuous_const.mul (ha.comp continuous_id.neg))).norm.pow 2).div
      hω (fun p => (hm.trans_le (omega_pos hm p)).ne')
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun p => ?_
    have hw := omega_pos hm p
    have hw' := hm.trans_le hw
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_div₀ (by positivity) ?_ hm hw
    have hi : ‖(push m L A n).onShell m p + s * (push m L A n).onShell m (-p)‖ ≤
        cap m L * (‖A.onShell m p‖+‖A.onShell m (-p)‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hs, one_mul, mul_add]
      exact add_le_add (push_bound hm hL A p hn) (push_bound hm hL A (-p) hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm ((cap m L)^2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖A.onShell m p‖ - ‖A.onShell m (-p)‖)]) (sq_nonneg _)
  · exact (((A.shell_sq m).add (A.shell_sq m).comp_neg).mul_const _).div_const _
  · refine ae_of_all _ fun p => ?_
    exact (((push_lim hm hL A p).add ((push_lim hm hL A (-p)).const_mul s)).norm.pow 2).div_const _

theorem support_eventually {m b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {A : Planar} (ha : A.fits (b/4) b) :
    ∀ᶠ n : ℕ in atTop, (push m L A n).fits (b/4+L) (b/2+L) := by
  have hz : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds (half_pos hb))]
    with n hn hs
  have hh := walk_fits (m := m) (L := L) (h := L/n) (by positivity) ha n
  rw [mul_div_cancel₀ L (by positivity : (n:ℝ) ≠ 0)] at hh
  intro t x hx
  have hxx := hh t x hx
  exact ⟨hxx.1, by linarith [hxx.2]⟩

end Propagation
open Propagation

theorem stable_push (m b L ε : ℝ) (hm : 0 < m) (hb : 0 < b) (hL : 0 < L)
    (_he : 0 < ε) (A B : Planar) (ha : A.fits (b/4) b) (hb' : B.fits (b/4) b)
    (hp : 1/2 < (planePair m (A.onShell m) (B.onShell m)).im)
    (hf : planeCost m (fun p => A.onShell m p - A.onShell m (-p)) < ε)
    (hg : planeCost m (fun p => B.onShell m p + B.onShell m (-p)) < ε) :
    ∃ R S : Planar, R.fits (b/4+L) (b/2+L) ∧ S.fits (b/4+L) (b/2+L) ∧
      1/4 < (planePair m (R.onShell m) (S.onShell m)).im ∧
      planeCost m (fun p => R.onShell m p - R.onShell m (-p)) < ε ∧
      planeCost m (fun p => S.onShell m p + S.onShell m (-p)) < ε := by
  have hpair := Complex.continuous_im.continuousAt.tendsto.comp (pair_lim hm hL A B)
  have he₁ := reflect_lim hm hL A (s := -1) (by simp)
  have he₂ := reflect_lim hm hL B (s := 1) (by simp)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at he₁
  simp only [one_mul] at he₂
  have hpair' := hpair.eventually (lt_mem_nhds
    (show 1/4 < (planePair m (A.onShell m) (B.onShell m)).im by linarith))
  obtain ⟨n,hR,hS,hp',hf',hg'⟩ := ((support_eventually (m := m) hb hL ha).and
    ((support_eventually (m := m) hb hL hb').and (hpair'.and
      ((he₁.eventually (gt_mem_nhds hf)).and (he₂.eventually (gt_mem_nhds hg)))))).exists
  exact ⟨push m L A n,push m L B n,hR,hS,hp',hf',hg'⟩

end PC285
end

-- PlanarPair

namespace PC285

/-- A pair of real planar wave packets with small reflected mismatches
and strictly positive symplectic pairing. The margin precedes the choice
of translation distance. -/
theorem matched_pair (m ε : ℝ) (hm : 0 < m) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ L : ℝ, 0 < L → ∃ A B : Planar,
      A.fits (b/4+L) (b/2+L) ∧ B.fits (b/4+L) (b/2+L) ∧
      1/4 < (planePair m (A.onShell m) (B.onShell m)).im ∧
      planeCost m (fun p => A.onShell m p - A.onShell m (-p)) < ε ∧
      planeCost m (fun p => B.onShell m p + B.onShell m (-p)) < ε := by
  obtain ⟨f,g,b,hb,hf,hg,hi,hs,ht⟩ := squeezed_cuts m ε hm he
  obtain ⟨A,B,hA,hB,hp,h1,h2⟩ := make_pulses m ε hm he f g b hb hf hg hi hs ht
  exact ⟨b, hb, fun L hL => stable_push m b L ε hm hb hL he A B hA hB hp h1 h2⟩

end PC285

-- Resolution

noncomputable section
open MeasureTheory Filter Complex
open scoped ContDiff Real Topology InnerProductSpace ComplexConjugate
namespace PC285

open Slices

theorem matched_tests (m : ℝ) (hm : 0 < m) (d : ℝ) (hd : 0 < d) : Bridge m d hm := by
  obtain ⟨g,hg⟩ := exists_area
  have hg' : 0 < gain g := mul_pos shellFactor_pos hg
  refine ⟨gain g / 4,by positivity,?_⟩
  intro δ hδ
  obtain ⟨b,hb,hpair⟩ := matched_pair m (δ / gain g) hm (by positivity)
  obtain ⟨T,L,R,hT,hlo,hln,hro,hrn,hsp,hsub⟩ := choose_slabs d b hd hb
  obtain ⟨A,B,hA,hB,hp,hr,hs⟩ := hpair T hT
  obtain ⟨l,hl,hi,hn,hj⟩ := obtain_scale m δ hm A B g hg' hp hr hs
  refine ⟨L,R,minus A g l hl,minus B g l hl,plus A g l hl,plus B g l hl,
    hlo,hln,hro,hrn,hsp,(hsub A g l hl hA).1,(hsub B g l hl hB).1,
    (hsub A g l hl hA).2,(hsub B g l hl hB).2,?_,lift_real m l hl A g,
    lift_real m l hl B g,?_,?_⟩
  · unfold plus
    rw [(kernel_ri m l 1 1 A B g hl (by simp) (by simp) _ _).2]
    exact hi.le
  · rw [(norms_match m l hm hl A g).1]
    exact hn.le
  · rw [(norms_match m l hm hl B g).2]
    exact hj.le

end PC285
end
theorem chsh_violation_at_arbitrarily_large_separation :
    ∀ m : ℝ, 0 < m → ∀ d : ℝ, 0 < d →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (V : FreeFieldVacuum m H)
        (O₁ O₂ : Set Spacetime),
        IsOpen O₁ ∧ O₁.Nonempty ∧ IsOpen O₂ ∧ O₂.Nonempty ∧
        SpacelikeSeparatedAtLeast d O₁ O₂ ∧
        ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
          A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
          B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
          IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
          ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
          2 < |chshVacuumValue V A₀ A₁ B₀ B₁| := by
  exact PC285.bridge_implies_answer PC285.matched_tests
