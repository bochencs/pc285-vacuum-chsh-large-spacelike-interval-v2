
namespace Field285
open Cylinder285
variable {m : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (V : FreeFieldVacuum m H)

theorem generated_mono {S T : Set (H →L[ℂ] H)} (h : S ⊆ T) :
    generatedVNA S ≤ generatedVNA T := by
  have hrev : commutantOf T ≤ commutantOf S := StarSubalgebra.centralizer_le ℂ _ _ h
  intro z hz
  rw [generatedVNA, VonNeumannAlgebra.mem_commutant_iff] at hz ⊢
  exact fun g hg => hz g (hrev hg)

theorem local_mono {A B : Set M} (h : A ⊆ B) :
    localAlgebra V A ≤ localAlgebra V B := by
  apply generated_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨F,hF.trans h,rfl⟩

def Violation (A B : Set M) : Prop :=
  ∃ a b c d : H →L[ℂ] H,
    a ∈ localAlgebra V A ∧ b ∈ localAlgebra V A ∧
    c ∈ localAlgebra V B ∧ d ∈ localAlgebra V B ∧
    IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ IsSelfAdjoint c ∧ IsSelfAdjoint d ∧
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ 2 < |chshVacuumValue V a b c d|

theorem transfer {A B C D : Set M} (hAC : localAlgebra V A ≤ localAlgebra V C)
    (hBD : localAlgebra V B ≤ localAlgebra V D) : Violation V A B → Violation V C D := by
  rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
  exact ⟨a,b,c,d,hAC ha,hAC hb,hBD hc,hBD hd,h⟩

def FiniteTube : Prop :=
  ∀ c : E, ∀ T a : ℝ, 0 < T → 0 < a →
    localAlgebra V (K c (T+a)) ≤ localAlgebra V (Cyl c T a)

def SmallGap : Prop :=
  ∃ (e : E) (r g : ℝ), ‖e‖ = 1 ∧ 0 < r ∧ 0 < g ∧
    Violation V (K (center e r g) r) (K (center (-e) r g) r)

theorem conditional
    (inputs : ∀ μ : ℝ, 0 < μ →
      ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
        (_ : CompleteSpace G) (W : FreeFieldVacuum μ G), FiniteTube W ∧ SmallGap W) :
@@GOAL@@ := by
  intro mass hm d _
  obtain ⟨G,i,j,k,W,ht,hs⟩ := inputs mass hm
  refine ⟨G,i,j,k,W,?_⟩
  apply reduction (Violation W) _ _ hs (show (0:ℝ) < 1 by norm_num) d
  · intro A B C D ha hb
    exact transfer W (local_mono W ha) (local_mono W hb)
  · intro c b T a hT ha
    exact transfer W (ht c T a hT ha) (ht b T a hT ha)

#print axioms generated_mono
#print axioms local_mono
#print axioms transfer
#print axioms conditional
end Field285
