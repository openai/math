module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular.Vary
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Combine
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-! # Regularity of trajectories -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Matrix Coil Plate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Family

variable {Z : Type} {r : Subring (Z → FrameC p)} (hr : UniformRing r)
  {a : S.QuakeShape} {s : Bool} {X : Z → l.Plate a s}
  (hx : Family r X) (d : S.Dial)

include hx

lemma constant_degree (z z') : (X z).degree = (X z').degree := by
  unfold degree vertexDeg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← degree_ofFr,← degree_ofFr,(hx.vertex _ _).red z z']

lemma constant_period (b j z z') :
    ((X z).path d b j).Λ = ((X z').path d b j).Λ := by
  cases b with
  | some => rfl
  | none =>
    change (X z).mainΛ d = (X z').mainΛ d
    rw [mainΛ,mainΛ,adjust,adjust,hx.const z z',hx.constant_degree z z']

include hr

lemma reg_main (c) : Regular r (fun z => (X z).mainAt c) := by
  simp only [mainAt,combine_fill]
  refine Regular.twist hr (((Regular.const hr _).mul ?_).mul (Regular.const hr _)) _
  refine Regular.fill hr _ (fun b e => ?_)
  cases b
  · exact hx.vertex ..
  · exact (hx.vertex _ _).dual

lemma reg_aux (i c) : Regular r (fun z => (X z).auxAt i c) := by
  unfold auxAt
  split
  · exact Regular.twist hr (hx.aux _).dual _
  · exact Regular.const hr _

lemma reg_coil (b u) :
    Regular r (fun z => GeneralLinearGroup.scalar (S.Idx b) (amplitude d (X z).z b u)) := by
  simp only [amplitude_eq]
  refine Regular.prod hr _ (fun i => ?_) _
  obtain ⟨_,ht,hu⟩ := hx.shallow
  simp only [map_pow]
  exact Regular.pow hr
    (Regular.single hr _ ht (fun z => hu z i.panel) (hx.tag _) _ _) _

lemma reg_base : Regular r (fun z => Fr.rat (X z).mainRat) := by
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, (X z).h = g := by
    cases isEmpty_or_nonempty Z with
    | inl => exact ⟨1,isEmptyElim⟩
    | inr h => exact ⟨_,fun z => hx.const z h.some⟩
  simp only [mainRat,hg]
  exact Regular.const hr _

lemma reg_path (b j u) : Regular r (fun z => ((X z).path d b j).M u) := by
  have h := reg_coil hr hx d b (u+j)
  cases b with
  | none => exact ((reg_base hr hx).mul h).mul (reg_main hr hx _)
  | some i => exact h.mul (reg_aux hr hx i _)

end Family

public lemma haveFamily (l : S.Scope p) : l.FamilyLaw := by
  intro Z r hr a s X hx d b j
  exact ⟨hx.constant_period d b j, (step_paths d b j).map (· ∘ X),hx.reg_path hr d b j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
