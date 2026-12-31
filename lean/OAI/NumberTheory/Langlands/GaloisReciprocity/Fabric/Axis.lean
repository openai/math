module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# One-coordinate cuts in a two-fold product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) {X : B.R.N}

def off (x : Bool) (p : (T.prod Bool).pred X) : T.unary.pred X :=
  Classical.epsilon (fun q => T.axis x q = p)

variable [T.ProductLaws] {x y : Bool}

theorem mem_const (ne : x ≠ y) {p : (T.prod Bool).pred X} :
    (T.const y).mem p ↔ ∃ q, T.axis x q = p := by
  constructor
  · let f : Unit ↪ Bool := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩
    have hf (j : Bool) : j ∈ Set.range f ↔ j ≠ y := by
      change (∃ _ : Unit, x = j) ↔ _
      simp only [exists_const]
      cases x <;> cases y <;> cases j <;> simp_all
    rw [← T.reindex_range_eq_const f y hf]
    rintro ⟨r,rfl⟩
    obtain ⟨q,rfl⟩ := T.axis_surjective () r
    exact ⟨q,(T.reindex_axis f () q).symm⟩
  · rintro ⟨q,rfl⟩
    exact T.axis_const ne.symm q

theorem axis_off (ne : x ≠ y) {p : (T.prod Bool).pred X} (hp : (T.const y).mem p) :
    T.axis x (off T x p) = p :=
  Classical.epsilon_spec ((mem_const T ne).mp hp)

theorem axis_range (ne : x ≠ y) : (T.axis x).range = T.const y := by
  ext X p
  exact (mem_const T ne).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
