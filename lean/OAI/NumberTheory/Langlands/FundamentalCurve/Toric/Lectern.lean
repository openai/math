module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Probe
public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.OC.Admission
public import OAI.NumberTheory.Langlands.OC.Wire
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Wiring probes into §15–18

A lectern is an additive matrix action, with length. Its objects are indexed
by wires, while admissibility only depends on the underlying spaces.
We prepare the probe lab using one further (test) condition, comparing
kernel cuts for nested row modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter
open scoped Ac

structure Lectern (s : Scale) (R : Type) [CommRing R] (C : Ac.{0}) [Abel C] where
  obj : Wire s → C
  ok {X Y : Space s} : Mat X Y R → Prop
  admission : Admission ok
  mp (X Y : Wire s) : Mat X.space Y.space R → Mor (obj X) (obj Y)
  congr (X Y) {A B} :
    ok A → (∀ᶠ i in s.U, A i = B i) → mp X Y A = mp X Y B
  id (X) : mp X X (.id _) = aid _
  seq (X Y Z) {A B} :
    ok A → ok B → mp X Z (Mat.seq A B) = mp X Y A ≫ₐ mp Y Z B
  add (X Y) {A B} :
    ok A → ok B → mp X Y (A + B) = mp X Y A + mp X Y B
  len (X) : Sb (obj X) → ℝ
  dur : ℝ
  total (X) : len X ⊤ = dur * X.space.rank
  bottom (X) : len X ⊥ = 0
  strictly (X) : StrictMono (len X)
  push {X Y} (f : Mor (obj X) (obj Y)) (U) :
    len Y (f.push U) + len X (U ⊓ f.ker) = len X U

namespace Lectern

variable {C : Ac} [Abel C] {s : Scale} {R : Type} [CommRing R]
  (P : Lectern s R C)

variable (X Y Z : Wire s)

lemma ok_id (X : Space s) : P.ok (Mat.id X) := P.admission.ofFn rfl _

lemma zero (h : X.space.grade = Y.space.grade) : P.mp X Y 0 = 0 := by
  have h0 := P.admission.zero h
  simpa using (P.add X Y h0 h0).symm

lemma neg {A} (h : P.ok A) : P.mp X Y (-A) = -P.mp X Y A :=
  eq_neg_of_add_eq_zero_left (by
    rw [← P.add X Y (P.admission.neg h) h, neg_add_cancel, P.zero X Y (P.admission.grade h)])

lemma comp_zero {A B}
    (hA : P.ok A) (hB : P.ok B) (h : ∀ᶠ i in s.U, Mat.seq A B i = 0) :
    P.mp X Y A ≫ₐ P.mp Y Z B = 0 := by
  have hAB := P.admission.seq hA hB
  rw [← P.seq X Y Z hA hB]
  exact (P.congr _ _ hAB (B := 0) h).trans (P.zero _ _ (P.admission.grade hAB))

lemma ker_factor {A B D} (hA : P.ok A) (hD : P.ok D)
    (h : ∀ᶠ i in s.U, B i = Mat.seq A D i) :
    (P.mp X Y A).ker ≤ (P.mp X Z B).ker := by
  rw [← P.congr _ _ (P.admission.seq hA hD) (h.mono fun _ hi => hi.symm),
    P.seq X Y Z hA hD, Mor.ker_seq, ← Mor.push_le_iff, Mor.push_ker]
  exact bot_le

lemma ker_target {A} (h : P.ok A) :
    (P.mp X (.leaf Y.space) A).ker = (P.mp X Y A).ker := by
  have e : ∀ᶠ i in s.U, A i = Mat.seq A (Mat.id Y.space) i := by
    classical
    exact .of_forall fun i => by rw [Mat.seq_apply, Mat.id_apply, Matrix.one_mul]
  exact le_antisymm (P.ker_factor _ _ _ h (P.ok_id _) e)
    (P.ker_factor _ _ _ h (P.ok_id _) e)

abbrev wbip (Y Z : Wire s) : Wire s := .leaf (Y.space.bip Z.space)

set_option backward.isDefEq.respectTransparency.types false in
lemma stack_ok_ker {A B} (hA : P.ok A) (hB : P.ok B) :
    P.ok (stack A B) ∧
    (P.mp X (wbip Y Z) (stack A B)).ker = (P.mp X Y A).ker ⊓ (P.mp X Z B).ker := by
  classical
  let u : Mat Y.space (Y.space.bip Z.space) R := Mat.ofFn fun _ => Sum.inl
  let v : Mat Z.space (Y.space.bip Z.space) R := Mat.ofFn fun _ => Sum.inr
  have h : Y.space.grade = Z.space.grade := (P.admission.grade hA).symm.trans
    (P.admission.grade hB)
  have hu : P.ok u := P.admission.ofFn (by simp [h]) _
  have hv : P.ok v := P.admission.ofFn (by simp [h]) _
  have e : stack A B = Mat.seq A u + Mat.seq B v := by
    apply Mat.ext
    rintro i (j|j) k <;> simp [stack, Mat.seq, Matrix.mul_apply, u, v, Mat.ofFn_apply]
  have ho : P.ok (stack A B) := e ▸
    P.admission.add (P.admission.seq hA hu) (P.admission.seq hB hv)
  refine ⟨ho, le_antisymm (le_inf ?_ ?_) ?_⟩
  · apply P.ker_factor _ _ _ ho (P.admission.transpose hu)
    refine .of_forall fun i => ?_
    ext
    simp [Mat.seq, Matrix.mul_apply, Mat.transpose, u, Mat.ofFn_apply, stack]
  · apply P.ker_factor _ _ _ ho (P.admission.transpose hv)
    refine .of_forall fun i => ?_
    ext
    simp [Mat.seq, Matrix.mul_apply, Mat.transpose, v, Mat.ofFn_apply, stack]
  · rw [e, P.add _ _ (P.admission.seq hA hu) (P.admission.seq hB hv),
      P.seq X Y _ hA hu, P.seq X Z _ hB hv, Mor.le_ker_iff, Mor.seq_add]
    rw [← Mor.seq_assoc, Mor.le_ker_iff.mp inf_le_left,
      Mor.zero_seq, zero_add, ← Mor.seq_assoc, Mor.le_ker_iff.mp inf_le_right, Mor.zero_seq]

/-- Positive comparison of kernel tests by row-span inclusion. -/
def Tested : Prop :=
  ∀ (X Y Z) {A B}, P.ok A → P.ok B →
    (∀ᶠ i in s.U, ∀ j, B i j ∈ Submodule.span R (Set.range (A i).row)) →
    (P.mp X Y A).ker ≤ (P.mp X Z B).ker

def tests (h : P.Tested) : Tests X.space R (Sb (P.obj X)) where
  valid {Y} A U := P.ok A ∧ (P.mp X (.leaf Y) A).ker = U
  id_ok := ⟨P.ok_id _, by rw [P.ker_target X X (P.ok_id _), P.id]; simp⟩
  zero_ok := ⟨P.admission.zero rfl, by rw [P.zero X (.leaf X.space) rfl, Mor.ker_zero]⟩
  stack_ok := by
    rintro Y Z _ _ _ _ ⟨hA, rfl⟩ ⟨hB, rfl⟩
    exact P.stack_ok_ker X (.leaf Y) (.leaf Z) hA hB
  compare := by
    rintro Y Z _ _ _ _ ⟨hA, rfl⟩ ⟨hB, rfl⟩
    exact h X (.leaf Y) (.leaf Z) hA hB

lemma reflects {A} (hA : P.ok A) (h : P.Tested) :
    (P.tests X h).lab.Reflects A (P.mp X Y A).ker :=
  (P.tests X h).reflects ⟨hA, P.ker_target X Y hA⟩

lemma eq_of_le {X} {U V : Sb (P.obj X)} (h : U ≤ V)
    (e : P.len X U = P.len X V) : U = V := by
  rcases h.eq_or_lt with h|h
  · exact h
  · exact ((P.strictly X h).ne e).elim

lemma len_range_ker {X Y} (f : Mor (P.obj X) (P.obj Y)) :
    P.len Y f.range + P.len X f.ker = P.dur * X.space.rank := by
  simpa only [Mor.push_top, top_inf_eq, P.total] using P.push f ⊤

/-- For the local lectern over an integer ring. -/
lemma tested_all (ha : ∀ {X Y : Space s} (A : Mat X Y R), X.grade = Y.grade → P.ok A) :
    P.Tested := by
  intro X Y Z A B hA hB h
  obtain ⟨D, e⟩ := factor_of_rows h
  refine P.ker_factor X Y Z hA (ha D ?_) e
  exact (P.admission.grade hA).symm.trans (P.admission.grade hB)

/-- For the generic lectern over a number field. -/
lemma tested_rank {K : Type} [Field K] (L : Lectern s K C)
    (hr : ∀ X Y Z {A B}, L.ok A → L.ok B → (∀ᶠ i in s.U, (A i).rank = (B i).rank) →
      L.len Y (L.mp X Y A).range = L.len Z (L.mp X Z B).range) : L.Tested := by
  intro X Y Z A B hA hB h
  obtain ⟨ho, he⟩ := L.stack_ok_ker X Y Z hA hB
  apply inf_eq_left.mp
  apply L.eq_of_le inf_le_left
  rw [← he]
  have e := L.len_range_ker (L.mp X (wbip Y Z) (stack A B))
  rw [hr X (wbip Y Z) Y ho hA (stack_rank_of_rows h)] at e
  exact add_left_cancel (e.trans (L.len_range_ker (L.mp X Y A)).symm)

end Lectern

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
