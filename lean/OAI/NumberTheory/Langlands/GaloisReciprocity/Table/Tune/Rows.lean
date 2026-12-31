module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Toll

/-!
# Working axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R}
  (a : Tune Q)

lemma axes_ex : ∃ m ⊆ a.c.l, m.ncard = Q.K :=
  Set.exists_subset_card_eq ((Nat.le_add_left ..).trans a.c.width)

/-- Selected working axes. -/
def axes := a.axes_ex.choose
def rest := a.c.l \ a.axes
def work : Block R a.c.k := block (Pen.w '' a.axes)

lemma axes_le : a.axes ⊆ a.c.l := a.axes_ex.choose_spec.1

lemma axes_card : a.axes.ncard = Q.K := a.axes_ex.choose_spec.2

lemma rest_le : a.rest ⊆ a.c.l := Set.sdiff_subset

lemma rest_card : a.m ≤ a.rest.ncard := by
  have eq := Set.ncard_sdiff_add_ncard_of_subset a.axes_le
  rw [a.axes_card] at eq
  exact Nat.le_of_add_le_add_right (a.c.width.trans_eq eq.symm)

lemma work_live : a.work ≤ block (Pen.w '' a.c.l) := block_mono (Set.image_mono a.axes_le)

lemma work_active : a.work ≤ block (active a.c.l) :=
  a.work_live.trans (block_mono (waves_active _))

lemma work_rest : a.work ≤ block (active a.rest)ᶜ :=
  block_mono ((Set.image_mono (show a.axes ⊆ a.restᶜ from
    fun _ h e => e.2 h)).trans wave_disjoint)

def indices : a.axes ≃ Fin Q.K :=
  Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans a.axes_card)

open Classical in
/-- The actual row vector. -/
def row : Q.Row →ₗ[R] WX R a.c.k where
  toFun v i := if h : i ∈ a.axes then v (a.indices ⟨i,h⟩) else 0
  map_add' v w := by ext i; by_cases h : i ∈ a.axes <;> simp [h]
  map_smul' u v := by ext i; by_cases h : i ∈ a.axes <;> simp [h]

lemma row_inj : Function.Injective a.row := by
  intro v w e
  ext i
  obtain ⟨⟨j,h⟩,rfl⟩ := a.indices.surjective i
  simpa [row,h] using congrFun e j

lemma row_work (v) : wav (a.row v) ∈ a.work := by
  intro l hj
  cases l with
  | w i =>
    have : i ∉ a.axes := fun h => hj ⟨_,h,rfl⟩
    simp [row,this]
  | _ => rfl

/-- Block to charge for a row set. -/
def charge (S : Set Q.Row) : Block R a.c.k :=
  (Submodule.span R (a.row '' S)).map wav ⊔ block {.z,.j}

lemma charge_active (S) : a.charge S ≤ block (active a.c.l) := by
  refine sup_le ?_ (block_mono (pivots_active _))
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
  exact a.work_active (a.row_work v)

variable [Finite R] [Nontrivial R]

lemma length_charge (S) :
    spanLen (a.charge S) = spanLen (Submodule.span R S) + 2 := by
  rw [charge,spanLen_sup (disjoint_pivots _),len_pivots,spanLen_wav, ← Submodule.map_span]
  simp only [spanLen,nlen, ← Nat.card_congr
    ((Submodule.span R S).equivMapOfInjective a.row a.row_inj).toEquiv]

lemma high_charge {S} (h : Q.K ≤ Nat.card (Submodule.span R S)) :
    Q.r + 2 + Q.jump ≤ spanLen (a.charge S) := by
  rw [a.length_charge,add_right_comm]
  gcongr
  exact Q.jump_r h

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
