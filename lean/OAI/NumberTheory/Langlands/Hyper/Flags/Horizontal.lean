module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Ambient
public import OAI.NumberTheory.Langlands.Hyper.HyperSplit
import OAI.NumberTheory.Langlands.Hyper.Flags.Relative

/-!
# Horizontal acyclicity in range

Split off the support variables one at a time using deletion of vertices. A
fully split piece gives an ordinary relative cochain problem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

variable {k : Type} [Field k] [CharZero k] {B Q : Type*}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]
  {b : DGA k B} {g : Grade k Q}

variable (b g)

/-- Delete vertex i. -/
def del (i : ℕ) : (sign b g).Hom (sign b g) :=
  lift b g (ι b g) (fun j => if j = i then 0 else u b g j)
    (fun _ => by split; exact Grade.degree_zero; exact degree_u b g _)

lemma del_ι (i x) : del b g i (ι b g x) = ι b g x :=
  lift_ι ..

lemma del_u (i j x) :
    del b g i (u b g j x) = if j = i then 0 else u b g j x := by
  rw [del, lift_u]
  split <;> rfl

lemma del_comm (i j x) :
    del b g i (del b g j x) = del b g j (del b g i x) := by
  induction x using induction b g with
  | base => simp only [del_ι]
  | gen l =>
    by_cases hi : l = i <;> by_cases hj : l = j <;>
      simp (disch := assumption) only [del_u, ite_eq_left, ite_eq_right, map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | mul _ _ hx hy => simp only [map_mul, hx, hy]

variable {b g} {I J D T : Face} {i : ℕ} {x : W b g}

lemma Here.erase (hx : Here I x) (i) : Here (I.erase i) (del b g i x) := by
  induction hx with
  | base => rw [del_ι]; exact .base _
  | gen hj =>
    rw [del_u]
    split
    · exact .zero
    · next ne => exact .gen (Finset.mem_erase.mpr ⟨ne, hj⟩) _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul hy

lemma Here.fix (hx : Here I x) (hi : i ∉ I) : del b g i x = x := by
  induction hx with
  | base => rw [del_ι]
  | gen hj => rw [del_u, ite_eq_right (fun (e : _ = i) => hi (e ▸ hj))]
  | add _ _ hx hy => rw [map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, hx, hy]

def All (D : Face) (x : W b g) : Prop :=
  ∀ i ∈ D, del b g i x = 0

lemma All.zero : All D (0 : W b g) := fun _ _ => map_zero _

lemma All.mono (hx : All D x) (le : I ⊆ D) : All I x := fun _ hi => hx _ (le hi)

lemma All.vanish (hx : All D x) (h : Here I x) (miss : ¬ D ⊆ I) : x = 0 := by
  obtain ⟨j, hj, ne⟩ := Finset.not_subset.mp miss
  exact (h.fix ne).symm.trans (hx j hj)

lemma All.erase (hx : All D x) (i) : All D (del b g i x) :=
  fun j hj => by rw [del_comm, hx j hj, map_zero]

lemma All.step (hx : All D x) (h : Here I x) (i) :
    All (insert i D) (x - del b g i x) := by
  intro j hj
  rw [map_sub]
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [(h.erase _).fix (Finset.notMem_erase _ _), sub_self]
  · rw [hx j hj, hx.erase i j hj, sub_self]

/-- Projection extracting full support. -/
lemma extractor (b : DGA k B) (g : Grade k Q) (D : Face) :
    ∃ P : W b g →ₗ[k] W b g,
      (∀ x, All D x → P x = x) ∧
      ∀ I x, Here I x → ¬ D ⊆ I → P x = 0 := by
  induction D using Finset.induction with
  | empty =>
    exact ⟨.id, fun _ _ => rfl, fun _ _ _ miss => (miss (Finset.empty_subset _)).elim⟩
  | insert a D _ ih =>
    obtain ⟨P, fix, van⟩ := ih
    refine ⟨P.comp (LinearMap.id - (del b g a).toLinearMap), fun x hx => ?_,
      fun I x hx miss => ?_⟩
    · change P (x - del b g a x) = _
      rw [hx a (Finset.mem_insert_self ..), sub_zero]
      exact fix x (hx.mono (Finset.subset_insert ..))
    · change P (x - del b g a x) = 0
      by_cases ha : a ∈ I
      · exact van I _ (hx.sub ((hx.erase a).mono (Finset.erase_subset ..)))
          (fun le => miss (Finset.insert_subset ha le))
      · rw [hx.fix ha, sub_self, map_zero]

inductive Light (q : ℤ) : W b g → Prop
  | zero : Light q 0
  | small {I : Face} {x : W b g} (h : Here I x) (le : I.card ≤ q) : Light q x
  | add {x y : W b g} : Light q x → Light q y → Light q (x+y)

variable {p q : ℤ}

lemma Light.mul {y} (hx : Light p x) (hy : Light q y) : Light (p+q) (x*y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb
  | @small I _ hx _ =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ha hb => rw [mul_add]; exact ha.add hb
    | @small J _ hy _ =>
      exact .small ((hx.mono Finset.subset_union_left).mul (hy.mono Finset.subset_union_right))
        (by have := Finset.card_union_le I J; omega)

lemma Light.kill (light : Light q x) (lt : q < D.card) (all : All D x) : x = 0 := by
  obtain ⟨P, fix, van⟩ := extractor b g D
  rw [← fix x all]
  clear all
  induction light with
  | zero => exact map_zero _
  | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | small h _ => exact van _ _ h fun le => by have := Finset.card_le_card le; omega

lemma light (hb : b.From 0) (hg : g.From 1) :
    ∀ q x, (sign b g).Homog q x → Light q x := by
  apply Free.homog_induction
  · intro i x hx
    rcases lt_or_ge i 0 with hi|hi
    · rw [hb hi hx, map_zero]; exact .zero
    exact .small (I := ∅) (.base _) (by simpa)
  · intro i x hx
    rcases lt_or_ge i 1 with hi|hi
    · have e : x = 0 := Finsupp.ext fun j => hg hi ((degree_eval g j).pres hx)
      rw [e, map_zero]
      exact .zero
    clear hx
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact .zero
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
    | single j => exact .small (.gen (Finset.mem_singleton_self j) _) (by simpa)
  · exact fun _ _ _ _ _ => Light.add
  · exact fun _ _ _ _ _ _ => Light.mul

/-- One stage of splitting by supports. D: required vertices; T: as yet unprocessed. -/
structure Stage (D T I : Face) (q : ℤ) (x : W b g) : Prop where
  val : Value I q x
  pool : Here (D ∪ T) x
  full : All D x

lemma Value.erase (h : Value I q x) (i) : Value I q (del b g i x) :=
  ⟨(h.here.erase i).mono (Finset.erase_subset ..), (del b g i).homog h.hom⟩

lemma Stage.erase (h : Stage D (insert i T) I q x) :
    Stage D T I q (del b g i x) := by
  refine ⟨h.val.erase _, (h.pool.erase _).mono ?_, h.full.erase _⟩
  rw [Finset.union_insert]
  exact Finset.erase_insert_subset ..

lemma Stage.step (h : Stage D (insert i T) I q x) :
    Stage (insert i D) T I q (x - del b g i x) := by
  refine ⟨h.val.sub h.erase.val, ?_, h.full.step h.pool _⟩
  rw [Finset.insert_union, ← Finset.union_insert]
  exact h.pool.sub ((h.pool.erase _).mono (Finset.erase_subset ..))

variable (hb : b.From 0) (hg : g.From 1)
  (bd : p < J.card ∨ q < J.card) {f : Cochain (W b g)}

def Row (J : Face) (p q : ℤ) (f : Cochain (W b g)) : Prop :=
  ∀ s, On J s → len s = p → Value (carrier s) q (f s)

include hb hg bd

lemma split_solve (dj : D ⊆ J) (tj : T ⊆ J)
    (row : ∀ s, On J s → len s = p → Stage D T (carrier s) q (f s))
    (coc : ∀ s, On J s → len s = p+1 → δ f s = 0) :
    ∃ v, Row J (p-1) q v ∧ ∀ s, On J s → len s = p → δ v s = f s := by
  induction T using Finset.induction generalizing D f with
  | insert i T _ ih =>
    let e := fun s => del b g i (f s)
    have ze s (hs : On J s) (l : len s = p+1) : δ e s = 0 := by
      rw [δ_map, coc s hs l, map_zero]
    obtain ⟨ij, tj'⟩ := Finset.insert_subset_iff.mp tj
    obtain ⟨v, hv, ev⟩ := ih dj tj' (fun s hs l => (row s hs l).erase) ze
    obtain ⟨w, hw, ew⟩ := ih (f := f - e) (Finset.insert_subset ij dj) tj'
      (fun s hs l => (row s hs l).step)
      (fun s hs l => by rw [δ_sub, Pi.sub_apply, coc s hs l, ze s hs l, sub_self])
    exact ⟨w + v, fun s hs l => (hw s hs l).add (hv s hs l),
      fun s hs l => by
        rw [δ_add, Pi.add_apply, ew s hs l, ev s hs l]
        exact sub_add_cancel ..⟩
  | empty =>
    by_cases ok : D.card < J.card ∨ p < J.card
    · have r : Relative (Value.space b g D q).toAddSubgroup J D p f :=
        ⟨fun s hs l => ⟨(Finset.union_empty D ▸ (row s hs l).pool), (row s hs l).val.hom⟩,
          fun s hs l => (row s hs l).full.vanish (row s hs l).val.here⟩
      obtain ⟨v, hv, ev⟩ := r.solve dj ok coc
      refine ⟨v, fun s hs l => ?_, ev⟩
      by_cases h : D ⊆ carrier s
      · exact Value.mono (hv.mem s hs l) h
      rw [hv.van s hs l h]
      exact .zero
    · refine ⟨0, fun _ _ _ => .zero, fun s hs l => ?_⟩
      rw [δ_zero, Pi.zero_apply]
      exact ((light hb hg _ _ (row s hs l).val.hom).kill (by omega) (row s hs l).full).symm

/-- Acyclic row in range. -/
theorem horizontal (h : Row J p q f) (coc : ∀ s, On J s → len s = p+1 → δ f s = 0) :
    ∃ v, Row J (p-1) q v ∧ ∀ s, On J s → len s = p → δ v s = f s :=
  split_solve hb hg bd (Finset.empty_subset _) (Finset.Subset.refl _) (fun s hs l =>
    ⟨h s hs l, (h s hs l).here.mono (hs.le.trans Finset.subset_union_right),
      fun _ mem => (Finset.notMem_empty _ mem).elim⟩) coc

end OAI.NumberTheory.Langlands.Hyper.Flags
