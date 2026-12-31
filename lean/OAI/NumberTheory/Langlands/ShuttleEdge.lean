module

public import OAI.NumberTheory.Langlands.Shuttle

/-! The edge identity of the wreath shuttle. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Meter
open Set Filter
open scoped RankMetric

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {x : α}

/-- Local agreement of cells after meeting a mask. -/
def EqAt (x : α) (m n : Meter α S) : Prop :=
  ∀ s, MeasurableSet s → x ⊓ m.cell s = x ⊓ n.cell s

lemma EqAt.splits {m n : Meter α S} (h : EqAt x m n) (hm : m.Splits x) : n.Splits x := by
  intro s hs
  rw [← h _ hs, ← h _ hs.compl]
  exact hm _ hs

lemma EqAt.prod {m n : Meter α (S × T)}
    (hf : EqAt x m.fst n.fst) (hs : EqAt x m.snd n.snd) (hm : m.Splits x) :
    EqAt x m n := by
  obtain ⟨fm,sm⟩ := splits_prod_iff.mp hm
  have hn := splits_prod_iff.mpr ⟨hf.splits fm, hs.splits sm⟩
  let p s := x ⊓ m.cell s = x ⊓ n.cell s
  have f s (h : MeasurableSet s) : p (Prod.fst ⁻¹' s) := by
    unfold p
    rw [← m.cell_fst h, ← n.cell_fst h]
    exact hf _ h
  have g s (h : MeasurableSet s) : p (Prod.snd ⁻¹' s) := by
    unfold p
    rw [← m.cell_snd h, ← n.cell_snd h]
    exact hs _ h
  intro s h
  refine (event_induction generateFrom_prod_cylinders (fun t => p t ∧ p tᶜ) ?_
    (by simp [p]) ?_ ?_ ?_ s h).1
  · rintro _ (⟨_,hx,rfl⟩ | ⟨_,hx,rfl⟩)
    · exact ⟨f _ hx, f _ hx.compl⟩
    · exact ⟨g _ hx, g _ hx.compl⟩
  · intro _ _ i; simpa using i.symm
  · unfold p
    rintro a b ha hb ⟨i,i'⟩ ⟨j,j'⟩
    constructor
    · rw [hm.inf_cell_union ha hb, hn.inf_cell_union ha hb, i,j]
    · have l (y z : α) : x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ (x ⊓ z) := by
        rw [← inf_inf_inf_comm, inf_idem]
      rw [compl_union,m.cell_inter ha.compl hb.compl,n.cell_inter ha.compl hb.compl]
      exact (l _ _).trans ((congrArg₂ (· ⊓ ·) i' j').trans (l _ _).symm)
  · intro u hu mono i
    let := Ranked.metricSpace α
    have M := m.tendsto_cell_iUnion hu mono
    have N := n.tendsto_cell_iUnion hu mono
    have c : Tendsto (fun _ : ℕ => x) atTop (nhds x) := tendsto_const_nhds
    constructor
    · exact tendsto_nhds_unique ((c.inf_nhds M).congr fun j => (i j).1) (c.inf_nhds N)
    · exact tendsto_nhds_unique
        ((c.inf_nhds (m.tendsto_cell_compl hu (.iUnion hu) M)).congr fun j => (i j).2)
        (c.inf_nhds (n.tendsto_cell_compl hu (.iUnion hu) N))

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Shuttle
open Set Meter
variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  {B : Type*} [MeasurableSpace B]

private lemma pin {N : Meter α (Shuttle A B)} {a i : A} {l : α} {p : Meter α B}
    (h : ∀ s, MeasurableSet s → N.cell (slot a i s) = l ⊓ p.cell s) {x : α} (hx : x ≤ l) :
    N.cell {w | w.tag = a} = l ∧
    ∀ s, MeasurableSet s →
      x ⊓ N.cell ((fun w => w.atTag i) ⁻¹' s) = x ⊓ p.cell s := by
  have t : N.cell {w | w.tag = a} = l := by simpa [slot] using h _ .univ
  refine ⟨t,fun s hs => ?_⟩
  have mt : MeasurableSet {w : Shuttle A B | w.tag = a} :=
    measurable_tag (measurableSet_singleton a)
  have v : l ⊓ N.cell ((fun w => w.atTag i) ⁻¹' s) = l ⊓ p.cell s := by
    nth_rw 1 [← t]
    rw [← N.cell_inter mt (measurable_atTag i hs)]
    exact h _ hs
  rw [← inf_eq_left.mpr hx,inf_assoc,v,inf_assoc]

variable (R : Meter α (Shuttle A B × Shuttle A B))

private lemma two_pin
    {a i b j : A} {l r : α} {p : Meter α (B × B)}
    (h : ∀ s, MeasurableSet s → R.fst.cell (slot a i s) = l ⊓ p.fst.cell s)
    (k : ∀ s, MeasurableSet s → R.snd.cell (slot b j s) = r ⊓ p.snd.cell s)
    {v} (hv : MeasurableSet v) :
    R.cell {w | (w.1.tag = a ∧ w.2.tag = b) ∧ (w.1.atTag i,w.2.atTag j) ∈ v}
      = (l ⊓ r) ⊓ p.cell v := by
  obtain ⟨ml,hl⟩ := pin h (show l ⊓ r ≤ l from inf_le_left)
  obtain ⟨mr,hr⟩ := pin k (show l ⊓ r ≤ r from inf_le_right)
  let C : Set (Shuttle A B × Shuttle A B) := {w | w.1.tag = a ∧ w.2.tag = b}
  let f := fun (w : Shuttle A B × Shuttle A B) => (w.1.atTag i,w.2.atTag j)
  have ma : MeasurableSet {w : Shuttle A B | w.tag = a} :=
    measurable_tag (measurableSet_singleton a)
  have mb : MeasurableSet {w : Shuttle A B | w.tag = b} :=
    measurable_tag (measurableSet_singleton b)
  have mc : MeasurableSet C := (measurable_fst ma).inter (measurable_snd mb)
  have x : R.cell C = l ⊓ r := by
    rw [← ml, ← mr, R.cell_fst ma, R.cell_snd mb, ← R.cell_inter (measurable_fst ma) (measurable_snd mb)]
    rfl
  have mf : Measurable f :=
    ((measurable_atTag i).comp measurable_fst).prodMk ((measurable_atTag j).comp measurable_snd)
  have eq : EqAt (l ⊓ r) (R.map f mf) p := by
    apply EqAt.prod
    · intro s hs
      rw [cell_fst _ hs, R.cell_map (measurable_fst hs), ← hl s hs, R.cell_fst (measurable_atTag i hs)]
      rfl
    · intro s hs
      rw [cell_snd _ hs, R.cell_map (measurable_snd hs), ← hr s hs, R.cell_snd (measurable_atTag j hs)]
      rfl
    · rw [← x]
      exact (R.splits_cell C).map _ _
  rw [← eq v hv, R.cell_map hv, ← x, ← R.cell_inter mc (mf hv)]
  rfl

variable [Group A] [Fintype A] [Group B]

/-- In a fan slice of the shuttle edge, tags determine which coordinate edge
is consulted; these edges are genuine pair edges (the two chosen coordinates
line up in the same color after accounting for the tag displacement).

`R` is a joint shuttle meter, `l` and `r` cells of its left and right tags.
`p a b` is the ambient coordinate pair meter needed at tag slice `a b`.
Only hypotheses: on the left (resp right) tag, left (resp right)
shuttle coordinates are given by the corresponding ambient labels.
No need for distinct coordinate colors on one wire to commute. -/
lemma edge_fan
    (mr : Measurable (fun z : B × B => z.1 * z.2⁻¹))
    (l r : A → α) (i : A) (p : A → A → Meter α (B × B))
    (hl : ∀ a b s, MeasurableSet s →
      R.fst.cell (slot a i s) = l a ⊓ (p a b).fst.cell s)
    (hr : ∀ a b s, MeasurableSet s →
      R.snd.cell (slot b (i * (a*b⁻¹)) s) = r b ⊓ (p a b).snd.cell s)
    {s : A → Set B} (hs : ∀ a, MeasurableSet (s a)) :
    R.cell ((fun w => w.1 * w.2⁻¹) ⁻¹' fan i s) =
      Finset.univ.sup (fun ab : A × A =>
        (l ab.1 ⊓ r ab.2) ⊓
          (p ab.1 ab.2).cell ((fun z => z.1 * z.2⁻¹) ⁻¹' s (ab.1 * ab.2⁻¹))) := by
  let t (u : A × A) : Set (Shuttle A B × Shuttle A B) :=
    {w | (w.1.tag = u.1 ∧ w.2.tag = u.2) ∧
      w.1.atTag i * (w.2.atTag (i * (u.1*u.2⁻¹)))⁻¹ ∈ s (u.1*u.2⁻¹)}
  have : ((fun w => w.1 * w.2⁻¹) ⁻¹' fan i s) = ⋃ u ∈ Finset.univ, t u := by
    ext w
    simp only [mem_preimage, fan, mem_ofPred, ratio, tag_mul, tag_inv, mem_iUnion,
      Finset.mem_univ, exists_true_left]
    constructor
    · intro h
      exact ⟨(w.1.tag,w.2.tag), ⟨rfl,rfl⟩, h⟩
    · rintro ⟨⟨a,b⟩,⟨h,k⟩,m⟩
      rw [h,k]
      exact m
  rw [this, R.cell_biUnion]
  · exact Finset.sup_congr rfl fun u _ =>
      two_pin R (hl u.1 u.2) (hr u.1 u.2) (mr (hs (u.1 * u.2⁻¹)))
  · intro u _
    have l' : MeasurableSet {w : Shuttle A B × Shuttle A B | w.1.tag = u.1} :=
       measurable_fst (measurable_tag (B := B) (measurableSet_singleton u.1))
    have r' : MeasurableSet {w : Shuttle A B × Shuttle A B | w.2.tag = u.2} :=
       measurable_snd (measurable_tag (B := B) (measurableSet_singleton u.2))
    exact (l'.inter r').inter
      ((((measurable_atTag i).comp measurable_fst).prodMk
         ((measurable_atTag (i * (u.1*u.2⁻¹))).comp measurable_snd))
        (mr (hs (u.1*u.2⁻¹))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Shuttle
