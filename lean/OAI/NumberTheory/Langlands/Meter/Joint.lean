module

public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.Meter.Read
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.Meter.Extend

/-! # Joint labels -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

/-!
## Marginals on product label spaces
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

variable {ι : Type*} {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  {Ω : Type*} [MeasurableSpace Ω]
open MeasurableSpace

def marginal (p : Meter α (∀ i, T i)) (i : ι) : Meter α (T i) :=
  p.map (· i) (measurable_pi_apply i)

variable (p : Meter α (∀ i, T i))

theorem read_marginal (i) : p.Read (p.marginal i) (· i) := p.read_map ..

theorem cell_marginal (i) {s} (hs : MeasurableSet s) :
    (p.marginal i).cell s = p.cell ((· i) ⁻¹' s) := p.cell_map hs

variable {p}

theorem Read.marginal {q : Meter α Ω} {f} (h : q.Read p f) (i) :
    q.Read (p.marginal i) (fun x ↦ f x i) :=
  h.trans (p.read_marginal _)

theorem generateFrom_pi_coords :
    generateFrom {s : Set (∀ i, T i) | ∃ i t, MeasurableSet t ∧ (· i) ⁻¹' t = s} =
      (inferInstance : MeasurableSpace (∀ i, T i)) := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun i ↦ ?_)
  · rintro _ ⟨i,t,ht,rfl⟩
    exact measurable_pi_apply i ht
  · rintro _ ⟨t,ht,rfl⟩
    exact measurableSet_generateFrom ⟨i,t,ht,rfl⟩

theorem ext_pi {p' : Meter α (∀ i, T i)}
    (h : ∀ i, p.marginal i = p'.marginal i) : p = p' := by
  apply ext_of_generateFrom generateFrom_pi_coords
  rintro _ ⟨i,s,hs,rfl⟩
  rw [← preimage_compl, ← cell_marginal _ i hs, ← cell_marginal _ i hs,
    ← cell_marginal _ i hs.compl, ← cell_marginal _ i hs.compl, h]
  exact ⟨rfl,rfl⟩

theorem read_pi_iff {q : Meter α Ω} {f} :
    q.Read p f ↔ ∀ i, q.Read (p.marginal i) (fun x ↦ f x i) := by
  refine ⟨fun h ↦ h.marginal, fun h ↦ ⟨Measurable.of_eval (fun i ↦ (h i).measurable),
    ext_pi (fun i ↦ ?_)⟩⟩
  exact ((q.read_map _ _).marginal i).eq (h i) (.of_forall fun _ ↦ rfl)

theorem splits_pi_iff {x : α} : p.Splits x ↔ ∀ i, (p.marginal i).Splits x := by
  refine ⟨fun h _ ↦ h.map _ _, fun h ↦ splits_of_generateFrom generateFrom_pi_coords ?_⟩
  rintro _ ⟨i,s,hs,rfl⟩
  rw [← preimage_compl, ← cell_marginal _ i hs, ← cell_marginal _ i hs.compl]
  exact (h i).binary hs

theorem commute_pi_iff {q : Meter α Ω} : p.Commute q ↔ ∀ i, (p.marginal i).Commute q :=
  ⟨fun h _ ↦ h.map_left _ _, fun h s hs ↦ splits_pi_iff.mpr (fun i ↦ h i s hs)⟩

end OAI.NumberTheory.Langlands.Meter

/-!
## Joint meters for families of bits

We build finitely additive cells on the cube for any finite family,
then take their eventual values on cylinders.
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

/-- Meet of two cuts assembled from two components. -/
theorem Binary.pieces_inf {a b x y z w : α} (hc : IsCompl a b)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ a) (hw : w ≤ b) :
    (x ⊔ y) ⊓ (z ⊔ w) = (x ⊓ z) ⊔ (y ⊓ w) := by
  have h := ((of_le_left hx).sup (of_le_right hy)).inf
    ((of_le_left hz).sup (of_le_right hw)) hc
  have aux (i j k : α) : i ⊓ j ⊓ k = (i ⊓ k) ⊓ (j ⊓ k) := by grind
  rw [← h, aux _ _ a, aux _ _ b, sup_inf_cancel hc.1 hx hy, sup_inf_cancel hc.1 hz hw,
    sup_comm x y, sup_comm z w, sup_inf_cancel hc.symm.1 hy hx, sup_inf_cancel hc.symm.1 hw hz]

theorem compl_singleton_false : ({false} : Set Bool)ᶜ = {true} := by
  ext b; cases b <;> simp

variable {ι : Type*}
open Classical Filter

private structure Good (m : ι → Meter α Bool) (I : Finset ι) (c : Set (ι → Bool) → α) : Prop where
  empty : c ∅ = ⊥
  univ : c univ = ⊤
  inter : ∀ s t, c (s ∩ t) = c s ⊓ c t
  union : ∀ s t, c (s ∪ t) = c s ⊔ c t
  splits : ∀ i s, (m i).Splits (c s)
  coord : ∀ i ∈ I, ∀ t, c ((· i) ⁻¹' t) = (m i).cell t

variable (m : ι → Meter α Bool) (hm : ∀ i j, (m i).Commute (m j))
include hm

private theorem good (I : Finset ι) : ∃ c, Good m I c := by
  induction I using Finset.induction_on with
  | empty =>
    let z : ι → Bool := fun _ ↦ false
    exact ⟨fun s ↦ if z ∈ s then ⊤ else ⊥, by simp, by simp,
      by intro s t; by_cases z ∈ s <;> by_cases z ∈ t <;> simp [*],
      by intro s t; by_cases z ∈ s <;> by_cases z ∈ t <;> simp [*],
      by intro i s; split <;> simp,
      by simp⟩
  | @insert i I hi ih =>
    obtain ⟨c,h⟩ := ih
    let f b (x : ι → Bool) := Function.update x i b
    let d b s := c (f b ⁻¹' s) ⊓ (m i).cell {b}
    have hc := (m i).cell_isCompl (measurableSet_singleton false)
    rw [compl_singleton_false] at hc
    refine ⟨fun s ↦ d false s ⊔ d true s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [d,h.empty]
    · simp [d,h.univ,hc.sup_eq_top]
    · intro s t
      have hd b : d b (s ∩ t) = d b s ⊓ d b t := by
        simp only [d, preimage_inter, h.inter]; grind
      rw [hd, hd]
      exact (Binary.pieces_inf hc inf_le_right inf_le_right inf_le_right inf_le_right).symm
    · intro s t
      have hd b : d b (s ∪ t) = d b s ⊔ d b t := by
        unfold d
        rw [preimage_union,h.union,(h.splits i _).sup_inf_cell (h.splits _ _)]
      rw [hd, hd, sup_sup_sup_comm]
    · intro j s
      have hd b : (m j).Splits (d b s) :=
        (h.splits j _).inf ((hm j i).splits_cell _)
      exact (hd _).sup (hd _)
    · intro j hj t
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hd b : d b ((· j) ⁻¹' t) = (m j).cell t ⊓ (m j).cell {b} := by
          unfold d
          rw [← cell_inter _ (Set.toFinite t).measurableSet (measurableSet_singleton b)]
          by_cases hb : b ∈ t
          · rw [show f b ⁻¹' ((· j) ⁻¹' t) = univ by ext; simp [f,hb],
              h.univ, top_inf_eq, inter_eq_self_of_subset_right (singleton_subset_iff.mpr hb)]
          · rw [show f b ⁻¹' ((· j) ⁻¹' t) = ∅ by ext; simp [f,hb],
              h.empty, bot_inf_eq, show t ∩ {b} = ∅ by grind, cell_empty]
        rw [hd,hd,← compl_singleton_false]
        exact (m j).splits_cell t _ (measurableSet_singleton _)
      · have hne : j ≠ i := by rintro rfl; contradiction
        have hf b : f b ⁻¹' ((· j) ⁻¹' t) = (· j) ⁻¹' t := by
          ext; simp [f, Function.update_of_ne hne]
        unfold d
        rw [hf,hf,← compl_singleton_false, h.splits i _ _ (measurableSet_singleton _),
          h.coord j hj]

theorem exists_pi_bit [RankCC α] :
    ∃ p : Meter α (ι → Bool), ∀ i, p.marginal i = m i := by
  choose c hc using good m hm
  let C := generateSetAlgebra {s : Set (ι → Bool) | ∃ i t,
    MeasurableSet t ∧ (· i) ⁻¹' t = s}
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hcl : ∀ s ∈ C, IsClopen s := by
    intro s hs
    induction hs using generateSetAlgebra_induction with
    | base s hs =>
      obtain ⟨i,t,-,rfl⟩ := hs
      exact (isClopen_discrete t).preimage (continuous_apply i)
    | empty => exact isClopen_empty
    | compl _ _ ih => exact ih.compl
    | union _ _ _ _ ih jh => exact ih.union jh
  have h (s) (hs : s ∈ C) : ∃ x y, ∀ᶠ I in atTop, c I s = x ∧ c I sᶜ = y := by
    induction hs using generateSetAlgebra_induction with
    | base s hs =>
      obtain ⟨i,t,-,rfl⟩ := hs
      rw [← preimage_compl]
      exact ⟨_,_, (eventually_finset_mem_atTop i).mono fun I hi ↦
        ⟨(hc I).coord i hi t, (hc I).coord i hi tᶜ⟩⟩
    | empty =>
      rw [compl_empty]
      exact ⟨_,_, .of_forall fun I ↦ ⟨(hc I).empty, (hc I).univ⟩⟩
    | compl _ _ ih =>
      rw [compl_compl]
      obtain ⟨x,y,h⟩ := ih
      exact ⟨y,x,h.mono fun _ hi ↦ hi.symm⟩
    | union _ _ _ _ ih jh =>
      obtain ⟨x,y,h⟩ := ih
      obtain ⟨z,w,k⟩ := jh
      refine ⟨x ⊔ z,y ⊓ w,?_⟩
      filter_upwards [h,k] with I h k
      rw [compl_union, (hc I).union, (hc I).inter,h.1,h.2,k.1,k.2]
      exact ⟨rfl,rfl⟩
  choose! d hd using (show ∀ s ∈ C, ∃ x, ∀ᶠ I in atTop, c I s = x from by
    intro s hs; obtain ⟨x,_,h⟩ := h s hs; exact ⟨x,h.mono fun _ hi ↦ hi.1⟩)
  have eq {s x} (hs : s ∈ C) (h : ∀ᶠ I in atTop, c I s = x) : d s = x := by
    obtain ⟨_,hi,hi'⟩ := ((hd s hs).and h).exists
    exact hi.symm.trans hi'
  obtain ⟨p,hp⟩ := exists_of_clopen hC hcl
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_pi_coords) d
    (eq hC.empty_mem (.of_forall fun I ↦ (hc I).empty))
    (eq hC.univ_mem (.of_forall fun I ↦ (hc I).univ)) (by
      intro s t hs ht
      apply eq (hC.inter_mem hs ht)
      filter_upwards [hd s hs, hd t ht] with I h k
      rw [(hc I).inter,h,k]) (by
      intro s t hs ht
      apply eq (hC.union_mem hs ht)
      filter_upwards [hd s hs, hd t ht] with I h k
      rw [(hc I).union,h,k])
  refine ⟨p,fun i ↦ ext fun t ht ↦ ?_⟩
  have hs : (· i) ⁻¹' t ∈ C := self_subset_generateSetAlgebra ⟨i,t,ht,rfl⟩
  rw [cell_marginal p i ht, hp _ hs]
  exact eq hs ((eventually_finset_mem_atTop i).mono fun I hi ↦ (hc I).coord i hi _)

end OAI.NumberTheory.Langlands.Meter

/-!
## Joint meters

Encode standard Borel labels as sequences of bits.
Apply cube construction to a commuting family of bits.
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Trivial label in the trivial lattice, even on an empty space. -/
def ofSubsingleton (α S : Type*) [Lattice α] [BoundedOrder α] [Ranked α] [Subsingleton α]
    [MeasurableSpace S] : Meter α S :=
  ofCell (fun _ ↦ ⊥) 0 rfl (Subsingleton.elim _ _)
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _) (by simp)

theorem space_nonempty [Nontrivial α] (m : Meter α S) : Nonempty S := by
  by_contra! hemp
  have he : (univ : Set S) = ∅ := eq_empty_of_isEmpty _
  exact bot_ne_top (α := α) (by rw [← m.cell_empty, ← m.cell_univ, he])

open MeasurableSpace

private theorem encode [Nontrivial α] [StandardBorelSpace S] (m : Meter α S) :
    ∃ (e : S → ℕ → Bool) (he : Measurable e), ∃ d, (m.map e he).Read m d := by
  have := m.space_nonempty
  obtain ⟨e,he,hi⟩ := measurable_injection_nat_bool_of_countablySeparated S
  have hb := he.measurableEmbedding hi
  exact ⟨e,he,hb.invFun,hb.measurable_invFun,
    ((m.read_map e he).map _ hb.measurable_invFun).eq m.read_self (.of_forall hb.leftInverse_invFun)⟩

variable [RankCC α]

/-- Joint meter for any pairwise commuting family of standard Borel labels.
No countability requirement on the family. -/
theorem exists_pi {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)]
    (m : ∀ i, Meter α (X i)) (hm : ∀ i j, (m i).Commute (m j)) :
    ∃ p : Meter α (∀ i, X i), ∀ i, p.marginal i = m i := by
  rcases subsingleton_or_nontrivial α with h|h
  · exact ⟨ofSubsingleton _ _, fun _ ↦ Subsingleton.elim _ _⟩
  choose e he d hd using (fun i ↦ encode (m i))
  let n i := (m i).map (e i) (he i)
  let b (k : ι × ℕ) := (n k.1).marginal k.2
  have hn i j : (n i).Commute (n j) := ((hm i j).map_left _ _).map_right _ _
  obtain ⟨q,hq⟩ := exists_pi_bit b (fun i j ↦ ((hn _ _).map_left _ _).map_right _ _)
  have hr i : q.Read (n i) (fun x k ↦ x (i,k)) := by
    refine read_pi_iff.mpr fun k ↦ ?_
    exact ⟨measurable_pi_apply (i,k), hq (i,k)⟩
  let f (x : ι × ℕ → Bool) (i : ι) := d i (fun k ↦ x (i,k))
  have hf i : q.Read (m i) (fun x ↦ f x i) := (hr i).trans (hd i)
  have hp := q.read_map f (Measurable.of_eval (fun i ↦ (hf i).measurable))
  exact ⟨_, fun i ↦ (hp.marginal i).eq (hf i) (.of_forall fun _ ↦ rfl)⟩

theorem Commute.joint [StandardBorelSpace S] [StandardBorelSpace T]
    {m : Meter α S} {n : Meter α T} (h : m.Commute n) : m.Joint n := by
  rcases subsingleton_or_nontrivial α with hα|hα
  · exact ⟨ofSubsingleton _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨e,he,u,hu⟩ := encode m
  obtain ⟨f,hf,v,hv⟩ := encode n
  let g : Bool → Meter α (ℕ → Bool)
    | false => m.map e he
    | true => n.map f hf
  have hc : (g false).Commute (g true) := (h.map_left _ _).map_right _ _
  obtain ⟨p,hp⟩ := exists_pi g (by
    rintro (_|_) (_|_)
    exacts [commute_self _, hc, hc.symm, commute_self _])
  have hr i : p.Read (g i) (· i) := ⟨_,hp i⟩
  exact ((hr false).trans hu).joint ((hr true).trans hv)

end OAI.NumberTheory.Langlands.Meter

/-!
## Joint label on a product space
-/

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

variable [RankCC α]
  {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

/-- Joint meter. Unlike `prod`, takes a proof argument. -/
def pi (m : ∀ i, Meter α (X i)) (hm : ∀ i j, (m i).Commute (m j)) :
    Meter α (∀ i, X i) :=
  (exists_pi m hm).choose

@[simp] theorem marginal_pi (m : ∀ i, Meter α (X i)) (hm) (i) :
    (pi m hm).marginal i = m i :=
  (exists_pi m hm).choose_spec i

theorem pi_read (m : ∀ i, Meter α (X i)) (hm) (i) :
    (pi m hm).Read (m i) (· i) := ⟨_, marginal_pi _ _ _⟩

variable {Ω : Type*} [MeasurableSpace Ω] {m : ∀ i, Meter α (X i)}

theorem read_pi {q : Meter α Ω} {f : ∀ i, Ω → X i} (hf : ∀ i, q.Read (m i) (f i)) :
    q.Read (pi m (fun i j ↦ ((hf i).joint (hf j)).commute)) (fun x i ↦ f i x) := by
  simp only [read_pi_iff,marginal_pi]
  exact hf

end OAI.NumberTheory.Langlands.Meter
