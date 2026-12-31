module

public import OAI.NumberTheory.Langlands.Slots
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Packing colored slots

Order each finite chart however desired and tensor its batteries.
Use tensor coherence on positions.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Slots

open scoped Ac
open Set

variable {κ : Type*} {N : Ac} [Tensor N]

private structure Diagram (κ : Type*) where
  val : Ctx κ
  serial : val.pos → ℕ

open Diagram

private abbrev Diagram.lab (x : Diagram κ) (i : x.val.pos) : Slot κ := (x.val.lab i, x.serial i)

private abbrev Diagram.one : Diagram κ := ⟨.one, Empty.elim⟩
private abbrev Diagram.leaf (v : Slot κ) : Diagram κ := ⟨.leaf v.1, fun _ => v.2⟩
private abbrev Diagram.pair (x y : Diagram κ) : Diagram κ :=
  ⟨x.val.pair y.val, Sum.elim x.serial y.serial⟩

private structure Lists (r : Set (Slot κ)) (x : Diagram κ) : Prop where
  inj : Function.Injective x.lab
  range : Set.range x.lab = r

private theorem lists_empty : Lists (κ := κ) ∅ .one where
  inj x := x.elim
  range := by
    ext v
    constructor
    · rintro ⟨⟨⟩, -⟩
    · exact False.elim

private theorem lists_leaf (v : Slot κ) : Lists {v} (.leaf v) where
  inj _ _ _ := rfl
  range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, rfl⟩
      exact rfl
    · rintro _ rfl
      exact ⟨(), rfl⟩

variable {x y z w : Diagram κ} {r s : Set (Slot κ)}

private theorem Lists.mem (h : Lists r x) (i) : x.lab i ∈ r := h.range ▸ Set.mem_range_self _

private theorem Lists.pair (hx : Lists r x) (hy : Lists s y) (hd : Disjoint r s) :
    Lists (r ∪ s) (x.pair y) where
  inj := by
    have ne (i j) : x.lab i ≠ y.lab j :=
      fun e => disjoint_left.mp hd (e ▸ hx.mem i) (hy.mem j)
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (hx.inj e)
    · exact (ne i j e).elim
    · exact (ne j i e.symm).elim
    · exact congrArg Sum.inr (hy.inj e)
  range := by
    rw [← hx.range, ← hy.range]
    ext v
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩

private theorem exists_lists (hr : r.Finite) : ∃ x, Lists r x := by
  induction r, hr using Set.Finite.induction_on with
  | empty => exact ⟨_, lists_empty⟩
  | @insert v r hv _ ih =>
    rw [← singleton_union]
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, (lists_leaf v).pair hx (disjoint_singleton_left.mpr hv)⟩

variable (F : κ → N)

private def Implements (x y : Diagram κ) (m : Move κ)
    (f : IsoA ((val x).eval F) ((val y).eval F)) : Prop :=
  ∃ e : Ctx.Iso (val x) (val y), f = e.coh F ∧ ∀ i, y.lab (e i) = m (x.lab i)

private theorem implements_exists (m : Move κ) (hx : Lists r x) (hy : Lists s y)
    (h : m '' r = s) : ∃ f, Implements F x y m f := by
  have a (i) : m (x.lab i) ∈ Set.range y.lab := by
    rw [hy.range, ← h]
    exact mem_image_of_mem _ (hx.mem i)
  choose j hj using a
  have inj : Function.Injective j := by
    intro i k e
    apply hx.inj
    apply m.injective
    rw [← hj, ← hj, e]
  have surj : Function.Surjective j := by
    intro k
    have hp := hy.mem k
    rw [← h, ← hx.range] at hp
    obtain ⟨_, ⟨i, rfl⟩, e⟩ := hp
    exact ⟨i, hy.inj ((hj i).trans e)⟩
  let e : Ctx.Iso (val x) (val y) := ⟨Equiv.ofBijective j ⟨inj, surj⟩, fun i => by
    change (y.lab (j i)).1 = _
    rw [hj, Move.color]⟩
  exact ⟨_, e, rfl, hj⟩

private theorem impl_refl (x : Diagram κ) :
    Implements F x x 1 (.refl _) :=
  ⟨.refl _, (Ctx.Iso.coh_refl ..).symm, fun _ => rfl⟩

private theorem impl_assoc (x y z : Diagram κ) :
    Implements F ((x.pair y).pair z) (x.pair (y.pair z)) 1
      (tAssoc ((val x).eval F) ((val y).eval F) ((val z).eval F)) :=
  ⟨.assoc (val x) (val y) (val z), (Ctx.Iso.coh_assoc ..).symm,
    by rintro ((_ | _) | _) <;> rfl⟩

private theorem impl_braid (x y : Diagram κ) :
    Implements F (x.pair y) (y.pair x) 1
      (tBraid ((val x).eval F) ((val y).eval F)) :=
  ⟨.braid (val x) (val y), (Ctx.Iso.coh_braid ..).symm, by rintro (_|_) <;> rfl⟩

private theorem impl_left (x : Diagram κ) :
    Implements F (Diagram.one.pair x) x 1 (tLUnit _) :=
  ⟨.lunit (val x), (Ctx.Iso.coh_lunit ..).symm, by rintro (_ | _) <;> first | rfl | contradiction⟩

private theorem impl_right (x : Diagram κ) :
    Implements F (x.pair .one) x 1 (tRUnit _) :=
  ⟨.runit (val x), (Ctx.Iso.coh_runit ..).symm, by rintro (_ | _) <;> first | rfl | contradiction⟩

section

variable {F} {m n : Move κ} {f : IsoA ((val x).eval F) ((val y).eval F)}

private theorem Implements.trans {g} (hf : Implements F x y m f) (hg : Implements F y z n g) :
    Implements F x z (n * m) (f.trans g) := by
  obtain ⟨e, rfl, he⟩ := hf
  obtain ⟨d, rfl, hd⟩ := hg
  exact ⟨e.trans d, (Ctx.Iso.coh_trans ..).symm,
    fun i => (hd _).trans (congrArg n (he i))⟩

private theorem Implements.tensor {g} (hf : Implements F x y m f) (hg : Implements F w z m g) :
    Implements F (x.pair w) (y.pair z) m (f.tensor g) := by
  obtain ⟨e, rfl, he⟩ := hf
  obtain ⟨d, rfl, hd⟩ := hg
  refine ⟨e.pair d, (Ctx.Iso.coh_pair ..).symm, ?_⟩
  rintro (i | j)
  · exact he i
  · exact hd j

private theorem Implements.eq {g} (hf : Implements F x y m f) (hg : Implements F x y m g)
    (hy : Lists s y) : f = g := by
  obtain ⟨e, rfl, he⟩ := hf
  obtain ⟨d, rfl, hd⟩ := hg
  obtain rfl : e = d := Ctx.Iso.ext (fun i => hy.inj ((he i).trans (hd i).symm))
  rfl

private theorem Implements.congr (hf : Implements F x y m f) (hx : Lists r x) (h : EqOn m n r) :
    Implements F x y n f := by
  obtain ⟨e, rfl, he⟩ := hf
  exact ⟨e, rfl, fun i => (he i).trans (h (hx.mem i))⟩

end

private theorem impl_change (hx : Lists r x) (hy : Lists r y) :
    ∃ f, Implements F x y 1 f :=
  implements_exists F 1 hx hy (image_id _)

private theorem packed :
    ∃ K : PackOn (book κ) N, ∀ v, Nonempty (IsoA (K.bat (single v)) (F v.1)) := by
  let loc : (book κ).Chart → Set (Slot κ) := (book κ).loc
  choose d hd using fun i => exists_lists (r := loc i) ((book κ).tiny i)
  have hc {i j k} (h : (book κ).Split i j k) : Lists (loc k) ((d i).pair (d j)) :=
    (show loc i ∪ loc j = loc k from h.union) ▸ (hd i).pair (hd j) h.disjoint
  have hem : Lists (loc (book κ).empty) .one := by
    rw [show loc (book κ).empty = ∅ from (book κ).loc_empty]
    exact lists_empty
  obtain ⟨u, hu⟩ := impl_change F hem (hd _)
  choose a ha using fun (m : Move κ) (i j) (h : (book κ).Sends m i j) =>
    implements_exists F m (hd i) (hd j) h
  choose b hb using fun i j k (h : (book κ).Split i j k) =>
    impl_change F (hc h) (hd k)
  refine ⟨{
    bat := fun i => (d i).val.eval F
    ren := fun {m i j} => a m i j
    join := fun {i j k} => b i j k
    unit := u
    ren_one := fun i =>
      congrArg IsoA.hom ((ha _ _ _ _).eq (impl_refl F (d i)) (hd i))
    ren_seq := fun h h' =>
      congrArg IsoA.hom (((ha _ _ _ h).trans (ha _ _ _ h')).eq (ha _ _ _ _) (hd _))
    ren_agree := fun hm hn h =>
      ((ha _ _ _ hm).congr (hd _) ((agree_iff ..).mp h)).eq (ha _ _ _ hn) (hd _)
    join_ren := fun h hi hj hk => congrArg IsoA.hom (
      ((hb _ _ _ h).trans (ha _ _ _ hk)).eq
        (((ha _ _ _ hi).tensor (ha _ _ _ hj)).trans (hb _ _ _ _)) (hd _))
    join_assoc := fun h hl h' hr => congrArg IsoA.hom (
      (((hb _ _ _ h).tensor (impl_refl F _)).trans (hb _ _ _ hl)).eq
        ((impl_assoc F _ _ _).trans
          (((impl_refl F _).tensor (hb _ _ _ h')).trans (hb _ _ _ hr))) (hd _))
    join_unit_left := fun i => congrArg IsoA.hom (
      ((hu.tensor (impl_refl F (d i))).trans (hb _ _ _ ((book κ).split_left i))).eq
        (impl_left F _) (hd i))
    join_unit_right := fun i => congrArg IsoA.hom (
      (((impl_refl F (d i)).tensor hu).trans (hb _ _ _ ((book κ).split_right i))).eq
        (impl_right F _) (hd i))
    join_braid := fun h => congrArg IsoA.hom (
      ((impl_braid F _ _).trans (hb _ _ _ h.symm)).eq (hb _ _ _ h) (hd _))
  }, fun v => ?_⟩
  have leaf : Lists (loc (single v)) (.leaf v) := by
    rw [show loc (single v) = {v} from Finset.coe_singleton _]
    exact lists_leaf v
  obtain ⟨e, -⟩ := impl_change F (hd _) leaf
  exact ⟨e⟩

/-- Packing theorem. -/
public theorem kit : Kit where
  exists_pack := packed

end OAI.NumberTheory.Langlands.Slots
