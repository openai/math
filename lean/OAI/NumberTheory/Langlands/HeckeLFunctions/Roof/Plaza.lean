module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.WireSquare.ModelTI

/-!
# A common category by intersecting wire systems

This will be used on rational categories for different axes, in a
common generic ambient. We also prove the intersection description for
subobjects and arrows throughout the category, not just on wires.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open WireSys
open scoped Ac

/-- Tensor category over wires, of the kind considered here. E.g.
the rational category for any one axis, or a generic model. -/
structure Hall (N : Ac.{0}) [Tensor N] where
  C : Ac.{0}
  [abel : Abel C]
  [tensor : Tensor C]
  [measured : Measured C]
  [tensorMeasured : TensorMeasured C]
  wire : TFun N C

attribute [instance] Hall.abel Hall.tensor Hall.measured Hall.tensorMeasured

variable {N : Ac.{0}} [Tensor N]
  {I : Type} {H : I → Hall N} {G : Hall N}

/-- The interchange of two wire squares, agree by TI compatibly with wires. -/
structure Compare {A B : Ac.{0}} [Abel A] [Tensor A] [Measured A]
    [Abel B] [Tensor B] [Measured B]
    {a : TFun N A} {b : TFun N B} (f g : WireSquare a b) where
  iso : TI f.emb g.emb
  ok X : (iso.app (a X)).hom ≫ₐ (g.iso.app X).hom = (f.iso.app X).hom

/-- A common category. Read `bottom` as the embedding to the generic,
`toSide i` as the realization on side i. -/
structure Plaza (j : ∀ i, WireSquare (H i).wire G.wire) extends Hall N where
  bottom : WireSquare wire G.wire
  toSide (i : I) : WireSquare wire (H i).wire
  compare i : Compare ((toSide i).seq (j i)) bottom
  range : bottom.cut.range = ⨅ i, (j i).cut.range
  dense : wire.SubquotDense

private theorem aligned {N A B : Ac.{0}} [Tensor N] [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    [Abel B] [Tensor B] [Measured B] [TensorMeasured B]
    {a : TFun N A} {b : TFun N B} (f g : WireSquare a b)
    (d : a.SubquotDense) (h : f.cut = g.cut) :
    Nonempty (Compare f g) := by
  obtain ⟨i,k⟩ := WireSquare.exists_ti d h
  exact ⟨i,k⟩

theorem plaza_nonempty [HasWireExtensions.{0}] [HasWireRealizations.{0}]
    (j : ∀ i, WireSquare (H i).wire G.wire) : Nonempty (Plaza j) := by
  let U := ⨅ i, (j i).cut.range
  obtain ⟨m⟩ : Nonempty U.sys.Model := inferInstance
  obtain ⟨f, hf⟩ := m.lift U.incl
  have r : f.cut.range = U := by
    apply le_antisymm
    · apply Emb.range_le_iff.mpr
      intro X p
      obtain ⟨x,rfl⟩ := m.surjective p
      rw [← Emb.comp_app, hf]
      exact U.incl_mem x
    · nth_rw 1 [← Emb.range_incl U, ← hf]
      exact Emb.range_comp_le ..
  have build (i) : ∃ g : WireSquare m.wire (H i).wire, (g.seq (j i)).cut = f.cut := by
    have ri : f.cut.range ≤ (j i).cut.range := r.le.trans (iInf_le _ i)
    obtain ⟨g,hg⟩ := WireSquare.exists_cut m.dense (f.cut.liftThrough _ ri)
    exact ⟨g, by rw [WireSquare.seq_cut, hg, Emb.comp_liftThrough]⟩
  choose g hg using build
  exact ⟨⟨⟨_, m.wire⟩, f, g,
   fun i => (aligned _ _ m.dense (hg i)).some, r, m.dense⟩⟩

namespace Plaza

variable {j : ∀ i, WireSquare (H i).wire G.wire}
    (P : Plaza j)

/-- Cut criterion at wires. -/
theorem wire_iff {X} (p : Sb (G.wire X)) :
    (∃ q, P.bottom.cut q = p) ↔ ∀ i, ∃ q, (j i).cut q = p := by
  rw [← Emb.mem_range, P.range, Sub.mem_iInf]
  rfl

/-- Square turned sideways: the common category serves now as wires.
So a convenient embedding `(P.side i).cut` here acts on all
subobjects from that side (on objects in P). -/
def side (i : I) : WireSquare (P.toSide i).emb P.bottom.emb where
  emb := (j i).emb
  iso := (P.compare i).iso
  scales := (j i).scales

private theorem lift_wire {X} (p : Sb (P.bottom.emb (P.wire X)))
    (h : ∀ i, (P.side i).cut.range.mem p) :
    ∃ q, P.bottom.emb.sub q = p := by
  obtain ⟨q,hq⟩ := (P.wire_iff ((P.bottom.iso.app X).hom.push p)).mpr (by
    intro i
    obtain ⟨r, hr⟩ := h i
    use ((P.toSide i).iso.app X).hom.push r
    rw [WireSquare.cut_apply, (j i).scales.exact.sub_push, ← Mor.seq_push, ← hr,
      WireSquare.cut_apply, ← Mor.seq_push]
    unfold side
    exact congrArg (fun x => Mor.push x ((j i).emb.sub r)) ((P.compare i).ok X).symm)
  refine ⟨q, ?_⟩
  exact (P.bottom.iso.app X).hom_monic.push_injective hq

/-- Cut criterion at all objects. -/
theorem sub_iff {X} (p : Sb (P.bottom.emb X)) :
    (∃ q, P.bottom.emb.sub q = p) ↔ ∀ i, ∃ r, (P.side i).cut r = p := by
  constructor
  · rintro ⟨q,rfl⟩ i
    use (P.toSide i).emb.sub q
    rw [WireSquare.cut_apply, ← (P.toSide i).scales.exact.seq_sub]
    exact (P.side i).iso.push_sub q
  · intro hp
    obtain ⟨W, _, a, b, m, e⟩ := P.dense X
    obtain ⟨q,hq⟩ := P.lift_wire ((P.bottom.emb.map a).push ((P.bottom.emb.map b).pull p))
      (fun i => (P.side i).cut.range.map a ((P.side i).cut.range.pre b (hp i)))
    use b.push (a.pull q)
    have h := P.bottom.scales.exact
    rw [h.sub_push, h.sub_pull, hq, (h.map_monic m).pull_push, (h.map_epic e).push_pull]

end Plaza

/-- Comparison of arrows by graphs. -/
theorem graph {A B : Ac.{0}}
    [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    [Abel B] [Tensor B] [Measured B] [TensorMeasured B]
    {a : TFun N A} {b : TFun N B} (s : WireSquare a b)
    {X Y} (f : Mor (a X) (a Y)) (g : Mor (b X) (b Y))
    (h : (s.iso.app X).hom ≫ₐ g = s.emb.map f ≫ₐ (s.iso.app Y).hom) :
    s.cut (a.graphSb f) = b.graphSb g := by
  have k : s.emb.sub (a.graphSb f) =
      (a.seq s.emb).graphSb (s.emb.map f) := by
    rw [AF.graphSb_as_ker, AF.graphSb_as_ker, s.scales.exact.sub_ker, AF.map_sub, AF.map_seq]
    rfl
  rw [WireSquare.cut_apply,k]
  exact s.iso.hom.graphSb_eq _ _ (s.iso.app X).hom_epic h

namespace Plaza
variable {j : ∀ i, WireSquare (H i).wire G.wire} (P : Plaza j)

/-- Arrow criterion at all objects. -/
theorem arrow_iff {X Y} (g : Mor (P.bottom.emb X) (P.bottom.emb Y)) :
    (∃ f, P.bottom.emb.map f = g) ↔ ∀ i,
      ∃ t : Mor ((P.toSide i).emb X) ((P.toSide i).emb Y),
        ((P.compare i).iso.app X).hom ≫ₐ g = (j i).emb.map t ≫ₐ ((P.compare i).iso.app Y).hom := by
  constructor
  · rintro ⟨f,rfl⟩ i
    exact ⟨(P.toSide i).emb.map f, ((P.compare i).iso.natural f).symm⟩
  · intro h
    obtain ⟨q,hq⟩ := (P.sub_iff (P.bottom.emb.graphSb g)).mpr (by
      intro i
      obtain ⟨t,ht⟩ := h i
      exact ⟨_,graph (P.side i) t g ht⟩)
    exact (P.bottom.scales.faithful zero_lt_one).exists_of_sub_graph g q hq

end Plaza
section
variable {A B : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    [Abel B] [Tensor B] [Measured B] [TensorMeasured B]
    {a : TFun N A} {b : TFun N B} {f g : WireSquare a b}

theorem Compare.eq_cut (i : Compare f g) : f.cut = g.cut := by
  ext X p
  rw [WireSquare.cut_apply, WireSquare.cut_apply, ← i.ok, Mor.seq_push, i.iso.push_sub]

end

/-- A compatible family of squares to the sides yields a common square,
assuming density at source. -/
theorem Plaza.lift [HasWireExtensions.{0}]
    {j : ∀ i, WireSquare (H i).wire G.wire} (P : Plaza j)
    {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    {a : TFun N A} (d : a.SubquotDense)
    (f : ∀ i, WireSquare a (H i).wire) (e : a.wireSys.Emb G.wire.wireSys)
    (h : ∀ i, (j i).cut.comp (f i).cut = e) :
    ∃ g : WireSquare a P.wire,
      (g.seq P.bottom).cut = e ∧ ∀ i, Nonempty (Compare (g.seq (P.toSide i)) (f i)) := by
  have incl : e.range ≤ P.bottom.cut.range := by
    rw [P.range]
    exact le_iInf fun i => (h i) ▸ Emb.range_comp_le ..
  obtain ⟨g,hg⟩ := WireSquare.exists_cut d (e.liftThrough _ incl)

  have e' : P.bottom.cut.comp g.cut = e := by rw [hg, Emb.comp_liftThrough]
  refine ⟨g, by rwa [WireSquare.seq_cut], fun i => aligned _ _ d ?_⟩
  apply ((j i).cut.comp_inj_right).mp
  rw [h, WireSquare.seq_cut, ← Emb.comp_assoc, ← WireSquare.seq_cut, (P.compare i).eq_cut, e']


/-- PP in one block: projected solutions to linear equations.
If arrows intertwine the action (say a commutative algebra of
operators is used in the equations) then the cut is stable.
Use with `Sq.Carries.exists_square` for the induced arrow when
the two endpoints of an interval are stable. -/
theorem pp_stable {A : Ac} [Abel A] {U V W : A} {f : Mor U V} {p : Mor U W}
    {u : Mor U U} {v : Mor V V} {w : Mor W W}
    (h : u ≫ₐ f = f ≫ₐ v) (k : u ≫ₐ p = p ≫ₐ w) :
    w.push (p.push f.ker) ≤ p.push f.ker := by
  rw [← Mor.seq_push, ← k, Mor.seq_push]
  apply p.push_mono
  have : f.push (u.push f.ker) ≤ ⊥ := by
    rw [← Mor.seq_push, h, Mor.seq_push, Mor.push_ker, Mor.push_bot]
  simpa only [Mor.push_le_iff, Mor.pull_bot] using this

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
