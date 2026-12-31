module

public import OAI.NumberTheory.Langlands.AG.Space.External
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Riding
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Draft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.DimensionExtension

/-! # Dimension control for topping and composing cabins -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Space k}

namespace Lintel.Draft

variable [ChartDimAPI k]

lemma full (h : PerfectQP X) {d : ℤ} (dim : DimLE X d) {U : Set X.Pt}
    (op : IsOpen U) (dense : Dense U) : Draft X d U :=
  ⟨h, dim, op, fun _ hx =>
    (range_ptMap_onSet U).le ((h.openImm (openImm_onSet op)).charted.hits_dense h.charted
      (by rwa [DenseRange, range_ptMap_onSet]) dim hx)⟩

lemma bounds (x : PerfectQP X) (y : PerfectQP Y) (z : (X ×ₛ Y).Pt) :
    dimCl z ≤ dimCl (ptMap prod.fst z) + dimCl (ptMap prod.snd z) := by
  have := x.qcSepScheme
  let f := prod.fst (X := X) (Y := Y)
  let p := ptMap f z
  obtain ⟨w, e⟩ := fiber.exists_pt f p z rfl
  have s := (prod.isPullback X Y).flip
  have s' : IsPullback prod.snd f (toPt Y ≫ (ptIso k).hom) (toPt X ≫ (ptIso k).hom) :=
    isPullback_of_app rfl (fun {_ _ _} h h' => Prod.ext h' h)
      fun _ y x _ => ⟨(x, y), rfl, rfl⟩
  have d := LocallyFiniteExpansion.dimCl_formula (f := f) (y.locallyFiniteExpansion.base s)
    (x.prod y).locallyFiniteExpansion x.locallyFiniteExpansion p w
  rw [e] at d
  have l := (y.locallyFiniteExpansion.toBase.extension (Field.toIsField _)
    (Field.toIsField _) ((fiber.isPullback f p).paste_horiz s') w).1
  rw [ptMap_comp, e] at l
  exact d.le.trans (add_le_add le_rfl l)

lemma pair {U : Set X.Pt} {V : Set Y.Pt} {m n : ℕ}
    (x : Draft X m U) (y : Draft Y n V) :
    Draft (X ×ₛ Y) (m+n) (ptMap prod.fst ⁻¹' U ∩ ptMap prod.snd ⁻¹' V) := by
  have dx (z) : dimCl z ≤ (m : ℕ∞) :=
    WithBot.coe_le_coe.mp ((dimCl_le_dim z).trans x.dim)
  have dy (z) : dimCl z ≤ (n : ℕ∞) :=
    WithBot.coe_le_coe.mp ((dimCl_le_dim z).trans y.dim)
  rw [← Nat.cast_add]
  refine ⟨x.pqp.prod y.pqp, ?_, (x.op.preimage (continuous_ptMap _)).inter
    (y.op.preimage (continuous_ptMap _)), ?_⟩
  · refine dim_le_iff.mpr fun z => WithBot.coe_le_coe.mpr (show dimCl z ≤ (↑(m+n) : ℕ∞) by
      rw [Nat.cast_add]
      exact (bounds x.pqp y.pqp z).trans (add_le_add (dx _) (dy _)))
  · intro z dz
    have d := bounds x.pqp y.pqp z
    rw [(hasDim_natCast ..).mp dz, Nat.cast_add] at d
    exact ⟨x.hit _ ((hasDim_natCast ..).mpr ((dx _).antisymm
      ((ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp
        (d.trans (add_le_add le_rfl (dy _)))))),
      y.hit _ ((hasDim_natCast ..).mpr ((dy _).antisymm
      ((ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
        (d.trans (add_le_add (dx _) le_rfl)))))⟩

end Lintel.Draft

namespace Canteen.Cabin
open Lintel

variable [ChowBM k] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ChartChowAPI k]
  {U V : Set Y.Pt} {f : X ⟶ Y} {x : CH X} {y : CH Y} {d : ℤ}

omit [Biv (Space k)] [ChartChow k] [ChartChowAPI k] in
lemma narrow (h : Cabin U d y f x) (b : Lintel.Draft Y d V) (s : V ⊆ U) :
    Cabin V d y f x := by
  refine ⟨b, ⟨h.draft.pqp, h.draft.dim, b.op.preimage (continuous_ptMap _), ?_⟩,
    h.proper, h.iso.mono s, h.grade, h.send⟩
  intro p dp
  obtain ⟨Z, i, w⟩ := Both.mk_open h.iso h.base.op
  obtain ⟨q, rfl⟩ := w.range_left.ge (h.draft.hit p dp)
  have z := (b.pqp.openImm w.right).charted
  rw [Set.mem_preimage, ← ptMap_comp]
  exact b.hit _ ((z.hasDim_etale b.pqp.charted w.right.etale q).mpr
    ((z.hasDim_etale h.draft.pqp.charted w.left.etale q).mp dp))

lemma trans {g : Y ⟶ Z} {z : CH Z} {W : Set Z.Pt} (h : Cabin U d y f x)
    (h' : Cabin W d z g y) (s : ptMap g ⁻¹' W ⊆ U) :
    Cabin W d z (f ≫ g) x := by
  have := h.draft.pqp.good
  have := h.base.pqp.good
  have := h'.base.pqp.good
  have t := h.narrow h'.draft s
  refine ⟨h'.base, ?_, h.proper.comp h'.proper, t.iso.comp h'.iso, h.grade, ?_⟩
  · rw [ptMap_comp', Set.preimage_comp]
    exact t.draft
  · rw [BMLaws.push_comp (h.proper.bproper_of_target h.base.pqp)
      (h'.proper.bproper_of_target h'.base.pqp), h.send, h'.send]

end Canteen.Cabin
namespace Canteen.Sea
/-! ## Box-cycle formulas -/

variable [ChowBM k] [Biv (Space k)]

abbrev sq (f : Z ⟶ X) (Y : Space k) :
    IsPullback (prod.map f (𝟙 Y)) prod.fst prod.fst f :=
  (prod.map_fst_pb f Y).flip

@[expose] def crate (x : AbsOp X) (y : AbsOp Y) : AbsOp (X ×ₛ Y) :=
  boxOp (prod.isPullback ..) x y

variable [Good (pt k)]

@[expose] def sea (x : AbsOp X) := x.eval (ptClass k)

variable [Good X] [Good Y] (x : AbsOp X) (y : AbsOp Y)

omit [Good X] [Good Y] in
lemma depth [ChowPointAPI k] {a b : ℤ} (h : x.HasDegree (-a)) (g : y.HasDegree (-b)) :
    sea (crate x y) ∈ grade (X ×ₛ Y) (a+b) := by
  have d : (crate x y).HasDegree (-a + -b) :=
    h.thenAs (g.base (prod.isPullback ..).flip) _
  simpa [sea, add_comm] using d.eval (pt_duality k).degree

variable [Orientation k] [FlatBasic k] [ChartChow k] [Slick k]

omit [FlatBasic k] in
lemma climb (f : Z ⟶ X) (hf : BRep f) :
    sea (x.chain (flatOp f)) = etPull f (sea x) := by
  rw [sea, Op.chain, Op.thenAs_eval _ _ _ hf, Slick.et_flat, sea]

lemma left {f : Z ⟶ X} {d} (hf : BFlat f d) :
    sea (crate (x.chain (flatOp f)) y) = etPull (prod.map f (𝟙 Y)) (sea (crate x y)) := by
  have s := prod.isPullback X Y
  have := ((BRep.of_good _).base s.flip).source
  rw [crate, boxOp_left (h := prod.map f (𝟙 Y)) s (prod.isPullback Z Y) _ _
    (.of_good _) (.of_good _)
    _ hf.rep rfl rfl, flatOp_base hf, climb _ _ (hf.rep.base (prod.map_fst_pb ..))]
  rfl

lemma right {f : Z ⟶ Y} {d} (hf : BFlat f d) :
    sea (crate x (y.chain (flatOp f))) = etPull (prod.map (𝟙 X) f) (sea (crate x y)) := by
  have s := prod.isPullback X Y
  have := ((BRep.of_good _).base s.flip).source
  have := hf.rep.source
  rw [crate, ← boxOp_flip _ _ _ (.of_good _) (.of_good _),
    boxOp_left (h := prod.map (𝟙 X) f) s.flip (prod.isPullback X Z).flip _ _
    (.of_good _) (.of_good _)
    _ hf.rep rfl rfl, boxOp_flip _ _ _ (.of_good _) (.of_good _),
    flatOp_base hf, climb _ _ (hf.rep.base (prod.map_snd_pb ..))]
  rfl

variable {T V : Space k}
    {g : T ⟶ X} {j : T ⟶ X ×ₛ Y} (e : j ≫ prod.fst = g)

/-- Relative op via the second-coordinate absolute op followed by localization. -/
@[expose] def relay : Op g :=
  (y.base (prod.isPullback X Y).flip).thenAs (flatOp j) e

omit [FlatBasic k] in
lemma pass (hj : BRep j) :
    (relay y e).eval (sea x) = etPull j (sea (crate x y)) := by
  have p := (BRep.of_good _).base (prod.isPullback X Y).flip
  have := p.source
  rw [relay, Op.thenAs_eval _ _ _ hj, Slick.et_flat]
  unfold sea crate boxOp Op.chain
  rw [Op.thenAs_eval _ _ _ p]

omit [Good X] in
lemma pass_act [Good Z] (z : AbsOp Z)
    {f : Z ⟶ X} {u : V ⟶ T} {k' : V ⟶ Z ×ₛ Y}
    (r : IsPullback u k' j (prod.map f (𝟙 Y)))
    {g' : V ⟶ Z} (s : IsPullback u g' g f)
    (w : k' ≫ prod.fst = g') {d} (hj : BFlat j d) :
    (relay y e).act s (sea z) = etPull k' (sea (crate z y)) := by
  have p := prod.isPullback X Y
  rw [← pass _ _ w (hj.rep.base r), ← Op.base_eval, relay, relay,
    Op.thenAs_base _ _ ((BRep.of_good _).base p.flip) hj.rep (sq f Y) r w,
    flatOp_base hj, Op.base_base]
  rfl

end Canteen.Sea
end OAI.NumberTheory.Langlands.LatticeModifications
