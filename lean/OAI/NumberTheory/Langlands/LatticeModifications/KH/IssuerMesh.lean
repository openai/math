module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.MeshLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Down
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Specialized mesh

Mesh bills at actual issuers. The specializations of rectangles are
exact (not just a containment), using their flatness. Dyes transform
mesh to rectangle, and peg ranges are given by specialized dyes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] (S : WireSys K) {X Y : K}

-- As in ../Fabric/CylMul.
private lemma shuffle (A B C : K) (p : S.pred X) :
    S.map (tInterchange X A B C).hom (S.ten.cyl _ (S.ten.cyl _ p)) =
      S.ten.cyl _ (S.ten.cyl _ p) := by
  let i := ((tAssoc A B C).symm.trans <|
    ((tBraid ..).tensor (.refl C)).trans (tAssoc ..))
  change S.map ((tAssoc ..).hom ≫ₐ X ◁ₐ i.hom ≫ₐ (tAssoc ..).inv) _ = _
  rw [S.map_seq, S.ten.cyl_assoc, S.map_seq, S.ten.cyl_iso, ← S.ten.cyl_assoc,
    ← S.map_seq, IsoA.hom_inv, S.map_aid]


private lemma shuffle_right (A X B : K) (q : S.pred Y) :
    S.map (tInterchange X A Y B).hom (S.ten.lcyl _ (S.ten.cyl _ q)) =
      S.ten.cyl _ (S.ten.lcyl _ q) := by
  unfold TensorPP.lcyl
  rw [← S.map_seq, ← tInterchange_braid, S.map_seq, shuffle,
    ← wr_seq_wl, S.map_seq, ← S.ten.cyl_map, S.ten.cyl_iso]

private lemma shuffle_rect (A B : K) (p : S.pred X) (q : S.pred Y) :
    S.map (tInterchange X A Y B).hom (S.ten.rect (S.ten.cyl _ p) (S.ten.cyl _ q)) =
      S.ten.cyl _ (S.ten.rect p q) := by
  unfold TensorPP.rect
  rw [S.map_hom_inf,shuffle,shuffle_right,S.ten.cyl_inf]

end

variable [GenericKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {a b w : Sigils}

section

variable (o : Outpost B) {g : Foundry B S}

lemma knit_eq (p : o.Cuts S a) (q : o.Cuts S b) :
    knit o _ _ w p q = o.sys.map ((B.lib S).mul a b w)
      (o.sys.ten.cyl _ p ⊔ o.sys.ten.lcyl _ q) := by
  erw [o.sys.map_sup, ← o.sys.ten.rect_top, ← o.sys.ten.top_rect,
    pair_loom, pair_loom, knit, mesh, Mor.push_sup]

  rfl

lemma dye_knit (ok : g.Ready) (p : o.Cuts S a) (q : o.Cuts S b) (cat : CatWords a b w) :
    o.sys.op.map (g.lib.mul a b w) (o.sys.op.ten.rect (g.dye a p) (g.dye b q)) ≤
      g.dye w (knit o _ _ w p q) := by
  have op : o.sys.toOp _ (knit o _ _ w p q) =
      o.sys.op.map ((B.lib S).op.mul a b w)
        (o.sys.op.ten.rect (o.sys.toOp _ p) (o.sys.toOp _ q)) := by
    erw [knit_eq,← WireSys.toOp_cores,(ok.library w).op_mul cat (by rfl),← WireSys.toOp_pre]
    exact congrArg _ (o.sys.map_hom ((ok.library w).mul_iso cat (by rfl)).iso _)
  unfold Foundry.lib Foundry.dye Book.tensor
  erw [o.sys.op.map_seq, shuffle_rect, op]
  exact o.sys.op.ten.map_cyl_le ..

end


section
omit [GenericKit]
variable {K : Ac.{0}} [Tensor K] {S T : WireSys K} {X Y : K}

/-- Rectangular exactness of a spec. -/
def ChecksRect (g : S.Spec T) :=
  ∀ {X Y : K} (p : S.pred X) (q : S.pred Y),
    g.sp (S.ten.rect p q) = T.ten.rect (g.sp p) (g.sp q)

lemma ChecksRect.emb {U : WireSys K} (e : T.Emb U) {g : S.Spec T} (h : ChecksRect g) :
    ChecksRect (e.spec.comp g) := by
  intro X Y p q
  rw [WireSys.Spec.comp_sp,h]
  exact e.app_rect ..

lemma ChecksRect.of_flat (g : S.Spec T) [S.Independent]
    (h : ∀ {X} (p : S.pred X), T.Flat (g.sp p)) :
    ChecksRect g := by
  intro X Y p q
  apply eq_of_le_of_rk_ge
  · refine le_inf ?_ ?_
    · rw [← g.sp_cyl]
      exact g.toSpMap.mono inf_le_left
    · apply (g.toSpMap.mono (S.ten.rect_le_lcyl ..)).trans
      rw [TensorPP.lcyl, g.toSpMap.sp_map_iso, g.sp_cyl]
      exact le_rfl
  · rw [g.rk_sp, S.rk_rect, h p, g.rk_sp, g.rk_sp]

lemma dualFlat (p : S.pred X) (h : S.Flat p) : S.op.Flat (S.toOp _ p) :=
  fun {Y} q => sub_eq_zero.mp ((S.rk_rect_toOp_sub (Y := Y.unop) p q).trans
    (sub_eq_zero.mpr (h q)))

end


section
variable [Wires.ExtensionKit.{0,0}] [QLinear B.N] {d : Podium B}

lemma issuer_rect (t : Issuer d) (v : Size) : ChecksRect (t.tailor.special v) := by
  have : t.sys.Independent := t.bullet.independent
  intro _ _ p q
  exact ChecksRect.emb (d.turn v) (ChecksRect.of_flat (t.issue v.property).op
    fun {X} p => dualFlat _ (t.flat v.property (X := X.unop) p)) p q

end

section
variable {K C : Ac.{0}} [Tensor K] [Tensor C] (S : WireSys C)
    (H : TFun K C) {X Y Z : K}
omit [GenericKit] in
lemma range_rect_invoice (a : Mor (H X) (H X)) (b : Mor (H Y) (H Y))
    (m : Mor (X ⊗ₒ Y) Z) :
    S.map ((a ⊗ₐ b) ≫ₐ (H.mul _ _).hom ≫ₐ H.map m) ⊤ ≤
      (S.pull H).map m ((S.pull H).ten.rect (S.map a ⊤) (S.map b ⊤)) := by
  rw [S.map_seq, S.map_seq, WireSys.pull_rect]
  refine S.map_mono _ (S.map_mono _ ?_)
  simpa using S.ten.map_rect_le a b ⊤ ⊤

end


section
variable {o : Outpost B} {g : Foundry B S} {s : g.Shop} (x : Tailor o.sys)
    (v : x.a.View) (r : B.Opals S o.sys) (c d : ℚ)

/-- Knit two horizontal pegs at the ambient currency. -/
def tapPair (g : Foundry B S) (a b w : Sigils) :=
  (r.peg g x c a ⊗ₐ r.peg g x d b) ≫ₐ (x.wire.mul _ _).hom ≫ₐ
    x.wire.map (g.lib.mul a b w)

lemma tapPair_le (e : Capital x s) (checked : ChecksRect (x.special v))
    (cat : CatWords a b w) :
    ((x.a.eye v).eval.map (tapPair x r c d g a b w)).range ≤ voucher x v g w
      (knit o a b w (r.gem c a) (r.gem d b)) := by
  have coat (c a) :
      (x.a.port v).sys.map (r.peg g x c a) ⊤ =
        (x.special v).sp (g.dye a (r.gem c a)) := by
    change ((x.a.eye v).eval.map _).push ⊤ = _
    rw [Mor.push_top]
    exact r.peg_range e.official e.conductive e.staffed _ _ _
  rw [← Mor.push_top]
  apply (range_rect_invoice (x.a.port v).sys x.wire (r.peg g x c a) (r.peg g x d b)
    (g.lib.mul a b w)).trans
  rw [coat,coat]
  have step := (x.special v).inc _
    (dye_knit o e.ready (r.gem c a) (r.gem d b) cat)
  rw [checked] at step
  exact step
end
end OAI.NumberTheory.Langlands.LatticeModifications.KH

