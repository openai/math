module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tied
public import OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp.Coach
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TrailMap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Lace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.KinMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Lacing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r s : Reed A) (c : Backdrop T) {X : B.R.N}

open OrderDual Arith

variable [r.Valid]

theorem switch {p : Profile T.K} {x : r.Pan X} (hx : r.Fits p x) (Y : B.R.N) :
    r.M.panIso (tBraid X Y) (r.M.tenPan x ⊤) = r.M.tenPan ⊤ x := by
  obtain ⟨w,hw⟩ := exists_gt p.mass
  lift w to NNReal using p.mass_nonneg.trans hw.le
  apply dist_eq_zero.mp
  rw [← r.dist_stamp hw.le ((hx.cyl Y).iso _) (hx.lcyl Y),
    r.stamp_iso _ _ (hx.woven.cyl Y), r.stamp_cyl _ hx.woven, r.stamp_lcyl _ _ hx.woven]
  exact dist_self _

variable {r s c} {p : Profile c.sky.G} {G : (duo T).Sub}
variable {S : Static} (b : MountOp S B.R) {i j : Alphabet}

abbrev lhs (r : Reed A) (j : Alphabet) (x : r.Pan (b.spark i)) :=
  r.M.panIso (b.joiner i j) (r.M.tenPan x ⊤)

abbrev rhs (r : Reed A) (j : Alphabet) (x : r.Pan (b.spark i)) :=
  r.M.panIso (b.joiner j i) (r.M.tenPan ⊤ x)

omit [House T] [Loft A] in
theorem lace_gate (g : i.Gate j) {w : ℝ} (u : (c.seat A).Ecut (b.r.tile i) w) :
    (c.seat A).laceAt b g.port w u =
      (c.seat A).isoCut _ _ (B.R.nGen.iso (b.name g)) w u := by
  rw [Seat.laceAt, Regs.weave_gate]; rfl

variable {x : r.Pan (b.spark i)} {y : s.Pan (b.spark i)}
  {u v : Script c A (b.spark i)}

namespace Trail

theorem gate (h : r.Trail c p x u) (g : i.Gate j) :
    r.Trail c p (r.M.panIso (b.name g) x) ((c.seat A).lace b g.port u) := by
  convert h.iso (b.name g) using 1
  funext w
  exact lace_gate b g _

theorem left (h : r.Trail c p x u) (j : Alphabet) :
    r.Trail c p (r.lhs b j x) ((c.seat A).lace b (.left i j) u) := by
  convert (h.cyl (b.spark j)).iso (b.joiner i j) using 1
  funext w
  rw [Seat.lace,Regs.weave_left,Sb.tensor_top]
  rfl

theorem right (h : r.Trail c p x u) (j : Alphabet) :
    r.Trail c p (r.rhs b j x) ((c.seat A).lace b (.right j i) u) := by
  rw [rhs, ← switch r h.fits]
  convert ((h.cyl (b.spark j)).iso (tBraid ..)).iso (b.joiner j i) using 1
  funext w
  rw [Seat.lace,Regs.weave_right,Sb.tensor_top]
  have k : (tBraid (b.r.row i).obj.gen (b.r.row j).obj.gen).hom =
      (B.R.nGen.iso (tBraid (b.spark i) (b.spark j))).hom :=
    (Bundle.map_tBraid_hom (b.r.tile i) (b.r.tile j)).symm
  rw [k]; rfl

end Trail

variable [s.Valid]

theorem Knot.lace (p' : Port i j) (h : r.Knot s c G p u v) :
    r.Knot (X := b.spark j) s c G p ((c.seat A).lace b p' u) ((c.seat A).lace b p' v) := by
  obtain ⟨k,g,rfl⟩ := p'.exists_gate
  rw [Seat.lace_trans,Seat.lace_trans]
  obtain ⟨x,y,h⟩ := h
  exact ⟨_,_, h.ne, ((h.kin.cyl _).iso _).iso _,
    (h.left.left b k).gate b g,(h.right.left b k).gate b g⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
