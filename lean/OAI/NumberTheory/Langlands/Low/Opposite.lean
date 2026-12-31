module

public import OAI.NumberTheory.Langlands.Low.Link.Release
public import OAI.NumberTheory.Langlands.LowFlip
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.RawPP.Hom.PortFlip
import OAI.NumberTheory.Langlands.ThroughTransverse

/-!
# Opposite passive windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac WindowOp

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [Measured C] [TauDepth C] [LocalCore C]
  [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]

namespace Flame

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central]
  {F : TFun B.N (FB C)} {u} (L : Flame B F u)

theorem up_push {c d X} (hc : 0 < c) (le : c ≤ d)
    (s : Sb (win (u.depth c) (F X))) :
    (L.link (hc.trans_le le)).e.sb ((up _ (u.mono le)).push s) =
      (B.W.up le X).push ((L.link hc).e.sb s) := by
  have h : u.depth d - u.depth c = u.depth (d-c) := by
    rw [u.depth_eq d, u.depth_eq c, u.depth_eq (d-c), mul_sub]
  rw [← (epic_down (F X) (u.mono le)).push_pull s, ← Mor.seq_push, down_up,
    h, Porthole.Emb.push, L.map_tau, L.down_push hc le, ← Mor.seq_push, B.W.down_up]

theorem up_pull {c d X} (hc : 0 < c) (le : c ≤ d)
    (s : Sb (win (u.depth d) (F X))) :
    (L.link hc).e.sb ((up _ (u.mono le)).pull s) =
      (B.W.up le X).pull ((L.link (hc.trans_le le)).e.sb s) := by
  have h : u.depth d - u.depth c = u.depth (d-c) := by
    rw [u.depth_eq d, u.depth_eq c, u.depth_eq (d-c), mul_sub]
  apply (B.W.down_epic le X).pull_injective
  rw [← L.down_pull hc le, ← Mor.seq_pull, down_up, h, Porthole.Emb.pull,
    L.map_tau, ← Mor.seq_pull, B.W.down_up]

end Flame

variable [StarTensor C] [WindowTensor C] [Abel C.op]

theorem flip_cyl (F : TFun N (FB C)) {d} (hd : 0 < d)
    {X} (s : Sb (win d (F X))) (Y : N) :
    (port (flip F) hd).cyl Y.op s.op = ((port F hd).cyl Y s).op := by
  erw [port_cyl, port_cyl]
  let e := (win d).iso (F.mul X Y)
  change ((winComp d _ _).op ≫ₐ e.inv.op).push _ = _
  erw [Mor.seq_push]
  have hw :
      (winComp d _ _).op.push (s.op.tensor (⊤ : Sb (win d (F Y)).op)) = (s.tensor ⊤).op :=
    Sb.unop_inj.mp (by
      erw [Sb.unop_push, Sb.unop_op]
      exact winComp_pull_tensor_top (killed_win d _) s (F Y))
  refine (congrArg e.inv.op.push hw).trans ?_
  exact (Sb.op_pull _ _).symm.trans (congrArg Sb.op (e.push_eq_pull _).symm)

namespace Flame

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central] [Abel B.C.op]
  {F : TFun B.N (FB C)} {u} (L : Flame B F u)
  {d : ℝ} (hd : 0 < d)

def flipEmb : (port (flip F) (u.pos hd)).Emb (B.op.R.port hd) where
  toHom := (L.link hd).e.hom.onOpposite
  app_cyl Y X s := by
    change Sb (win (u.depth d) (F X.unop)).op at s
    change Sb.op ((L.link hd).e.sb (Sb.unop ((port (flip F) (u.pos hd)).cyl Y s))) =
      B.R.op.cyl Y ((L.link hd).e.sb s.unop).op
    rw [← Sb.op_unop s]
    erw [flip_cyl F _ _ Y.unop, Sb.unop_op, Sb.unop_op,
      B.R.cyl_op _ Y.unop, (L.link hd).e.cyl]
    rfl
  rk_app {X} s := by
    change Sb (win (u.depth d) (F X.unop)).op at s
    change (len B.C.op).sb ((L.link hd).e.sb s.unop).op / d =
      (len C.op).sb s / (u.depth d)
    erw [← Sb.op_unop s, Sb.unop_op, len_sb_op, len_sb_op, sub_div, sub_div]
    exact congrArg₂ (· - ·) (((L.link hd).e.asSpec.rank_eq X.unop).symm)
      ((L.link hd).e.asSpec.size _)

omit [Wires.ExtensionKit] in
private theorem dist_op {D : Ac.{0}} [Abel D] [Measured D] [Abel D.op]
    {X : D} (s t : Sb X) : dist s.op t.op = dist s t := by
  rw [Sb.dist_eq, Sb.dist_eq]
  exact (len D).sbDist_op s t

def flipLink :
    Link (port (flip F) (u.pos hd)) (B.op.R.port hd) (B.op.R.controller d) where
  e := flipEmb L hd
  free {X} s := by
    exact B.R.supportsSb_op ((L.link hd).free (Sb.unop s))
  replica {X} a {m n} h := by
    change Sb (B.W.eval d X.unop).op at a
    obtain ⟨s, hs⟩ := (L.link hd).replica (X := X.unop) a.unop h
    refine ⟨s.op, ?_⟩
    change dist a ((L.link hd).e.sb s.op.unop).op ≤
      dist (B.R.op.moveSb (X := X) m a) (B.R.op.moveSb (X := X) n a)
    rw [← Sb.op_unop a]
    erw [Sb.unop_op, B.R.moveSb_op a.unop, B.R.moveSb_op a.unop, dist_op, dist_op]
    exact hs

/-- The opposite passive system on the opposite through cloud. -/
def op : Flame B.op (flip F) u where
  link hd := L.flipLink hd
  down_push {c d X} hc le s := by
    change ((L.link hc).e.sb (Sb.unop ((up (F X.unop) (u.mono le)).op.push s))).op = _
    erw [Sb.unop_push]
    exact (congrArg Sb.op (L.up_pull hc le (Sb.unop s))).trans (Sb.op_pull ..)
  down_pull {c d X} hc le s := by
    change ((L.link (hc.trans_le le)).e.sb (Sb.unop ((up (F X.unop) (u.mono le)).op.pull s))).op = _
    erw [Sb.unop_pull]
    exact (congrArg Sb.op (L.up_push hc le (Sb.unop s))).trans (Sb.op_push ..)
  map_tau {d} hd s X :=
    ((L.link hd).e.hom.onOpposite_mapWire (X := X) (Y := X) _).trans
      (congrArg Mor.op (L.map_tau hd s X.unop))
  product hd _ _ _ a s t :=
    Link.product (B := B.op) (H := gadget (flip F) (u.pos hd)) (hd := hd) (L.flipLink hd) a s t

theorem op_cut {X : B.N} (s : Sb (win (u.depth d) (F X))) :
    L.op.cut hd (X := X.op) s.op = (L.cut hd s).op := by
  change (L.cut hd (Sb.unop s.op)).op = _
  erw [Sb.unop_op]

end Flame

omit [Subsingleton (Eval C)] in
theorem flip_full (F : TFun N (FB C)) (h : F.Full) : (flip F).Full := by
  have k : (unflip (flip F)).Full := by rw [unflip_flip]; exact h
  intro X Y a
  obtain ⟨b, hb⟩ := k (X := Y.op) (Y := X.op) (FB.unflip.map a.op)
  exact ⟨b.unop, FB.ext fun d => congrArg Mor.op (congrArg (win d).map hb : _)⟩

omit [Subsingleton (Eval C)] in
theorem flip_faithful (F : TFun N (FB C)) (h : F.Faithful) : (flip F).Faithful := by
  intro X Y a b hb
  have a' : a.unop = b.unop :=
    h (FB.ext fun d => congrArg Mor.unop (congrArg (win d).map hb : _))
  exact congrArg Mor.op a'

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central] [Abel B.C.op]
  {F : TFun B.N (FB C)}

def Dock.op (D : Dock B F) : Dock B.op (flip F) where
  toFlame := D.toFlame.op
  full := flip_full F D.full
  faithful := flip_faithful F D.faithful
  maximal {X Y} a h := by
    have ho : B.R.stored.Supports ⊥ (B.W.munop a) := fun m n e => congrArg Mor.unop (
      ((B.R.outOp_move a m).symm.trans (congrArg B.W.outOp (h e))).trans
        (B.R.outOp_move a n))
    obtain ⟨f,hf⟩ := D.maximal _ ho
    exact ⟨f.op, B.W.outOp_injective (congrArg Mor.op hf)⟩

end OAI.NumberTheory.Langlands.Low
