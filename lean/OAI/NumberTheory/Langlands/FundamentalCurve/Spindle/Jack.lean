module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Move
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Dock by saturated subbundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

namespace Relay

variable {R S : Arith}

def Plug (A B : R.Bundle) (f : Mor A.gen B.gen) : Prop :=
  ∃ i, i.SatMono ∧ A.map B i = f

namespace Plug

variable {A B C D : R.Bundle} {f : Mor A.gen B.gen}

theorem iso (A B : R.Bundle) (e : IsoA A.obj B.obj) : Plug A B (A.map B e.hom) :=
  ⟨_,e.hom_isIso.satMono,rfl⟩

theorem monic (h : Plug A B f) : f.Monic := by
  obtain ⟨_,p,rfl⟩ := h
  exact (A.monic_map_iff B _).mpr p.monic

theorem d (h : Plug A B f) (x) : B.d (f.push x) = A.d x := by
  obtain ⟨_,p,rfl⟩ := h
  exact A.d_push B p x

theorem seq {g} (h : Plug A B f) (k : Plug B C g) : Plug A C (f ≫ₐ g) := by
  obtain ⟨_,p,rfl⟩ := h
  obtain ⟨_,q,rfl⟩ := k
  exact ⟨_,p.seq q,A.map_seq B C ..⟩

theorem tensor {g} (h : Plug A B f) (k : Plug C D g) :
    Plug (A.tensor C) (B.tensor D) (f ⊗ₐ g) := by
  obtain ⟨i,p,rfl⟩ := h
  obtain ⟨j,q,rfl⟩ := k
  refine ⟨_,?_,A.map_tensor C B D i j⟩
  rw [← wr_seq_wl]
  exact (p.whiskerRight C.obj).seq (q.whiskerLeft B.obj)

theorem map (m : AddMap R S) (h : Plug A B f) :
    Plug (m.bundle A) (m.bundle B) (m.g.map f) := by
  obtain ⟨i,p,rfl⟩ := h
  have s : ShortExactA i i.range.proj :=
    ⟨p.monic,ExactA.iff_range.mpr (Sb.ker_proj _).symm,i.range.proj_epic⟩
  have := p.bundle
  exact ⟨_,(m.exactC s).satMono,m.bundle_map A B i⟩

end Plug

variable {W : Ac} [Tensor W] {F : TFun W R.B} {G : TFun W S.B} {X Y : W}

def Jack (a : Station F X) (p : (F.bundle X).Cut) : Prop :=
  ∃ i, Plug a.B (F.bundle X) i ∧ a.tag.flip = i.asRel ∧ i.range = p

open RelA

theorem jack (F : TFun W R.B) (p : (F.bundle X).Cut) (h : (F.bundle X).Rational p) :
    ∃ a : Station F X, Jack a p :=
  ⟨⟨h.subbundle,p.incl.asRel.flip⟩,p.incl,⟨_,h.satMono_incl,h.subbundle_map⟩,
     flip_flip _,p.range_incl⟩

theorem jack_idle (F : TFun W R.B) (X : W) : Jack (idle F X) ⊤ := by
  refine ⟨aid _, ?_, by change (RelA.refl _).flip = _; simp; rfl, by simp⟩
  erw [← (F.bundle X).map_aid]
  exact Plug.iso _ _ (.refl _)

theorem Jack.send (m : BasedTMap F G) {a : Station F X} {p} (h : Jack a p) :
    Jack (send m a) (m.cut p) := by
  obtain ⟨i,k,t,rfl⟩ := h
  refine ⟨m.g.map i ≫ₐ (m.giso X).hom,(k.map m.toAddMap).seq ?_,?_,?_⟩
  · rw [m.giso_hom]
    exact Plug.iso _ _ _
  · change ((m.giso X).inv.asRel ≫ᵣ m.g.relMap a.tag).flip = _
    rw [flip_seq, ← m.g.relMap_flip, t, m.g.relMap_asRel]
    erw [flip_asRel (m.giso X).symm]
    exact (seq_asRel ..).symm
  · rw [Mor.range_seq, ← m.exactG.sub_range]
    rfl

theorem Jack.tensor {T : WireSys W} (M : T.ArithModel)
    {a : Station M.F X} {b : Station M.F Y} {p q}
    (h : Jack a (M.cut p)) (k : Jack b (M.cut q)) :
    Jack (tensor M.F a b) (M.cut (T.ten.rect p q)) := by
  obtain ⟨i,u,ti,ri⟩ := h
  obtain ⟨j,v,tj,rj⟩ := k
  have w : (a.tag.twist b.tag).flip = (i ⊗ₐ j).asRel := by
    unfold twist
    rw [flip_seq, ← AF.relMap_flip, ← AF.relMap_flip, ti, tj, AF.relMap_asRel,
      AF.relMap_asRel, ← wl_seq_wr]
    exact (seq_asRel ..).symm
  rw [M.cut_rect]
  refine ⟨_ ≫ₐ (M.mulGen X Y).hom,(u.tensor v).seq (Plug.iso _ _ (M.mulObj X Y)),?_,?_⟩
  · change (((f M.F).mul X Y).inv.asRel ≫ᵣ a.tag.twist b.tag).flip = _
    have e : (((f M.F).mul X Y).inv.asRel).flip = (M.mulGen X Y).hom.asRel := by
      refine (flip_asRel ((f M.F).mul X Y).symm).trans ?_
      exact congrArg Mor.asRel (Mor.aid_seq _)
    rw [flip_seq, w, e]
    exact (seq_asRel ..).symm
  · rw [Mor.range_seq, Mor.range_tensor, ri, rj]

end Relay

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

open Relay

variable {n : Nozzle D X} {m : Nozzle D Y}

def Dock (n : Nozzle D X) (a : Port D X) : Prop :=
  a.c = n.c ∧ ∀ i, Jack (a.station i) ((res D).cut (n.k i))

include c in
theorem dock_exists (h : n.Valid) : ∃ a, Dock n a := by
  have r (i : I) : ((res D).F.bundle _).Rational ((res D).cut (n.k i)) := by
    rw [← Bundle.d_ne_bot]
    change (res D).d (n.k i) ≠ ⊥
    rw [c.good.d_eq]
    exact h.finite i
  choose s hs using fun i => Relay.jack _ _ (r i)
  exact ⟨⟨n.c, fun i => (s i).B, fun i => (s i).tag⟩, rfl, hs⟩

theorem dock_idle (X : Clear U R) : Dock (.idle D X) (.idle D X) := by
  refine ⟨rfl, fun i => ?_⟩
  suffices (res D).cut (X := X.rep i) ⊤ = ⊤ by
    erw [this]
    exact jack_idle _ _
  change (res D).emb ⊤ = _
  simp

include c in
theorem dock_move (h : Dock n a) (z) : Dock (n.move z) (a.move z) := by
  refine ⟨by ext; simp [Nozzle.move, Port.move, h.1], fun i => ?_⟩
  change Jack _ ((res D).cut (D.action.act (z i) (n.k i)))
  rw [← c.tr.lifts]
  exact (h.2 i).send (tx D (z i))

theorem dock_tensor (h : Dock n a) (k : Dock m b) :
    Dock (n.tensor m) (a.tensor b) :=
  ⟨by ext; simp [Nozzle.tensor, Port.tensor, h.1, k.1],
    fun i => Jack.tensor (res D).toArithModel (h.2 i) (k.2 i)⟩

private structure Sheet (a : Port D X) (n : Nozzle D X) (i : I) : Prop where
  defect : (a.label i).defect (len _) =
    R.rank ((amber U R X).rep i) - rk (n.cut i)
  rk (p) : rk ((a.label i).pull p) = rk p
  top : (a.label i).pull ⊤ = n.cut i
  le (p) : (a.label i).pull p ≤ n.cut i
  onto (q) : q ≤ n.cut i → ∃ p, (a.label i).pull p = q
  score (p) : n.score i ((a.label i).pull p) = a.score i p

include c

private theorem sheet (h : Dock n a) (i : I) : Sheet a n i := by
  have k := (h.2 i).send (air D)
  erw [c.good.realize_cut] at k
  change ∃ f, Plug (a.paint i) (R.ofN (X.rep i)) f ∧
    (a.label i).flip = f.asRel ∧ f.range = n.cut i at k
  obtain ⟨f,g,t,r⟩ := k
  have e (p) : (a.label i).pull p = f.push p := by
    erw [RelA.pull, t, RelA.asRel_push]
  have l (p) : rk ((a.label i).pull p) = rk p := by
    rw [e]
    exact (len _).sb_push_monic g.monic p
  have u : (a.label i).pull ⊤ = n.cut i := by rw [e, Mor.push_top, r]
  refine ⟨?_,l,u,fun p => ?_,fun q w => ⟨f.pull q,?_⟩,fun p => ?_⟩
  · erw [← RelA.defect_flip, t, RelA.defect_monic _ g.monic, ← u, l, Sb.rk_top]
    rfl
  · rw [← u, e, e]
    exact f.push_mono le_top
  · rw [e, Mor.push_pull, r, inf_eq_left.mpr w]
  · change (R.ofN _).d ((a.label i).pull p) + ↑(n.c i * rk ((a.label i).pull p)) = _
    erw [l, ← h.1, e, g.d]
    rfl

theorem dock_valid (h : Dock n a) (k : n.Valid) : a.Valid where
  graph := by
    have l := (U.ranked_transfers _ (amber U R X)).sub
      ((U.ranked_transfers _).sb (amber U R X) n.cut)
    erw [k.full, Length.sb_top, sub_self] at l
    exact l.congr fun i => (c.sheet h i).defect.symm.trans (defect_eq _)
  upper ε he := by
    obtain ⟨t,u⟩ := k.upper ε he
    refine ⟨t,u.mono fun i v p => ?_⟩
    change _ ≤ (↑(t * rk p + ε) : EReal)
    rw [← (c.sheet h i).score, ← (c.sheet h i).rk p]
    exact v _ ((c.sheet h i).le p)
  lower ε he := by
    obtain ⟨t,u⟩ := k.lower ε he
    refine ⟨t,u.mono fun i v p => ?_⟩
    have g := c.sheet h i
    have r : (a.paint i).rank = rk (n.cut i) := by
      rw [← g.top, g.rk, Sb.rk_top]
      rfl
    change _ ≤ a.score i ⊤ + ↑(t * ((a.paint i).rank - rk p) + ε)
    rw [← g.score, ← g.score, r, g.top, ← g.rk p]
    exact v _ (g.le p)

theorem dock_d (h : Dock n a) : a.d = n.d := by
  funext K
  unfold Nozzle.d Port.d
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun e =>
      le_iSup_of_le _ (le_iSup_of_le (fun i => (c.sheet h i).le (p i)) (le_iSup_of_le e ?_))
    exact le_of_eq (congrArg (limsup · _) (funext fun i => ((c.sheet h i).score _).symm))
  · refine iSup_le fun q => iSup_le fun k => iSup_le fun e => ?_
    choose p t using fun i => (c.sheet h i).onto (q i) (k i)
    obtain rfl : (fun i => (a.label i).pull (p i)) = q := funext t
    exact le_iSup_of_le p (le_iSup_of_le e (le_of_eq
      (congrArg (limsup · _) (funext fun i => (c.sheet h i).score _))))

theorem dockLaw : DockLaw U D where
  dock := ⟨fun _ => Dock, fun _ => c.dock_exists, dock_idle, fun h _ _ _ => c.dock_move h _,
    dock_tensor, fun h k => ⟨c.dock_valid h k,h.1,c.dock_d h⟩⟩
  total _ := c.total
  recover _ := c.recover
  reset _ j _ h := c.reset h j

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
