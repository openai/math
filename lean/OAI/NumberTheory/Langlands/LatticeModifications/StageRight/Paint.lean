module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CameraPrint
public import OAI.NumberTheory.Langlands.Orch.Camera.LowerCam
public import OAI.NumberTheory.Langlands.Troupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.ClientCam
public import OAI.NumberTheory.Langlands.ActionA.SoundBridge
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Camera from a key -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

variable {f : Floor W} {c : Load W j} (s : c.rig.Start L m) (k : Key f.zoom)

local notation "G" => Rig.gauge c.rig L m
local notation "Y" => Scene.gen (U.stage L) m
local notation "X" => Graph.Rep.pre Y j
local notation "I" => acFunctor (DGCat.Obj.h (DMap.rep (Studio.Gauge.look G)))

namespace Key

abbrev stage (T : Test ι) := (k.posted T).concert

def descent : k.metal.orch.Bridge f.host (ink W).H0 :=
  ActionA.ModData.soundBridge (s := k.coherent.sound) (t := f.sound) k.lower

abbrev cam (T : Test ι) : Orch.Camera (k.stage T).data f.host T.Packet :=
  (T.printCam (ink W).metal (k.metal.posts T.T.bar)).lower k.descent

end Key

namespace Enough

variable {s} [CanvasLaw] (e : Enough c L m)
include e

lemma clear (s : c.rig.Start L m) : (k.cam U.test).Clear := by
  have h := Test.print_clear (M := (ink W).metal) (k.metal.posts _)
    e.valid.choose_spec.rich.resolves fun a _ hx =>
      ⟨(k.factor a).high hx.1,(k.factor a).low hx.2⟩
  exact Orch.Camera.Clear.lower k.descent h fun p q => s.tails.ff p q

end Enough

include s in
lemma ok (x p) (h : U.roll.live x p) : (k.cam U.test).ok p (I ((Y).seat x)) :=
  Metal.ok.iso ((G).ink.lift _).2 (s.step x p h)

abbrev dress : Orch.Dresser (k.cam U.test) W.F (X).seat I where
  live x p := U.roll.live (j.obj x) p
  wire := c.wire
  row x p := pad _ fun h => (s.frame x p h).hom
  ray x _ _ u := pad _ fun h => pad _ (c.rig.ray x u h)

omit [Abel A] [Measured A] in
lemma edge {x y} (e : J.edge x y) (p h l) :
    ((G).Γ p).map ((X).speak e) ≫ₐ (s.frame y p l).hom =
      (s.frame x p h).hom ≫ₐ c.rig.edge e p h l := by
  change ((G).Γ p).map ((Y).map (j.map e)) ≫ₐ _ = _
  simp only [Rig.Start.frame, Rig.edge, IsoA.trans_hom]
  rw [raₐ% s.edge (j.map e) p h l, Mor.seq_assoc, raₐ% IsoA.hom_inv]

omit [Abel A] [Measured A] in
lemma ray (x) {p q} (u : p ⟶ q) (h l) :
    ((G).beam u).app _ ≫ₐ (s.frame x q l).hom =
      (s.frame x p h).hom ≫ₐ c.rig.ray x u h l := by
  simp only [Rig.Start.frame, Rig.ray, IsoA.trans_hom]
  rw [raₐ% s.beam _ u h l, Mor.seq_assoc, raₐ% IsoA.hom_inv]

local notation "D" => dress s k
local notation "B" => Active.Vault.bank f.vault c.bank

set_option backward.isDefEq.respectTransparency.types false in
abbrev badge {x a y} (w : c.rig.Mark x a y) : (D).Badge (z := f.zip) B x a y where
  live := w.live
  hom p := pad _ fun h => W.F.map (w.step p h ((w.live p).mp h)).hom
  inv p := pad _ fun h => W.F.map (w.step p h ((w.live p).mp h)).inv
  hom_inv p h := by rw [yes h,yes h, ← AF.map_seq, IsoA.hom_inv, AF.map_aid]
  inv_hom p h := by rw [yes h,yes h, ← AF.map_seq, IsoA.inv_hom, AF.map_aid]
  out_ u hu := by
    obtain ⟨e,g⟩ := w.row u hu
    refine ⟨(X).speak e, fun p l h => ?_⟩
    dsimp only [dress, Active.headOut]
    rw [yes l, yes h, yes h, show f.zip.active = W.A from f.zoom.as_active]
    exact (g p l h) ▸ (edge s e p l h)
  in_ u hu := by
    obtain ⟨e,g⟩ := w.column u hu
    refine ⟨(X).speak e, fun p h l => ?_⟩
    dsimp only [dress, Active.headIn]
    rw [yes l, yes h, yes h, show f.zip.active = W.A from f.zoom.as_active, Mor.seq_assoc]
    exact (g p h l) ▸ (edge s e p h l)
  natural u h l := by
    dsimp only [dress]
    rw [yes h,yes l,yes h,yes l,yes ((w.live _).mp h),yes ((w.live _).mp l),
      show f.zip.active = W.A from f.zoom.as_active]
    exact w.ray_step ..

namespace Enough

variable (e : Enough c L m)
include e

omit [Db.Law] in
lemma depth : f.vault.Deep (len A) :=
  ⟨e.deep.unit,e.deep.bip,e.deep.width,e.deep.iso⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem troupe [CanvasLaw] : (D).Troupe (z := f.zip) f.vault c.bank (len A) where
  clear := e.clear k s
  high x := e.valid.choose_spec.tail (j.obj x)
  good x p := ok s k _ _
  natural x _ _ u h l := by
    dsimp only [dress]
    rw [yes h, yes l, yes h, yes l]
    exact ray s x u h l
  clean x p h := by
    dsimp only [dress]
    rw [yes h]
    apply e.depth.clean e.good.bank _ _ (s.frame x p h).hom_inv
    rw [IsoA.inv_hom, ← W.F.map_aid]
    exact (f.vault.bank _).map _
  deep := e.depth
  bank := e.good.bank
  rays x _ _ u h l := by
    dsimp only [dress]
    rw [yes h, yes l]
    exact e.good.spare x u h l
  badges x a := by
    obtain ⟨_,_,l,⟨w⟩⟩ := e.good.supply x a
    refine ⟨_,_,badge s k w,l,fun _ h => ?_⟩
    dsimp only [badge]
    rw [yes h]
    exact (f.vault.bank _).map _
  edges u := by
    obtain ⟨t,g,b⟩ := e.good.thin u
    refine ⟨fun p => pad _ fun h => pad _ (c.rig.edge u p h),
      fun p h l => ?_, t, g, fun p ⟨h,l⟩ => ?_⟩
    · dsimp only [dress]
      rw [yes h,yes l,yes h,yes l]
      exact edge s u p h l
    · beta_reduce
      rw [yes h,yes l]
      exact b p h l

end Enough
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
