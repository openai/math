module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Player
public import OAI.NumberTheory.Langlands.StockVault
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
import OAI.NumberTheory.Langlands.ActionA.SoundBridge

/-! # Normal forms -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

structure Floor (W : Stock A S) where
  host : Orch W.C A
  sound : host.Sound
  zoomScale (a) : ((host.action sound).right a).Scales (len A a)
  zip : (ActionA.regular A).ModData (host.action sound) W.F
  wr {x y} (f : W.arr x y) (a) :
    (host.action sound).map f (aid a) ≫ₐ (zip.move y a).hom =
      (zip.move x a).hom ≫ₐ W.A.wr f a

namespace Floor
variable (f : Floor W)

abbrev zoom : W.A.Zoom (len A) where
  act := _
  coherent := Orch.coherent f.sound
  scales := f.zoomScale
  zip := f.zip
  wr := f.wr

theorem covers (z : W.A.Zoom (len A)) : ∃ f : Floor W, z = f.zoom := by
  obtain ⟨_,h,q,p,t⟩ := z
  obtain ⟨_,s,rfl⟩ := ActionA.from_orch h
  exact ⟨⟨_,s,q,p,t⟩,rfl⟩

abbrev vault : f.zip.active.Vault S where
  bank r := {
    ok := W.stored.Supports r
    map := W.stored.supports_passive _
    seq i j := i.seq j
    wl x _ _ _ h := by
      rw [show f.zip.active = W.A from f.zoom.as_active]
      exact h.wl _
  }
  mono := W.stored.vault.mono
  tiny := W.stored.vault.tiny
  commute h k := by
    rw [show f.zip.active = W.A from f.zoom.as_active]
    exact W.stored.vault.commute h k

end Floor

def pad (p : Prop) {X : Type} [Zero X] (f : p → X) : X :=
  open Classical in if h : p then f h else 0

theorem yes {p : Prop} {X : Type} [Zero X] (h : p) (f : p → X) :
    pad p f = f h := dite_eq_left h

/-- Rig in total form. -/
structure Load (W : Stock A S) (j : J.Map U.seed) where
  bank : S.Region
  view : AF U.heart.C W.C
  wire : J.Obj → U.test.Packet → A
  rim (x p) : U.roll.live (j.obj x) p → IsoA (view (U.roll.obj (j.obj x) p)) (W.F (wire x p))

abbrev Load.rig (c : Load W j) : Rig W j :=
  ⟨c.bank,c.view,fun x p _ => c.wire x p,c.rim⟩

omit [Abel A] [Measured A] in
theorem Load.covers (r : Rig W j) : ∃ c : Load W j, r = c.rig := by
  obtain ⟨b,v,w,k⟩ := r
  obtain ⟨l,rfl⟩ : ∃ l : J.Obj → U.test.Packet → A, w = fun x p _ => l x p := by
    refine ⟨fun x p => pad _ (w x p),?_⟩
    funext x p h
    exact (yes h _).symm
  exact ⟨⟨b,v,l,k⟩,rfl⟩

structure Enough (c : Load W j) (L : Lab ι) (m : Seal.Mode) : Prop where
  valid : ∃ b, U.Valid L b
  rs : ((U.stage L).gen m).Resolves j
  good : c.rig.Good
  deep : W.stored.vault.Deep (len A)

end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
