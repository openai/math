module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.FeePass
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bank

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Moving the camera -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false

namespace Rig

variable (r : Rig t U F a m b s c z d)

variable {w w' : (x.scene U F m).seed.Obj} {y : ℚ}
  {p : knot t U F a m}
  (f : (x.scene U F m).seed.edge w w')
  (h : Bino w y p) (h' : Bino w' y p)


abbrev lock : Sb (r.cell h) := r.fee h (Office.forms _ _)

variable [OpenWater]

include r h in
lemma papers : Receipts.Valid U (Office.forms (x.machine m) (purchase w p).box) :=
  h.paid.swarm.forms r.backed.choose_spec.aboard.sail.anchor.wealth

lemma lock_eq : (r.v.ι h.paid).range = r.lock h :=
  r.v.range h.paid h.yaw (r.papers h)

lemma unlock (width : (purchase w p).tag.width = (purchase w' p).tag.width) :
    (r.shot f h h').push (r.lock h) ≤ r.lock h' := by
  refine le_trans (le_of_eq (congrArg _ (r.lock_eq h).symm)) (le_trans ?_ (le_of_eq (r.lock_eq h')))
  exact r.v.lease h.paid h'.paid _ (Monocle.pass h.paid h'.paid r.backed width
    (h.yaw.trans h'.yaw.symm) _)

variable {E : Ac.{0}} [Abel E] [Measured E]

namespace Ride
variable {r} (o : r.Ride E)


variable [PackLaw] (i : r.Lens (0+o.q) p) (hy : 0 ≤ y)

lemma key :
    (o.openBox h i).hom.push (o.range w hy) = o.purse.sub (r.lock h) :=
  o.fee_open h i hy (r.papers h)



include i h h' in
lemma unlocks (width : (purchase w p).tag.width = (purchase w' p).tag.width) :
    (o.send f).push (o.range w hy) ≤ o.range w' hy := by
  apply (o.openBox h' i).hom_monic.push_le_push.mp
  rw [← Mor.seq_push,o.opening f h h' i, Mor.seq_push,o.key,o.key]
  exact (o.purse.push_sub_le ..).trans (o.purse.sub_mono (r.unlock f h h' width))

abbrev Glides (w w') :=
  SameCut o.sky (C := (x.venue U c F m).C.triCat) r.tabloid.h
    (((x.scene U F m).gen c).obj w) (o.range w hy)
    (((x.scene U F m).gen c).obj w') (o.range w' hy)

variable [CastLaw] [Service]

lemma glides
    (inv : IsIso (((x.scene U F m).gen c).map f))
    (width : r.total w o.q = r.total w' o.q)
    (live : XP.Live F a (r.total w o.q) y)
    (len : (len E).sb (o.range w hy) = (len E).sb (o.range w' hy)) :
    o.Glides hy w w' := by
  refine ⟨asIso (((x.scene U F m).gen c).map f),?_⟩
  have m : (o.send f).Monic := (stepIso (s := o.sky)
    (r.tabloid.h.mapIso (asIso (((x.scene U F _).gen c).map f))) 0).hom_monic
  apply (len_faithful E).sb_eq _ ((Langlands.len E).sb_push_monic m _ |>.trans len)
  have t := o.hatch
  refine o.unlocks f (t.sees live) (t.sees (width ▸ live)) t.lens.some hy ?_
  rw [t.total_width,t.total_width,width]

end Ride
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
