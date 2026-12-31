module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.VaporAPI
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AI.AIRank

/-! # A wired Accel gives a good Throttle -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

private theorem measure {A B C : Ac}
    [Abel A] [Abel B] [Measured B] [Abel C] [Measured C]
    {F : AF A B} {G : AF A C} {l : AF B C} (s : l.Scales 1) (e : AI (F.seq l) G)
    {X : A} {Y : B} {Z : C} (f : Mor (F X) Y) (g : Mor (G X) Z)
    (i : IsoA (l Y) Z) (p : l.map f ≫ₐ i.hom = (e.app X).hom ≫ₐ g)
    (L : Sb X) :
    (len B).sbDist f.ker (F.sub L) = (len C).sbDist g.ker (G.sub L) := by
  rw [← s.sbDist_eq, ← s.exact.rightExact.seq_sub F, s.exact.sub_ker]
  rw [← i.hom_monic.ker_seq, p, Mor.ker_seq, ← e.pull_sub]
  have t (P Q : Sb ((F.seq l) X)) :
      (len C).sbDist ((e.app X).hom.push P) ((e.app X).hom.push Q) =
      (len C).sbDist P Q := by
    have m := (e.app X).hom_monic
    rw [Length.sbDist, Length.sbDist, ← Mor.push_sup, ← m.push_inf,
      Length.sb_push_monic _ m, Length.sb_push_monic _ m]
  rw [← t, (e.app X).hom_epic.push_pull, (e.app X).hom_epic.push_pull]

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {s : Format}

local notation "T" => U.ranked (fun _ => H)

variable {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
variable {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}

namespace Wired
variable [VaporAPI H U] {a : Accel x K d} (h : a.Wired)

include h

theorem ready : Device.Ready d U :=
  (VaporAPI.ready h.engines h.good.fits).1

def signal : AI (x.real.seq a.loc) (fasterReal h.ready) where
  app := a.wire
  natural := by
    refine (T).natural (x.real.seq a.loc) (fasterReal h.ready)
      (fun v => (a.wire v).hom) ?_
    intro v w f
    rw [(T).sendFamily_map (devicePlan U d) _ _ h.ready]
    exact h.good.natural ..

def throttle : Throttle x K d where
  acc := a.acc
  matchPrice := h.good.fits
  display := h.good.display
  box := a.box
  ready := h.ready
  wire := (h.signal.symm.pre (tLeft x.box)).trans <|
    ((x.compare s.box).post a.loc).trans (a.square.pre b.w)

set_option backward.isDefEq.respectTransparency.types false in
lemma identify_eq (v : (T).cat) (X : K.pre.Obj)
    (g : IsoA (a.acc (b.w v)) (K.cat.triCat.pack (K.ob X))) :
    h.throttle.identify v X g = a.identify v X g := by
  simp only [Throttle.identify, throttle, Accel.identify, AI.trans_app,
    IsoA.trans_assoc]
  rfl

theorem throttle_realizes {θ} (r : a.Realizes θ) : h.throttle.Realizes θ := by
  intro v
  obtain ⟨t, bv, g, p, q⟩ := r v
  refine ⟨t, bv, g, p, ?_⟩
  rw [h.identify_eq]
  exact q

theorem throttle_good : h.throttle.Good where
  realizes := h.realizes.imp fun _ => h.throttle_realizes
  agree f := (h.good.loc.rk_eq _).symm.trans (a.square.rk_eq f)
  distance := by
    intro v y f L
    refine measure h.good.loc h.signal _ _ (a.square.app y) ?_ L
    let e := a.wire (x.box ⊗ₒ v)
    let g := (x.seed.run s.box v).hom
    change _ = e.hom ≫ₐ
      (e.inv ≫ₐ a.loc.map g ≫ₐ (a.square.app (b.w v)).hom) ≫ₐ
      (a.acc.seq a.box.get).map f
    erw [a.loc.map_seq, Mor.seq_assoc, a.square.natural f, Mor.seq_assoc, Mor.seq_assoc,
      e.hom_inv_seq]

end Wired
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
