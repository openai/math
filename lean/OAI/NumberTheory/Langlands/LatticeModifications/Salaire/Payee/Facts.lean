module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps

/-!
# Canopy facts
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee
variable (g : Payee x U m Y)

-- (bare x U m Y mode).B = (x.stage U).bill Y m by rfl

lemma resetParcel {D : Type} {p : Sheet g.M.N D} (a : ParcelTest x U m Y p) :
    ParcelTest x U m Y ⟨p.box, p.tag.width, p.tag.year, ()⟩ :=
  ⟨⟨a.approaches, a.allowed, a.term⟩, a.usage, a.bound⟩

lemma width_eq (a) (q) : g.width a q = (g.grain a).width + q.val.tag.width :=
  congrArg (· + _) (zero_add _)
lemma fee_eq (a) (q) : g.fee a q = a.2 + q.val.tag.yaw :=
  congrArg (· + _) (zero_add _)
lemma parcel (q : g.Packet) : ParcelTest x U m Y q.val := q.ok.1

lemma wave (s : Staffed x U m Y) {a q} (h : Y.White (g.width a q)) :
    Wave x U m Y (g.plate a q).box (g.width a q) (g.plate a q).tag.year (g.mass a q) := by
  have z : (g.plate a q).tag.year = (g.grain a).year + q.val.tag.year := congrArg (· + _) (zero_add _)
  rw [width_eq] at h ⊢
  rw [z]
  exact s.stack_wave s.canon a.1.property (g.parcel _) h

omit [Serre.Available] in
lemma bare_pos {w} (h : Flight.Sunny Y w) (d : Idle) : Y.plainHead.pos w d := by
  intro i
  change (0 : ℝ) < w i
  exact_mod_cast h.2 i i.property

lemma bare_canopy (s : Staffed x U m Y) {vol} (w : Worthy (m.station U Y) (x.lamp m) vol) (mode) :
    (bare x U m Y mode).Canopy vol (fun z _ => vol z) where
  year := s
  head := Y.plainHead_valid
  worth := w
  price h := w.price ((bare x U m Y mode).wave s h)
  relief _ p q _ e := ⟨_, trivial, p, bare_pos q _, le_add_of_nonneg_right e.le⟩
  mono _ := (IsoA.refl _).hom_monic
  test _ _ _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  seed _ _ _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm

abbrev Turf := {u // g.hedge.Grown u}
lemma ranks (u : g.Turf) : Ranks U u.val (rank g.M U u.val.box) :=
  (u.property.parcel ()).tends.congr' (.of_forall (fun i => weight_word g.M _ _ i))
lemma mass_nn (a : g.Seed) (q : g.Packet) : 0 ≤ g.mass a q :=
  mul_nonneg (a.1.property.parcel ()).nonneg (g.parcel q).nonneg
abbrev lower {d e} (u : g.Turf) (h : g.head.eff (d - e)) : g.B.seeds.edge (u, d) (u, e) :=
  by constructor; exact ⟨h⟩
abbrev across {u v : g.Turf} (f : g.hedge.Arrow u.val v.val) (d : g.D) :
    g.B.seeds.edge (u, d) (v, d) := by constructor; exact f

lemma seedTape_across (y : Grain g.M.N) {u v : g.Turf} (f : g.hedge.Arrow u.val v.val) (d q) :
    g.seedTape (g.across f d) q = Rider.step (x := x) (U := U) (m := m) (Y := Y) ⟨g.t, y⟩ f.shoot q.val.box := rfl

namespace Canopy
variable {g} {vol rate} (c : g.Canopy vol rate)
include c

lemma lower_sq {u : g.Turf} {d e : g.D} {q} (a : g.live (u, d) q) (b : g.live (u, e) q) (h : g.head.eff (d - e)) :
    g.roll.stroke (g.lower u h) q ≫ₐ g.seat (u, e) q = g.seat (u, d) q := by
  refine (c.seed a b _).trans ?_
  change g.seat (u, d) q ≫ₐ mealMap U g.p (((Shoot.id g.M u.val).tape.wl g.t.batch).wr q.val.box) = _
  rw [Shoot.tape_id, Tape.wl_id, Tape.wr_id]
  erw [meal_id]
  exact Mor.seq_aid _

lemma across_iso {u v : g.Turf} {f : g.hedge.Arrow u.val v.val}
    (y : Grain g.M.N) (vac : Rider.Vacuum (x := x) (U := U) (m := m) (Y := Y) ⟨g.t, y⟩ f.shoot)
    {d q} (a : g.live (u, d) q) (b : g.live (v, d) q) :
    (g.roll.stroke (g.across f d) q).IsIso := by
  have i : (mealMap U g.p (g.seedTape (g.across f d) q)).IsIso := by
    have hw : Y.White (u.val.width + q.val.tag.width) := (g.width_eq (u, d) q) ▸ (c.head.bright a).1
    have k := vac.tests (g.resetParcel (g.parcel q)) hw
    exact k
  have h : (g.roll.stroke (g.across f d) q).Monic := by
    refine Mor.Monic.of_seq (g := g.seat (v, d) q) ?_
    rw [c.seed a b]
    exact (c.mono a).seq i.monic
  obtain ⟨m0, r, s⟩ := vac.rank
  have w : g.width (u, d) q = g.width (v, d) q := by
    rw [width_eq, width_eq]
    exact congrArg (· + _) vac.width
  have m : g.mass (u, d) q = g.mass (v, d) q :=
    congrArg (· * _) ((tendsto_nhds_unique (g.ranks u) r).trans (tendsto_nhds_unique s (g.ranks v)))
  apply h.isIso
  apply (len_faithful _).epic_of_rk
  rw [(len _).rk_monic h]
  refine (c.price a).trans (Eq.trans ?_ (c.price b).symm)
  rw [w, m]
  rfl

end Canopy
end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
