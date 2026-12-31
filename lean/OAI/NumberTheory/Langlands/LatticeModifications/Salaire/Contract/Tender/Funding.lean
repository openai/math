module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract.Tender.Samples
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Bearing.Cincture
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear.GearPost
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Slit

/-!
Funding from Holder and slit.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Contract

open ArithmeticShtukas.Bear
variable {g : Payee x U m Y} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (c : Contract g Z) (k : Gear x U m Y) (a : g.Seed) {X} (f : X ⟶ g.gen.obj (k.load g a)) (r : Wage.Rates Z)

namespace Tender
variable {c k a f r} (t : c.Tender k a f r)
include t

open Flight Payee

variable {j : Tick → g.Acorn}
 {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
 {s : Sky Unit D E} {F : g.C.triCat ⥤ D}
 {d : Dial g.studio g.head.cone g.mode (fun v => (j v).packet) s F}
 {T : D} {h : F.obj X ⟶ T} {z : Z}

omit t in
private def bearing (d : Dial g.studio g.head.cone g.mode (fun v => (j v).packet) s F) :
    Bearing (C := g.C.triCat) g.gen j s F :=
  ⟨d.path, d.z, d.scales, d.iso, d.natural, d.lit⟩

private lemma covers_start [LengthComplete g.G]
    (sample : (c.pod k a r).Samples f d z h 0)
    (live : g.live (k.load g a) (j 0).packet) :
    d.z.sub ((k.post a (j 0)).cut (slab c.wage r (c.due a (j 0).packet) z)) ≤
      ((bearing d).start live f ≫ₐ d.z.map (k.post a (j 0)).route).push
        ((AF.id E).sub (s.map 0 h).ker) := by
  unfold Bearing.start Bearing.nest
  erw [AF.id_sub, Mor.seq_assoc, Mor.seq_assoc, ← d.z.map_seq]
  exact t.covers sample live

variable [LengthComplete g.G] [Hold.API]

private theorem challenge (ray : Groove j) (pos : (j 0).Pos (k.load g a))
    (sun : Sunny Y ((j 0).width a))
    (near : Radial c.wage r (k.width g a (j 0).packet) (c.due a (j 0).packet))
    (z : Z) :
    (c.pod k a r).Challenge f (fun v => (j v).packet) z := by
  intro D E _ _ s F d T h src tgt samples
  have sample := samples 0 le_rfl
  obtain ⟨_, _, C⟩ := t.inst.canopy
  have ect := (bearing d).ector ray C pos f (fun v hv => t.driven (samples v hv))
  have pay := k.pays a (j 0) t.staff sun
  have good := slab_good z t.av t.fund.pays (t.valid.pose sample.choose) near
  refine pay.relates (r := Bearing.sun s F) (A := X) (q := h) good (AF.scales_id _) (zero_lt_one' ℝ) d.scales d.path src tgt ect
    (t.covers_start sample _) ?_
  rw [div_one, one_mul]
  exact (t.budget sample).le

theorem funded : (c.pod k a r).Funded f c.mask := by
  obtain ⟨j, ray, pos, sun, rad, all⟩ :=
     skyline t.staff t.head t.fund.altitude a (t.valid.tail a)
  have ok := all 0 (by change (-2 : ℚ) < 0; norm_num)
  unfold Contract.ok at ok
  rw [Acorn.width_eq, Acorn.fee_eq] at ok
  refine ⟨fun v => (j v).packet, ?_, ?_, fun z _ => t.challenge ray ?_ sun ?_ z⟩
  · obtain ⟨_, d, h⟩ := ray
    refine ⟨fun v => (j v).rank_packet, _, d, fun v => ?_⟩
    rw [Acorn.label_packet, Acorn.label_packet]
    exact h v
  · refine ⟨fun _ => -1, fun _ => neg_one_lt_zero, fun v hv => all v ?_⟩
    exact lt_of_lt_of_le (by norm_num) (hv ())
  · unfold Acorn.Pos
    rw [← Acorn.width_eq, ← Acorn.fee_eq, k.width_load, k.fee_load, Acorn.width_eq, Acorn.fee_eq]
    exact pos
  · unfold Gear.width Contract.due
    rw [Acorn.width_eq, Acorn.fee_eq]
    exact rad ok

end Tender
end Contract
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
