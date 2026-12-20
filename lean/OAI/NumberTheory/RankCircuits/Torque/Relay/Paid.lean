/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Cost
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Ticket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

open Square.Curve Bundle
open scoped Square.CastFees

namespace SQ.Fixture.Voucher

variable {z : Station} {s : Slot}
  {k : Fixture z} {F : (z.X s).Flag} {r : ℝˢ}

lemma wash (v : k.Voucher s F r) (h : s.Mod z.u) (a) :
    k.Voucher s (F.wash a) r := by
  have p : 0 ≤ Flag.soap a := (Flag.soap_range a).1
  have q : Flag.soap a ≤ 1/2 := by unfold Flag.soap; xtrop
  have m : z.G.Mod (Flag.soap a) := by trop
  refine ⟨v.nonneg, ((v.box.scale _ m).shift (1/2)).mono (by xtrop), ?_, ?_⟩
  · have w := v.unruffled.scale _ m
    unfold Flag.wash
    exact ⟨fun t i => by rw [Flag.cut_shift]; exact w.rad t _,
      fun c hc i => by rw [Flag.cut_shift]; exact w.scalar c hc _⟩
  · rw [Flag.wash,dg_shift,dg_scale]
    xrtrop only [h,p,q,v.nonneg,v.price,k.vol_lower h]

end SQ.Fixture.Voucher

namespace Ink

variable [PlaceAPI]
variable {z : Archive} {s : Slot}

lemma height_send (r : s.Good z.main.u) (l : z.main.Live s) (p : Bit z.Spect)
    {F : (z.main.X s).Flag} (w : F.box 2) :
    let a := z.torque.body s 0
    (a ×ᵥ a).height ((z.wire l).send p F) =ₐ[z.main.G.res z.main.u.v] a.height F := by
  have d := z.main.dim_X l
  have v := (z.main.X s).volumeUnit_eq (by rw [d]; xrtrop only [r])
  have m := (z.main.X s).mass_volView le_rfl v
  intro a
  have h : (a ×ᵥ a).dg ((z.wire l).send p F) =ₐ[z.main.G.res z.main.u.v] 2*a.dg F :=
    (z.wire l).dg_send p (fixed_leg p r.1) w
  rw [Bundle.height,Bundle.height, volume_pair m,v,d]
  xrtrop only [h,r]

namespace Fly

variable [Keeps z] {m} {D : Rotor z.Spect m} (f : Fly z s D) (T : Torch z)
include f

lemma voucher :
    z.fixture.Voucher s ((D.gate T s).wash D.a) D.bill :=
  (f.valid.voucher_gate _ f.ready.mod f.size T).wash f.ready.mod _

lemma toll : Toll z s (f.packet T) := by
  have v := f.voucher T
  refine ⟨f.within T, ⟨⟨2,by trop,f.wire.send_box _ v.box⟩,?_⟩,
    fun _ t => t.send _ f.ready.live (unruffled_test v.unruffled t)⟩
  unfold packet
  xrtrop only [f.ready,(voucher_paid v f.ready f.light).cheap.low,
    f.wire.dg_send D.plug (raw_leg D.plug f.ready.mod) v.box]

variable [SQ.Passage] [SQ.PassagePlus]

lemma duty_free (l : s.self ≺ s.mu) (c : D.bill ≺ s.a) :
    (z.torque.body s 0 ×ᵥ z.torque.body s 0).height (f.packet T) ≺ 1 := by
  have d : 0 ≤ D.bill := f.valid.bill_pos.le
  have v := f.voucher T
  have g : s.Good z.torque.f := by xtrop only [f.ready]
  have low : z.fixture.toll s D.bill ≺ 1 := by xtrop only [l,g,c,d]
  have t := z.torque.ticket g v (by xtrop only [g,d,c])
  have w := height_send (by xtrop only [g]) f.ready.live D.plug v.box
  unfold packet
  xrtrop only [low,t,w]
