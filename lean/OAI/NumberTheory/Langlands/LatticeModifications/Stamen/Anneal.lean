module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Glowing.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.FolioDiorama

/-! Warm at each X-target means Smolders -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open PIT Supply Sweep Cache Stand DG Emission Years Fanfare _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}


variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {q : h.tY.Packet}

open ArithmeticGeometry.Langlands.Slot Probe UpperHalfPlane

variable [SummerLaw] [Shuttle.TicketLaw] [DrumLaw] [PricingAPI]
    {d : ℕ} {σ : Lab.Stencil Unit F}

/-- A tester suffices even for the entrance of the tube. -/
theorem anneal
    (g : h.ValidAt p s)
    (sw : h.ex.Sweet U F m)
    (V : t.Voucher t.hull) (run : t.Realizes t.rack) (hq : t.HotY q)
    (hy : Fits U (x.lamp m) (t.wy q))
    (b : Bulb (wick sw.heat hy)) (mask : M) {r ξ : ℝ}
    (lamp : Bench.Thread.wt b.lamp = 1)
    (dress : Bench.Thread.wt b.dress = r)
    (P : h.billX.studio.test.Pencil (one d) σ)
    (inRay : Interior F.cone σ)
    {H : Qty} {slits : Set (Scalar sw.setting.E)} (full : AT.id _ ∈ slits) {height : ℚ → ℝ}
    (tests : ∀ s z : ℚ, height s ≤ z → ∀ v : h.seed,
      Tube (|s|+1) v.grain.width H →
      let i := rayPacket (U := h.billX.studio) P z
      t.HotX v i ∧
      ∀ n ∈ slits, Warm (h := sw.heat) sw.watts b ξ n (Trolley.wx (x := x) h v i)
        (Mor.ker (ticket (x := x) t q v i mask))) :
    Smolders (X := rackDial h.billX.studio F.cone .direct σ)
      d height (h.ex.sifted U F m slits H) ((t.rack.T q).cash mask) r (2 * ξ) := by
  let := SummerLaw.cast
  let := SummerLaw.canvas
  have dia := diorama (sw.lights .direct) sw.amplifies (sw.displays .direct)
  obtain ⟨c,play,_⟩ := (sw.lights .direct).plays
  obtain ⟨_,pr⟩ := sw.production
  have glow : Glowing (g := sw.gauge .direct) (e := sw.actor .direct) (T := sw.watts.stage)
      c.mod Bench.Thread.wt slits P height (h.ex.picks U F m H) ((t.rack.T q).cash mask) r ξ := by
    obtain ⟨j,ej⟩ := assay g V run hq hy (sw := sw) (c := c) play b mask ξ
    refine ⟨_, j, b, lamp, dress, fun s w tube z hz => ?_⟩
    obtain ⟨v,rfl⟩ := plant_surjective (h := h) w
    obtain ⟨hot,warm⟩ := tests s z hz v tube
    obtain ⟨live, clear, p⟩ := ej v _ hot
    exact ⟨live,clear,fun n hn => p n (warm n hn)⟩
  exact glow.smolders pr.valid inRay (thread_weights ..) dia full

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
