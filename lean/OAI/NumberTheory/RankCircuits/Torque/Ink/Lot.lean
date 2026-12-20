/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Meter
public import OAI.NumberTheory.RankCircuits.Torque.Ink.Tonnage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p


@[internal,trop_unfold] private def thin (s : Slot) (p : HPrime) :=
  (s.mu / (hsqrt (hsqrt packetLog) * hsqrt (hsqrt (hsqrt packetLog)))) * (p.log/p.num)

private lemma single (h : Shot z s p) :
    z.main.G.res (thin s p) ≤ weight z s p := by
  have u : 2 * thin s p ≤ z.main.fare p (depth z s p) * s.nu := by
    trop only [h.rounds.1, s.nu_bounds]
  have m : pin.Mod (thin s p) := by trop only [h.large,h.ready.1]
  have m' : z.main.G.Mod s.nu := by trop only [h.ready.1]
  have f : z.main.G.Mod (z.main.fare p (depth z s p)) := by trop only [h.bounds]
  have a : 2 * z.main.G.res (thin s p) ≤ tar * z.main.G.res s.nu := by
    rw [←Scale.res_mul f m']
    generalize thin s p = t at *
    rw [show (2:z.main.G.R) = z.main.G.res 2 from by rtrop only, ←Scale.res_mul (by trop only) (by trop only [m])]
    exact (Scale.res_le_iff (by trop only [m]) (f.mul m')).mpr (.of_le u)
  trop -triggers only [h.volume,h.weight_unit,a,weight_pos z s p]

structure Lot (z : Archive) (s : Slot) where
  ready : Ready s
  k : HFinset hPrimes
  pool : Pool k

lemma Lot.shot (L : Lot z s) (m : p ∈ L.k) : Shot z s p :=
  Ink.shot _ L.ready (L.pool.inPacket m)

lemma Lot.pays (L : Lot z s) : L.k ⊆ z.main.roof.pays :=
  fun _ h => (L.shot h).has

instance Lot.light (L : Lot z s) : z.main.G.Light L.k :=
  Scale.light_of_subset L.pays


namespace Lot

variable (L : Lot z s)

lemma total :
    0 < flood z s ∧ flood z s ≤ Scale.sumOn L.k (weight z s) := by
  have t : ∀ p, z.main.G.Mod (thin s p) := by
    intro p; trop only [L.ready.1]
  let w (p) := z.main.G.res' _ (t p)
  have j : Scale.sumOn L.k w ≤ Scale.sumOn L.k (weight z s) :=
    Scale.sumOn_mono L.k (f := w) (g := weight z s) (by unfold w; legal) (by legal) fun _ m => single (L.shot m)
  refine ⟨by rtrop only [L.ready.1],le_trans ?_ j⟩
  have e := Scale.sumOn_approx L.k (f := w) (g := thin s) (by legal)
    (by intro p _; unfold w Scale.res'; rtrop only [t p])
  have q : hsumOn L.k (thin s) =
      (s.mu / (hsqrt (hsqrt packetLog)*hsqrt (hsqrt (hsqrt packetLog)))) *
        hsumOn L.k (fun p : HPrime => p.log / p.num) := by
    focus_sum; intro; rfl
  rtrop only [e,q,L.pool.log_mass z.effective,L.ready.1]


def draw : Meter z.main.G where
  K := L.k
  w := weight z s
  legal := by legal
  nn p := (weight_pos z s p).le
  pos := lt_of_lt_of_le L.total.1 L.total.2

abbrev typical := L.draw.typical

lemma support : ∀ᶠ p in L.typical, p ∈ L.k := L.draw.support
