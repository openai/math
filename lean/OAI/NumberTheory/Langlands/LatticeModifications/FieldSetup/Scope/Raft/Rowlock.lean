module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Disembark
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Gear

/-!
# Rational seat and strip gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open ArithmeticGeometry.Langlands

open Tori Escape Bands Tags.String
open Rig (K₀ WI WR iDep dep)
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft)

variable (w : l.Helm)

open _root_.OAI.NumberTheory.Langlands.Witt Classical

local notation "λp" => Laurent.pu p (KR p)
local notation "view" => J.gauge

def axleGauge : S.MG (CpUnram p) :=
  Gauge.gatherParts fun e => ballast λp (a.seat (w.cursor (l.above e)))

def axle : l.J :=
  J.mk (a.axleGauge w) (by
    apply Gauge.portion_ext; intro e
    rw [Gauge.portion_shiftMap, axleGauge, Gauge.portion_gather, Gauge.portion_gather, map_ballast]
    congr 1
    · exact Units.ext (map_natCast Laurent.frob _)
    · rw [← l.above_perm_lap (l.perm.symm e), l.perm.apply_symm_apply])

lemma axle_view (e) :
    Gauge.portion e (view (a.axle w)) = ballast λp (a.seat (w.cursor (l.above e))) := rfl

lemma voice_axle (e) :
    Gauge.portion e (l.field.gauge (a.axle w)) = ballast pu (a.seat (w.cursor (l.above e))) := by
  rw [gauge_voiceJ, Gauge.portion_map, axle_view, map_ballast]
  have : Units.map (voiceJ p).toMonoidHom λp = pu := by
    apply Units.ext
    rw [pu_val]
    exact map_natCast (voiceJ p) _
  rw [this]

structure Stroke (k : l.Tack) where
  head : k.bands.Strip Unit (WK p)
  fixed (i) : (Witt.frob ^ l.lap k.e) (head i ()) = head i ()

namespace Stroke

variable {k : l.Tack} (x : Stroke k)

def dial : Dial k := x.head.along (noteK p)

def turn (j : ℕ) :=
  Gauge.map (Witt.frob ^ j).toRingHom x.head.u

lemma zero : x.turn 0 = x.head.u := by rw [turn, pow_zero]; ext; rfl

lemma succ (j) : Gauge.map Witt.frob.toRingHom (x.turn j) = x.turn (j+1) := by
  rw [turn, turn, pow_succ']
  ext; rfl

lemma full : x.turn (l.lap k.e) = x.head.u := by
  rw [turn, Strip.u_along]
  congr 1
  funext; exact x.fixed _

lemma hops (r) : x.turn (k.hops r) = x.turn (l.bearing k.e r.e) := by
  rw [Tack.hops]; split
  · rename_i h
    obtain ⟨h, rfl⟩ := h
    rw [full, Tack.aft, h]
    simp [l.bearing_self, zero]
  · rfl

def span (e) :=
  if k.quay = l.above e then x.turn (l.bearing k.e e) else 1

lemma span_frob (e) :
    Gauge.map Witt.frob.toRingHom (x.span e) = x.span (l.perm e) := by
  rw [span, span, l.above_perm_lap]
  split
  case isFalse => exact map_one _
  rename_i h
  rw [succ]
  by_cases eq : l.perm e = k.e
  · rw [eq, l.bearing_self, zero, show e = l.perm.symm k.e from by rw [← eq]; simp, l.bearing_lap, full]
  · rw [l.bearing_succ h eq]

def bank : l.J :=
  J.mk (Gauge.map Laurent.of (Gauge.gatherParts x.span)) (by
    apply Gauge.portion_ext; intro e
    rw [Gauge.portion_shiftMap, Gauge.portion_map, Gauge.portion_map,
      Gauge.portion_gather, Gauge.portion_gather]
    conv => rhs; rw [← l.perm.apply_symm_apply e, ← span_frob]
    ext
    exact laurent_frob_of _)

lemma unit : x.bank ∈ J.unit _ _ _ _ := by
  rw [J.mem_unit, Gauge.bounded_zero_iff]
  exact ⟨_, rfl⟩

lemma view_portion (e) :
    Gauge.portion e (view x.bank) = Gauge.map Laurent.of (x.span e) := rfl

lemma here :
    Gauge.portion k.e (view x.bank) = Gauge.map Laurent.of x.head.u := by
  rw [view_portion, span, ite_eq_left rfl, l.bearing_self, zero]

lemma away {e} (h : l.above e ≠ k.quay) :
    Gauge.portion e (view x.bank) = 1 := by
  rw [view_portion, span, ite_eq_right (Ne.symm h), map_one]

lemma note_turn (j) :
    Gauge.map (noteK p) (x.turn j) = Gauge.map (Witt.frob ^ j).toRingHom x.dial.u := by
  have h (v) : noteK p ((Witt.frob ^ j) v) = (Witt.frob ^ j) (noteK p v) := by
    induction j with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change noteK p (Witt.frob ((Witt.frob ^ j) v)) = Witt.frob ((Witt.frob ^ j) (noteK p v))
      rw [← ih]
      exact WittVector.ext (fun i => map_pow (CpUnram.resLift p) (((Witt.frob ^ j) v).coeff i) p.val)
  rw [turn, dial, ← Strip.u_along]
  funext e; apply Units.ext; funext i j; exact h ((x.head.u e).val i j)

lemma voice (r : l.Tack) : Gauge.portion r.e (l.field.gauge x.bank) =
    if k.quay = r.quay then
      Gauge.map (algebraMap (WI p) (WR p)) (Gauge.map (Witt.frob ^ (k.hops r : ℤ)).toRingHom x.dial.u)
    else 1 := by
  rw [gauge_voiceJ, Gauge.portion_map, view_portion,
    ← Gauge.map_comp_apply, voiceJ_of, Gauge.map_comp_apply, span]
  unfold Tack.quay
  split
  · rw [← hops, note_turn, zpow_natCast]
  · rw [map_one, map_one]

end Stroke

def rowlock {k : l.Tack} (x : Stroke k) : l.J :=
  a.axle w * x.bank⁻¹ * (a.axle w)⁻¹

lemma rowlock_port {k} (here : w.Here k) (x : Stroke k) (r : l.Tack) :
    Gauge.portion r.e (l.field.gauge (a.rowlock w x)) = a.flag x.dial r := by
  simp only [rowlock, map_mul, map_inv, x.voice, flag]
  split
  · rename_i eq
    change k.quay = l.above r.e at eq
    rw [voice_axle, ← eq, here]
  · simp

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
