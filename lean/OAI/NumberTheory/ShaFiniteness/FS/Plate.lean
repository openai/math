module

public import OAI.NumberTheory.ShaFiniteness.FS.BAction
public import OAI.NumberTheory.ShaFiniteness.FS.Menu
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC
public import OAI.NumberTheory.ShaFiniteness.FS.Flow

/-!
# Slot plate

One slot of a basic square. We allow arbitrary mass and also
modification at active places (such a plate needn't satisfy all
of `Plate.Full`). A plate has horizontal bundles for every signed
width and an action of the rational branch ring. Its two systems
of lattices, each independent of width, are called canonical
and enlarged ("full separation") respectively.

Calibration means that at a horizontal place over q, on a
power-stable cut, the index loss under the action of one unit
of q-power is ν/μ times length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.RankCircuits.Square.Stamp

def err (s : Stamp) (q : Nat.Primes) : ℝ := s.t * Real.log q.val / s.a

def lo (s : Stamp) (q : Nat.Primes) (d : ℝ) : ℝ :=
  min (d/s.a) (d/s.b) - s.err q

def ram (s : Stamp) (D : OAI.NumberTheory.ShaFiniteness.Script) (q : Nat.Primes) : ℝ :=
  6 * s.t * OAI.NumberTheory.RankCircuits.diffLog D.K q / s.a

end OAI.NumberTheory.RankCircuits.Square.Stamp

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)

/-- Data preliminary to calibration. -/
structure Board (D : Script) (W : WC D.wt) (s : Stamp) extends toFace : W.Face, BAction D toFace.obj where
  coat (w : ℝ) : W.Coat toFace
  enf (u : FinPlace D.K) : (loc u).Lat
  enf_fin : ∀ᶠ u in Filter.cofinite, enf u = base u
  hot (u : FinPlace D.K) : D.Bop → (loc u).Hom (loc u)
  sync {T : D.Bop} : T.Rat → ∀ w w' u,
    ((coat w).bundle).Sync (coat w').bundle (act T) u (hot u T)
  pow_pos (u) {d} : 0 ≤ d → (hot u (D.lift (D.pow u.1 d))).Sends (base u) (base u)
  pow_lo (u) (d) : (hot u (D.lift (D.pow u.1 d))).Sends (base u) ((base u).down (s.lo u.1 d))

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}

namespace Board

variable (P : Board D W s)

/-- Canonical slot bundle. -/
abbrev can (w : ℝ) : W.Bundle := (P.coat w).bundle

/-- Slot bundle in full separation. -/
abbrev sep (w : ℝ) : W.Bundle := (P.can w).modify P.enf P.enf_fin

abbrev power (u : FinPlace D.K) (d : ℝ) : (P.loc u).Hom (P.loc u) :=
  P.hot u (D.lift (D.pow u.1 d))


theorem hot_one (u) : P.hot u 1 = 1 := by
  apply (P.sync D.rat_one 0 0 u).unique
  rw [P.act_one]
  exact ((P.can 0).spec_id u).sync

theorem hot_mul {T U : D.Bop} (h : T.Rat) (k : U.Rat) (u) :
    P.hot u (T*U) = P.hot u T * P.hot u U := by
  apply (P.sync (h.mul k) 0 0 u).unique
  rw [P.act_mul h k]
  exact (P.sync h 0 0 u).comp (P.sync k 0 0 u)

def flow (u) : (P.loc u).Flow where
  act := P.power u
  zero := by simp [power,D.pow_zero,P.hot_one]
  add x y := by
    rw [power, D.pow_add, map_mul]
    exact P.hot_mul (D.rat_lift (D.rat_pow ..)) (D.rat_lift (D.rat_pow ..)) _
  pos := ⟨_, fun _ => P.pow_pos u⟩

/-- Local power rate. -/
def rate (u : FinPlace D.K) (X : P.obj.Cut) : ℝ :=
  (P.flow u).response (P.red u X)

structure Cal (X : P.obj.Cut) : Prop where
  stable : P.Stable X
  eq (u) : P.rate u X = s.rate * len X

end Board

/-- A slot with calibration of the whole object (also used
after modifying lattices). -/
structure Plate (D : Script) (W : WC D.wt) [W.Sound] (s : Stamp) extends Board D W s where
  calibrated : toBoard.Cal ⊤
  fee_id (w w' : ℝ) :
    (toBoard.can w).Fee (toBoard.can w') toBoard.obj.id
      (max (w - w') 0 * (s.rate * toBoard.obj.vol))
  fee_pow (q) (w w' d : ℝ) (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (toBoard.can w).Fee (toBoard.can w') (toBoard.vert (D.pow q d)) 0
  pow_other (u) {q} (hq : q ≠ u.1) (d) :
    (hot u (D.lift (D.pow q d))).Sends (base u) (base u)
  le_enf (u) : base u ≤ enf u
  ram (u) : (enf u).down (s.ram D u.1) ≤ base u

namespace Plate

variable (P : Plate D W s)

/-- Further requirements on unmodified slots. -/
structure Full : Prop where
  rank_vert {T : D.R} : T.Pure → T.Rat D.n →
    len (P.vert T).range = P.obj.vol * T.rank
  integral {T : D.R} (h : T.Good D.n) (w w' : ℝ) (hc : w + T.cost D.n ≤ w') :
    (P.can w).Fee (P.can w') (P.vert T) 0
  integral_pr (σ : D.Br) (w : ℝ) :
    (P.sep w).Fee (P.sep w) (P.pr {σ}) 0
  enf_maps {T : D.Bop} : T.Rat → ∀ u, T.IntegralAt u.2 →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T : D.Bop} : T.Rat → ∀ u, T.IntegralAt u.2 → T.BlockConst u.2 →
    (P.hot u T).Sends (P.base u) (P.base u)

end Plate

end OAI.NumberTheory.ShaFiniteness
