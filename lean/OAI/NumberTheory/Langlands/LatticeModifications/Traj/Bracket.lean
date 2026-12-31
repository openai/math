module

public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
public import OAI.NumberTheory.Langlands.Digit.Warm

/-!
# Brackets and their warm endpoints

The shell conditions we use to make Sweep and similar experiments
activate. Cf. Paper 4.

* `E`: full precision environment for the endpoints.
* `F`: a coarser environment whose top and bottom bases are thick.
* At some (possibly very short) positive duration, both the high and
  low paths are in bounds at `F`.

The actual endpoints are squeezed between these high and low paths
in emitter order and between the temperature caps 0 and Duration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Traj

open Compression EN Digit ArithmeticIntersections.Meters

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Env
variable (E : Env p ι)

structure Bounds (T : Traj p ι) (t : ℝ) : Prop where
  eq : E.Λ = T.Λ
  bounds : Fr.Bounds E.g E.b T.M t

structure Thick (K : ℝ) : Prop where
  top : (E.Λ.atP E.g).Thick K
  bot : (E.Λ.atP E.b).Thick K

abbrev Small (m : Micro) := E.Thick m.coarse

/-- A pair of comparison paths good at coarse precision. -/
def Bracket (K : ℝ) (lo hi : ℝ → Fr p ι) : Prop :=
  ∃ (F : Env p ι), E.Finer F ∧ F.Thick K ∧
    ∃ s > 0, Fr.Bounds F.g F.b lo s ∧ Fr.Bounds F.g F.b hi s

/-- An endpoint on `E`, between the given paths in emitter order.
`lo` has lower cost (larger submodule); `hi`, higher (smaller). -/
structure Fits (lo hi : ℝ → Fr p ι) (t : ℝ) (x : E.Shell) : Prop where
  nonneg : 0 ≤ t
  window : E.geom.Window 0 t x
  lo_bounds : Fr.Bounds E.g E.b lo t
  hi_bounds : Fr.Bounds E.g E.b hi t
  lo_gap : E.geom.gap x (E.path lo t) = 0
  hi_gap : E.geom.gap (E.path hi t) x = 0

abbrev WarmPair := Warm p E.Rel

/-- A working warm experiment for one trajectory. Bounds and readiness
are spelled out for convenience; readiness need only reference *one*
trajectory (e.g. before a `See` identification). -/
structure HoldsAt (K : ℝ) (T : Traj p ι) (x : E.WarmPair)
    (G t s : ℝ) : Prop where
  bounds : E.Bounds T t
  ready : x.Ready E.base G t s (E.path T.M t)
  fits : ∃ lo hi, E.Bracket K lo hi ∧ E.Fits lo hi t x.upper ∧ E.Fits lo hi s x.lower

abbrev Holds (m : Micro) := E.HoldsAt m.coarse

variable {E} {T : Traj p ι} {t s G G' K : ℝ}

lemma HoldsAt.mono {x} (h : E.HoldsAt K T x G t s) (hG : G ≤ G') :
    E.HoldsAt K T x G' t s :=
  ⟨h.bounds, h.ready.mono hG, h.fits⟩

lemma Bounds.ok (h : E.Bounds T t) : E.Ok := h.bounds.le

lemma Fits.ok {lo hi x} (h : E.Fits lo hi t x) : E.Ok := h.lo_bounds.le

lemma Bounds.played_eq [PlayedAPI]
    {M : Lab finiteKit} {H : Geo finiteKit}
    {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M}
    (h : E.Bounds T t) (hP : Player P w) (hz : z.Valid) (ht : 0 ≤ t) :
    played P z T.Λ T.M t = E.run P z t (E.path T.M t) := by
  rw [← h.eq]
  exact (hP.play ι).played_eq E hz ht h.bounds

lemma Bounds.test (h : E.Bounds T t) (k : E.Thick K) : T.Test t K :=
  ⟨_, _, h.bounds, h.eq ▸ k.top, h.eq ▸ k.bot⟩

end Env

lemma Test.bounds {T : Traj p ι} {t K} (h : T.Test t K) :
    ∃ E : Env p ι, E.Bounds T t ∧ E.Thick K := by
  obtain ⟨g,b,h,hg,hb⟩ := h
  exact ⟨⟨T.Λ,g,b⟩, ⟨rfl,h⟩, hg, hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Traj
