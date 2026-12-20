module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.SeedExchange
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Single

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Kite

open Filter Analytic

variable (k : Kite) {D u v : ℝ}

/-- Lag coefficient for seed. -/
def lag (K : Type) [Field K] [NumberField K] (D : ℝ) :=
  (3 * D + rdLog K + 20) * log (3*k.base.L/k.r)

theorem lag_pos (d : 1 ≤ D) : 1 ≤ k.lag K D := by
  unfold lag
  lcash only [d]

theorem affordable (d : 1 ≤ D) : 12 * log (3/k.base.p) ≤ k.lag K D := by
  have i : log (3/k.base.p) ≤ log (3*k.base.L/k.r) := by lcash only
  have j : 0 ≤ log (3*k.base.L/k.r) := by lcash only
  unfold lag; cash only [d,i,j]

theorem widening (lo : 0 ≤ u) (mid : u < v) (hi : v ≤ 2) :
    Gap (k.wing u) (k.wing v) (k.r*(v-u)) := by
  obtain ⟨l,r⟩ := k.gap lo mid.le hi
  exact ⟨rfl,rfl,rfl,by lcash only [mid],by cash only [lo,mid,hi],l.le,r.le,
    by cash only [(k.increase lo mid.le hi).2]⟩


theorem budget (d : 1 ≤ D) (lo : 0 ≤ u) (mid : u < v) (hi : v ≤ 2) :
    delay (k.wing u) D (k.r*(v-u)) + rdLog K + 20 ≤ k.lag K D * log (8/(v-u)) := by
  rw [delay,k.L,lag]
  have a : 1 ≤ log (8/(v-u)) := by lcash only [lo,mid,hi]
  have b : 1 ≤ log (3*k.base.L/k.r) := by lcash only
  have i : log (2*k.base.L/(k.r*(v-u))) ≤ log (3*k.base.L/k.r) + log (8/(v-u)) := by
    lcash only [mid]
  generalize log (3*k.base.L/k.r) = x, log (8/(v-u)) = y at *
  have j : x + y ≤ 2*x*y := by cash only [a,b]
  have n : 1 ≤ x*y := by cash only [a,b]
  cash only [n,i.trans j,d]

theorem seed [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Gaussian P] [Harvest P]
    [Destruction P] {ι : K →+* F} (gate : Encoder.SeedGate P ι D) (d : 1 ≤ D) :
    LP.Seed (k.region P ι) (k.starting K) (k.lag K D) := by
  have h : Tendsto (fun w : ℝ => w/k.base.L) atTop atTop :=
    tendsto_id.atTop_div_const (by lcash only)
  filter_upwards [Wing.bounds P ι k.base.m,h.eventually (Wing.bounds P ι 1),
    h.eventually (k.low P ι),h.eventually (broad K)] with w high low start big
  refine ⟨fun v => (k.wing v).low.lot P ι (w/k.base.L), ?_,?_,?_⟩
  · exact ⟨w/k.base.L, fun u _ => ⟨high (k.wing u) rfl, (k.wing u).zero P ι w⟩⟩
  · intro v hv
    obtain ⟨l,mem,x,e⟩ := start v hv
    exact ⟨low _ rfl,l,mem,x,e.trans (k.affordable d)⟩
  · intro u hu v hv
    exact (k.widening hu.1 hv.1 hv.2).exchange gate d
      (k.budget d hu.1 hv.1 hv.2) (by cash only [hv.1]) big w (by rw [k.L]; lcash only)

end Kite

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
