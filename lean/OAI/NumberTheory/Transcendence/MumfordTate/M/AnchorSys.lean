module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Deck
import OAI.NumberTheory.Transcendence.MumfordTate.M.ShadowSub

/-!
# Realization at the anchor

The shadow of realized cohomology at the anchor of a weak premeasurement,
in the coordinates given by a capsule, is the system measuring it.
It is geometric and read by the same rule as its universal counterpart.
It realizes the integral representation and the levels supplied by
any compatible étale route data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Deck

open Matrix Groups Deep Arith.Local Betti Curves

local notation "s₀" => algebraMap ℚ ℂ
local notation "s'" => algebraMap qbar ℂ

variable [StiffGeometry]
variable {pp : PP} {geo : GeoPred} {t : Sys ⊥ Unit} (D : Deck pp geo t)
  {S : Setup} (r : S.Capsule (gl1 t.P).val) {p : Nat.Primes}

abbrev anchor : Sys ⊥ S.indices := D.rat.obj (@r.d).here

abbrev sys : Sys ⊥ S.T := shadowSys (D.anchor r)

lemma period : (D.sys r).P = r.H.core.P := by
  rw [sys, shadowSys_P, anchor, FrameRule.obj_P, (@r.d).here_period]
  exact (r.H.good _).shadow_eq

lemma flag : IsFlag (D.anchor r).P.val := by
  rw [anchor, FrameRule.obj_P, (@r.d).here_period]
  exact (r.H.good _).flag

lemma tblock_P : (glDual (D.sys r).P).val = r.H.dualP.val := by
  rw [D.period, r.H.core_P, glDual_glDual]

variable [Cell.Frames.Existence]

lemma anchor_reads : RSys.Reads (D.rat.reader s₀) S.universal (D.anchor r) := by
  rw [Setup.universal, ← (@r.d).here_b]
  exact D.natural.reads .rat (@r.d).here

lemma reads : RSys.Reads (D.rat.reader s₀) S.univ (D.sys r) :=
  shadowSys_reads (D.anchor_reads r) (D.flag r)

lemma casts (h : S.Stable) : Casts (D.anchor r) :=
  h.casts.of_reads (D.anchor_reads r) (D.flag r)

lemma geometric_sys (h : S.Stable) : geo ⊥ (D.sys r) := by
  rw [D.geometric]
  exact (D.casts r h).closed D.rat.closed (D.rat.geometric_rat (@r.d).here)

lemma realizes (g : Setup.RoutePack r p) :
    Realizes (D.sys r) r.H.core g.D.rho where
  period := D.period r
  rho ℓ σ := by
    rw [RSys.rho, ← (D.reads r).inl]
    apply g.accompanies
    rw [(D.anchor_reads r).inl, anchor, RSys.T_et, D.et, (@r.d).here_b]
  continuous := g.D.continuous_rho
  levels := g.layers.levels

end OAI.NumberTheory.Transcendence.MumfordTate.M.Deck
