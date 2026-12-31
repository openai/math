module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reader
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surface
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge.BaulkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Tide solver: derive low crossing, acquisition & lifting laws from Line.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type}
variable {S : Theme I} {x : Years K S} {U : UFrame I} {m : S.Records}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]


private theorem unary {F : Face} {B : Bight (x.harbor U F m) (y.harbor V F n)}
    {f : Feed (x.harbor U F m) (y.harbor V F n) Z}
    (sf : Surface f) (link : ∀ W r r', B.Pass W r r' ↔ f.cross W r r')
    (lend : ULends B) : UDeep f :=
  ⟨sf, fun z l r h => lend z l r ((link ..).mpr h)⟩


variable [Coast] [Line]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ} {t u : Twin}
local notation "X" => x.harbor U t.face m


private theorem span (a : Ready U p s t m) (d : Ready V q s u n)
    {B : Bight X (y.harbor V u.face n)}
    {f : Feed X (y.harbor V u.face n) Z}
    (sf : Surface f) (link : ∀ W r r', B.Pass W r r' ↔ f.cross W r r')
    (bridge : Nonempty (Bridge B))
    (haul : Hauls t u B) :
    SpanLow t u f where
  toSurface := sf
  lower z z' lo hi l r h :=
    (link ..).mp <| bridge.some.pass_of_baulk a.xy.geo d.xy.geo a.xy.moored l.live
      (r.live.mono lo)
      (haul z z' lo hi (Line.pack a z l) (Line.pack d z' r) ((link ..).mpr h))

section

variable {B : Bight (x.harbor U t.face m) (y.harbor V t.face n)}
variable {f : Feed (x.harbor U t.face m) (y.harbor V t.face n) Z}

section

variable (a : Ready U p s t m) (d : Ready V q s t n)
  (G : Bridge B) (haul : Hauls t t B) (lend : Lends t B)
  {σ τ : Strait t} (z : σ.Zone τ)
  {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z}

include a d G haul lend z

private theorem source (l : Hot τ m r) (j : Active σ n r')
    (h : B.Pass τ.Wide r r') :
    ∃ v, Active σ m v ∧ Meets (m.station U t.face) τ.Wide r v ∧ B.Pass σ.Wide v r' := by
  have jh := j.mono z.covers
  have k : Kept τ m r :=
    (lend z.hi l.live (Async.switching l.wavy) jh.live jh.switching h).mpr jh.kept
  obtain ⟨v,e,send,swap,rule⟩ := Line.expand a z l k

  have pv : B.Pass τ.Wide v r' := by
    intro _ _ _ _ _ _ _ wh u w t
    rw [← e wh u t]
    exact h wh u w t
  have b : Baulk B σ.Wide v r' :=
    haul z z (fun _ => id) (fun _ => id) rule (Line.pack d z j.level) pv

  have live := G.live_left_of_baulk a.xy.geo d.xy.geo b (fun _ w => w.1)
    a.xy.punt send swap j.live
  have low : B.Pass σ.Wide v r' :=
    G.pass_of_baulk a.xy.geo d.xy.geo a.xy.moored live j.live b
  exact ⟨v,⟨live,(lend z.lo live swap j.live j.switching low).mpr j.kept,swap⟩,e,low⟩

private theorem target (l : Active σ m r) (j : Hot τ n r')
    (h : B.Pass τ.Wide r r') :
    ∃ v, Active σ n v ∧ Meets (n.station V t.face) τ.Wide r' v ∧ B.Pass σ.Wide r v := by
  have lh := l.mono z.covers
  have k : Kept τ n r' :=
    (lend z.hi lh.live lh.switching j.live (Async.switching j.wavy) h).mp lh.kept
  obtain ⟨v,e,send,swap,rule⟩ := Line.expand d z j k

  have pv : B.Pass τ.Wide r v := by
    intro _ _ _ _ _ _ _ wh u w t
    have u' := G.ship a.xy.geo d.xy.geo u (G.has (a.xy.geo.sound u) w)
    rw [← e wh u' t]
    exact h wh u w t
  have b : Baulk B σ.Wide r v :=
    haul z z (fun _ => id) (fun _ => id) (Line.pack a z l.level) rule pv

  have live := G.live_right_of_baulk a.xy.geo d.xy.geo b (fun _ w => w.1)
    d.xy.punt send swap l.live
  have low : B.Pass σ.Wide r v :=
    G.pass_of_baulk a.xy.geo d.xy.geo a.xy.moored l.live live b
  exact ⟨v,⟨live,(lend z.lo l.live l.switching live swap low).mp l.kept,swap⟩,e,low⟩

end

private theorem deep (a : Ready U p s t m) (d : Ready V q s t n)
    (sf : Surface f) (link : ∀ W r r', B.Pass W r r' ↔ f.cross W r r')
    (bridge : Nonempty (Bridge B))
    (haul : Hauls t t B) (lend : Lends t B) :
    Deep t f where
  toSpanLow := span a d sf link bridge haul
  keep z l u r v c := lend z l u r v ((link ..).mpr c)
  gain_on_source z l r c := by
    obtain ⟨v,s,e,k⟩ := source a d bridge.some haul lend z l r ((link ..).mpr c)
    exact ⟨v,s,e,(link ..).mp k⟩
  gain_on_target z l r c := by
    obtain ⟨v,s,e,k⟩ := target a d bridge.some haul lend z l r ((link ..).mpr c)
    exact ⟨v,s,e,(link ..).mp k⟩

end

public theorem solver_of_line : Solver where
  lens a d e repl h Z _ :=
    deep a d (surface_lens a.xy d.xy e h Z) (Bight.lens_pass h)
      (bridge_lens a.xy d.xy e h) (Line.lens a d e repl h).1 (Line.lens a d e repl h).2
  ulens a d e repl h Z _ :=
    unary (surface_lens a d e h Z) (Bight.lens_pass h) (Line.ulens a d e repl h)
  rise a d e Z _ :=
    deep a d (surface_rise a.xy d.xy e Z) (Bight.rise_pass _ _ _ _ _ _)
      (bridge_rise a.xy d.xy e) (Line.rise a d e) (Line.lend_rise a d e)
  urise a d e Z _ :=
    unary (surface_rise a d e Z) (Bight.rise_pass _ _ _ _ _ _) (Line.urise a d e)
  enlarge a d e Z _ :=
    span a d (surface_rise a.xy d.xy e Z) (Bight.rise_pass _ _ _ _ _ _)
      (bridge_rise a.xy d.xy e) (Line.rise a d e)
  sample_low := Line.sample

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
