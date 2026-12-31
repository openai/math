module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Awash
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OverDip
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OverRise
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OverSample
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases

/-!
# PG Movement API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}

variable [Serre.Available.{0}] [Loom] {Z : Type} {r : Recipe U (e.lamp m) Z}
variable {S T : Finset ℕ} {x y : Qty} {z : Z} {q δ : ℝ}
variable (h : Awash U p d t m r S T x y)
include h

theorem pg_rise_iff {t' : Twin} {n : L.Records} {s : Recipe U (e.lamp n) Z}
    {w : Qty → Prop}
    (k : Awash U p d t' n s S T x y)
    (f : Rise U t.face m t'.face n)
    (c : RiseCross e t.face m n w r s) (wide : w (x+y)) :
    PG (m.station U t.face) r z S T x y q δ ↔
    PG (n.station U t'.face) s z S T x y q δ :=
  pg_rise h.jac k.jac h.ready.xy k.ready.xy k.drift f c wide

variable {J : Type}

theorem pg_of_calendar
    {L' : Theme J} {e' : Years K L'} {V : UFrame J} {p' : e'.Buttons} {d' : ℕ → ℕ}
    {n : L'.Records} {s : Recipe V (e'.lamp n) Z}
    {b : U.Branch V} {g : Calendar e b e'}
    {a : (g.harbor t.face m n).Plugged} {w : Qty → Prop}
    (k : Ready V p' d' t n)
    (f : g.Match m n) (c : Cross a w r s) (wide : w (x+y)) :
    PG (n.station V t.face) s z S T x y q δ →
    PG (m.station U t.face) r z S T x y q δ :=
  PG.dip a h.jac (Loom.jacquard k h.orient h.wx h.wy)
    (fun i => (lamps_balanced h.ready i).toGood)
    (fun i => (lamps_balanced k i).toGood)
    h.drift (follow_calendar _ f) c wide

theorem pg_of_sample
    {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    {π : (W.bind V).Reindex U}
    {s : ∀ j, Recipe (V j) (rowLamp π e m j) Z}
    {w : Qty → (J → Qty) → Prop} {f g : J → ℝ}
    (c : SampleCross π e t.face m w r s)
    (wide : w (x+y) (fun _ => x+y))
    (hf : Tendsto f W.f (𝓝 q)) (hg : Tendsto g W.f (𝓝 δ)) :
    (∀ᶠ j in W.f, PG (rowStation π t.face m j) (s j) z S T x y (f j) (g j)) →
    PG (m.station U t.face) r z S T x y q δ :=
  pg_sample π h.jac h.drift hf hg c wide

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
