module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Tadpoles swimming in tandem

`Tandem` is like a `Swarm`, but

* Its slots can be grouped into two parts. In each part we can choose
  markers independently (**including low**). In particular there may
  be no marker for the whole.
* Use a length instead of an auxiliary-mass budget.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Filter
open scoped Topology

variable {I : Type} {M : Machine I}

abbrev HasRoom (U : UFrame I) (p : Lamps M) (a : Batch M.N) :=
  ∃ c : ℝ, ∀ᶠ i in U.f, len _ (glow p a i) ≤ c

def Shard (s : Station I) (S : Finset ℕ) (a : Batch M.N) :=
  ∀ᶠ i in s.U.f, ∀ j, ∃ m,
    (s.K i).Marked ((word ((a i).term j)).onSlots S) m ∧
    m.slots = (s.F.onSlots S).slots ∧
    (s.onSlots S).Gate m

structure Tandem (s : Station I) (p : Lamps M) (S T : Finset ℕ)
    (x : Qty) (a : Batch M.N) : Prop extends Shoal s x a where
  white : s.F.White x
  left : Shard s S a
  right : Shard s T a
  holds : HasRoom s.U p a

/-- Length-calibration contract at **all** white widths. -/
structure Calories (s : Station I) (p : Lamps M) (vol : Qty → ℝ) : Prop where
  pad : s.pad = 0
  scale : ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => (p i).eye.scale) s.U.f (𝓝 c)
  pos {x} : s.F.White x → 0 < vol x
  iff {x} {a : Batch M.N} {m : Stamping a} {c : ℝ} :
    Shoal s x a → s.F.White x → m.Valid s →
      (Tendsto (m.mass s) s.U.f (𝓝 c) ↔
        Tendsto (fun i => len _ (glow p a i)) s.U.f (𝓝 (c * vol x)))

variable {s : Station I} {p : Lamps M} {vol : Qty → ℝ} {S T : Finset ℕ}
variable {x : Qty} {a : Batch M.N} {m : Stamping a}

lemma Tandem.symm (h : Tandem s p S T x a) : Tandem s p T S x a :=
  ⟨h.toShoal, h.white, h.right, h.left, h.holds⟩

lemma shard (h : m.Valid s) (S : Finset ℕ) : Shard s S a := by
  filter_upwards [h] with i hi j
  obtain ⟨v, w, r⟩ := hi j
  refine ⟨_, Slots.mark v S, ?_, fun l => r (l.mono (Face.onSlots_subset ..))⟩
  change (m i j).slots ∩ S = _
  rw [w, Face.slots_onSlots]

namespace Calories
variable (k : Calories s p vol)
include k

lemma of_hasRoom (h : Shoal s x a) (w : s.F.White x) (v : m.Valid s)
    (r : HasRoom s.U p a) : Floats s x m where
  toShoal := h
  white := w
  valid := v
  bound := by
    have t := tendsto_bounded r (.of_forall fun i => (len _).nonneg _)
    set y := limUnder s.U.f (fun i => len _ (glow p a i))
    apply bounded_above (c := y / vol x)
    rw [k.iff h w v, div_mul_cancel₀ _ (k.pos w).ne']
    exact t

lemma hasRoom (h : Swarm s x a) : HasRoom s.U p a := by
  obtain ⟨m, v⟩ := h.floats
  have t := tendsto_bounded v.bound (.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le)
  exact bounded_above ((k.iff h.toShoal h.white v.valid).mp t)

lemma tandem (h : Swarm s x a) (S T) : Tandem s p S T x a := by
  obtain ⟨m, v⟩ := h.floats
  exact ⟨h.toShoal, h.white, shard v.valid S, shard v.valid T, k.hasRoom h⟩

end Calories

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
