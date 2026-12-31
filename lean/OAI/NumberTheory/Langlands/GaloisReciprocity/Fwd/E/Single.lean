module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Sensor

/-!
# Singleton dictionary

Always have an engine about any one marker reading (at an attestation).
If both price increment bounds hold, singleton calibration applies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Response

variable {f : Farm P U} {y : f.State} (v : Visit y) {n : ℕ}

namespace Visit

open ArithmeticGeometry.Langlands

variable (a : v.Addr)

def own (z : v.cal.Pane) := (f z.1).stamp (a z.1 z.2)

lemma mesh_own (hf : f.Fit) :
    ∀ᶠ z in v.cal.all, Packet.mesh (f z.1).m (v.own a z) (v.own a z) := by
  filter_upwards [v.tends.eventually hf.often] with z hz using ⟨hz.ok _, by simp⟩

def single : v.cal.Dictionary ℂ 1 where
  basis := .singleton _ _
  row b _ := v.row b a
  factor b _ := v.factor b a (v.own a)

lemma single_valid (hf : f.Fit) : (v.single a).Valid where
  tends b _ := v.lim_factor b (v.mesh_own a hf)
  gram j k := by
    filter_upwards [v.mesh_own a hf, v.tends.eventually f.ready,
      v.tends.eventually v.modest] with z hz hr hm
    obtain ⟨c, hc, hσ, hraw⟩ := hr.self hz
    refine ⟨c, hm _ hc, ?_, hraw _⟩
    simp only [single, Module.Basis.singleton_apply,
      show inner ℂ (1 : ℂ) 1 = 1 by simp, mul_one]
    exact hσ

lemma single_hit (hf : f.Fit) (b) : (v.single a).Hit b (v.row b a) 1 := by
  have ht := (v.single_valid a hf).tends b 0
  refine ⟨_, ht, ?_⟩
  filter_upwards [ht.eventually_ne one_ne_zero] with z hz
  refine ⟨fun _ => 1, fun j => ⟨v.modest_one _, ?_⟩, ?_⟩
  · rw [map_one, show j = 0 from Subsingleton.elim _ _]
    have : ((v.single a).basis.repr 1) 0 = 1 := by
      simp [single]
    rw [this, show orient b 1 = 1 by cases b <;> simp [orient], mul_one, div_self hz]
  · rw [Fin.sum_univ_one, Instrument.red, map_one, Word.red_one, one_smul]
    rfl

theorem singleton [Realizable] (hf : f.Fit) (hv : v.Good) (hn : 2 ≤ n) :
    ∃ c : Cast v n ℂ, c.Focus a 1 := by
  obtain ⟨r⟩ := (Realizable.package ..).realization (hf.valid hv)
    (by simpa) (v.single_valid a hf) (wireLevel n)
  exact ⟨⟨_, _, r, hf.valid hv⟩, v.single_hit a hf⟩

end Visit

namespace Cast.Focus

variable {v} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

lemma wake [Theory] (hn : 2 ≤ n) {c : Cast v n M} {a : v.Addr} {m}
    (hc : c.Focus a m) (hm : ‖m‖ = 1) (cap : ∀ b, v.cal.Cap (level b) b (v.row b a)) :
    c.engine.Wake m := by
  let i : Fin n := ⟨1, hn⟩
  let j : Fin n := ⟨0, by omega⟩
  have hlow : (c.engine.graph .low).TraceGoal m (axis i) :=
    (c.exhibit.trace (hc .low) i).mpr (cap .low)
  have hhigh : (c.engine.graph .high).TraceGoal m (axis j) :=
    (c.exhibit.trace (hc .high) j).mpr (cap .high)
  have move := Theory.response_eq (c.engine.graph .high) m (norm_axis i) (norm_axis j)
  rw [Graph.TraceGoal, ← move] at hhigh
  obtain ⟨cal, -, opp⟩ :=
    Theory.calibrate c.engine.dual (by simpa) hm (norm_axis i) hlow hhigh
  exact ⟨cal, opp _⟩

end Cast.Focus

/-- Dry chart for a medium slot. -/
lemma Farm.Tuned.dry [Realizable] [Theory]
    (hf : f.Fit) (hy : f.Tuned y) (hn : 2 ≤ n) {B} (hb : f.Medium B) :
    ∃ c : Cast (f.dry y B) n ℂ, c.Focus (fun _ a => a) 1 ∧ c.engine.Wake 1 := by
  obtain ⟨c, hc⟩ := (f.dry y B).singleton (fun _ a => a) hf (hf.dry ..) hn
  exact ⟨_, hc, hc.wake hn norm_one (hy.cap hb)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
