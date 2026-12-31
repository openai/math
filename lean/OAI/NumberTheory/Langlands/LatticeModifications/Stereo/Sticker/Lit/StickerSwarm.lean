module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Positive sticker usages

An ordinary sticker with any auxiliary giving bounded length is a calibrated swarm.
No regularity of its tokens is required for these results.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Lit

open PIT Supply Cuisine Filter
open scoped Topology

variable {I : Type} {M : Machine I}
variable {a : Sticker I} {s : Station I}
variable (h : a.Lit s)
include h

lemma shoal (E : Battery M) :
    Shoal s a.fare (.word a.bag E) where
  width := ⟨_, h.width, .of_forall fun i j => by
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl, rfl⟩⟩
  allowed := by rw [Batch.use_word]; exact h.allowed
  spare := by rw [Batch.use_word]; exact h.roleSpare

lemma badged (E : Battery M) :
    PIT.Badge s (.word a.bag E) a.mark := by
  filter_upwards [h.marked, h.forMark, h.gate] with i m n g
  exact ⟨fun j => by rw [Batch.word_term]; exact m.1, n, g⟩

variable {vol : Qty → ℝ} {p : Lamps M} (k : Calories s p vol)
variable (E : Battery M)
include k

lemma swarm (hr : HasRoom s.U p (.word a.bag E)) :
    Swarm s a.fare (.word a.bag E) :=
  k.swarm (h.shoal E) h.white
    ((h.badged E).mono fun _ b j => ⟨_, b.1 j, b.2.1.1, b.2.2⟩) hr

lemma mass_iff (c : ℝ) :
    Tendsto (fun i => (M.bench i).rank (E i) * s.unit a.mark i) s.U.f (𝓝 c) ↔
    Tendsto (fun i => len _ (glow p (.word a.bag E) i))
      s.U.f (𝓝 (c * vol a.fare)) := by
  rw [← k.iff_badge (h.shoal E) h.white (h.badged E)]
  simp

lemma mass_tendsto (hr : HasRoom s.U p (.word a.bag E)) :
    ∃ c, Tendsto (fun i => (M.bench i).rank (E i) * s.unit a.mark i) s.U.f (𝓝 c) := by
  let d := limUnder s.U.f (fun i => len _ (glow p (.word a.bag E) i))
  refine ⟨d / vol a.fare, (h.mass_iff k E _).mpr ?_⟩
  rw [div_mul_cancel₀ _ (k.pos h.white).ne']
  exact tendsto_bounded hr (.of_forall fun _ => (len _).nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Lit
