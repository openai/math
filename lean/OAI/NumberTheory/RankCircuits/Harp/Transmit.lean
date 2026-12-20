/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Channel
public import OAI.NumberTheory.RankCircuits.Hearth.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele] [z.PitchEngine]

open ScaleSeq Stencil Hearth
variable {r : Row} {t : ℝˢ} {f : Fuel}

theorem broadcast_stem (r) (ht : |t| ≤ clockCap) {s} (hs : Sized s) :
    z.Broadcast (stem z.E r t s) := by
  rw [stem_eq z.E r ht hs]
  exact z.broadcast_chord _ _ _ (by trop [rate_bounds hs z.E r ht])

theorem broadcast_bank (r) (ht : |t| ≤ clockCap) :
    z.Broadcast (bank z.E r t) :=
  Broadcast.sum fun i => z.broadcast_stem r ht (axis_sized i)

theorem broadcast_j (r) (ht : |t| ≤ clockCap) :
    z.Broadcast (j z.E r t) := by
  unfold j
  refine Broadcast.scale ?_ (by rtrop)
  exact Broadcast.add ((z.broadcast_bank r ht).scale (by rtrop))
    (Broadcast.sum fun i => z.broadcast_stem r ht (extra_sized i))

theorem broadcast_ign (r) (ht : |t| ≤ clockCap) :
    z.Broadcast (ign z.E r t) :=
  (z.broadcast_j r ht).add (z.broadcast_pen r)

theorem broadcast_proxy (r) (ht : |t| ≤ clockCap) :
    z.Broadcast (proxy z.E r t) := by
  unfold proxy
  exact Broadcast.add ((z.broadcast_bank r ht).scale (by rtrop)) (z.broadcast_pen r)

theorem broadcast_flash (r) (ht : |t| ≤ clockCap) (i) :
    z.Broadcast (flash z.E r t i) := by
  unfold flash axial
  exact Broadcast.add (Broadcast.add (z.broadcast_stem _ ht (physical_sized _))
    ((z.broadcast_j r ht).scale (by rtrop))) (z.broadcast_pen r)

omit [z.PitchEngine] in
theorem broadcast_total (ok : f.OK) (s : Row → ℝˢ → Score z.E)
    (h : ∀ r t, |t| ≤ clockCap → z.Broadcast (s r t)) :
    z.Broadcast (f.total s) := by
  cases f using Fuel.cases <;> simp at ok ⊢
  · exact h _ _ ok
  · exact Broadcast.add (h _ _ ok.2.1) (h _ _ ok.2.2)

theorem broadcast_fire (ok : f.OK) : z.Broadcast (f.fire z.E) :=
  z.broadcast_total ok _ fun r _ => z.broadcast_ign r

theorem broadcast_mock (ok : f.OK) : z.Broadcast (f.mock z.E) :=
  z.broadcast_total ok _ fun r _ => z.broadcast_proxy r

theorem broadcast_score {d : Tag} (ok : d.OK) : z.Broadcast (d.score z.E) := by
  cases d using Tag.cases with
  | idle => rw [Tag.score_idle]; exact z.broadcast_zero
  | burn f c =>
    obtain ⟨hf,h⟩ := (Tag.ok_burn _ _).mp ok
    rw [Tag.score_burn_of_ok _ _ h]
    unfold BurnOK at h
    exact (z.broadcast_fire hf).scale (by rtrop)
  | pulse r t i =>
    rw [Tag.ok_pulse] at ok
    rw [Tag.score_pulse]
    exact (z.broadcast_flash _ ok _).scale (by rtrop)

end Archive
end OAI.NumberTheory.RankCircuits
