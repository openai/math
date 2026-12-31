module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Aperture
public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI

/-!
# Exposure: constructing an aperture

For arbitrary raw admissibility hypotheses admitting adapted actions
with null patching, any shot has an aperture at thickness.
Raw joint families work on finite samples by the capture lemma;
thus they survive the tightened Gaussian lift limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic EN Rack Thick Filter

variable {p : ℕ} [Fact p.Prime] {V : Type} {n : V → ℝ}
  {ws : ℕ → World finiteKit V} {W : World kit V}
  {m : WorldUL family.lens temp ws W}
  {bs : ∀ i, LiftPack (ws i) n} {b : LiftPack W n} (h : LiftPack.JointUL m bs b)
  {v : V} {adm : ∀ i, Jets.Admissibility p ((ws i).loc v)}
  {d : Drift p} {q : d.Trial} (s : Shot q)

include h

theorem exposure (ha : ∀ i, ∃ j, ((bs i).L.loc v).Adapted q.J j ∧
    j.Patch q.J ∧ adm i d q j) :
    ∃ c, Aperture s (m.loc v) (b.L.loc v) adm c := by
  choose j ad patch mem using ha
  choose gs hgs fit using fun i => s.raw ((bs i).L.loc v) (ad i) (patch i)
  obtain ⟨g,hg,app⟩ := h.joint (.loc v) (.of_forall hgs)
  obtain ⟨c,hc⟩ := Conductor.obtain_le hg
  refine ⟨c, fun {A} y z rep tight h0 hz => ?_⟩
  apply hc _
  have key := app (y ∘ s.sample) (fun i => z i ∘ s.sample)
    (fun _ => rep _) (fun _ => tight _) (hz.mono fun i hi =>
      fit i _ (hi.2 _ (mem i)) hi.1)
  convert key using 1
  funext i
  rcases i with _|(_|_)
  · rfl
  · rfl
  · change 0 = (b.L.loc v).map (y (.inr (.inr q.c)))
    rw [h0, LiftGeo.map_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
