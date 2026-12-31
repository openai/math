module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Dais
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Radio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitAPI.Circuit

/-!
# Dais existence given aperture, projection and raw chip actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN Thick ArithmeticGeometry.Langlands.Adic Filter

variable [Env] [LiftGeo.SolidAPI] {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  {S : LMS.Stage C n} {W : World kit V} {F} (L : Lift W S F)
  {v : V} {δ : ℝ}
  {gs : ℕ → Geo finiteKit} [∀ i, Control (gs i)] [∀ i, Split (gs i)]
  (m : GeoLimit gs (W.loc v)) (chip : ∀ i s, WChip (gs i) p .base s)

/-- Passive part. -/
def Runs (d : Dais S δ v p) : Prop :=
  ∀ {k T} (u : S.Ruler k T), Nonempty ((d.station u).Runtime L (u.loc v) m chip)

theorem runs [ParallelPlus] [WorldLaw W]
    {gs' : ℕ → Geo finiteKit} [∀ i, IsCone (gs' i)]
    (m' : GeoLimit gs' W.gen)
    (raw : ∀ i A, (gs' i).rate A = logCard A)
    (loc : ∀ i A, (gs i).rate A = logCard A)
    (pos : 0 < δ) :
    ∃ d : Dais S δ v p, Runs L m chip d := by
  choose R D h using fun k T (u : S.Ruler k T) =>
    ParallelPlus.recorder L m' raw u.gen
      (fun x hx => by rw [u.d,hx]; simp)
      pos v (u.loc v) (u.solar v) m loc chip
  exact ⟨⟨fun u => R _ _ u,fun u => D _ _ u⟩,fun u => h _ _ u⟩

variable {L m chip}
  [CircuitAPI] [LMS.CenterAPI.{0}] [Rack.DeleteAPI.{0,0}] [Rack.LimitAPI]

theorem Runs.ready {d : Dais S δ v p} (run : Runs L m chip d)
    {K : GField} {a : Nat.Primes} {b : Jets.Projection (W.loc v) K a}
    {adm : ∀ i, Jets.Admissibility p (gs i)} {ρ : Gp p → K.G}
    (travel : b.Travels m adm ρ)
    (beam : ∀ i, BeamOK (chip i) (adm i))
    (expose : ∀ {d' : Drift p} {q : d'.Trial} (s : Shot q),
      ∃ c, Aperture s m (L.loc v) adm c) :
    d.Ready L b ρ := by
  intro Ω _ _ r
  obtain ⟨s, hs⟩ := capture ρ r (fun z _ => CircuitAPI.partition _ z _)
  obtain ⟨c,hc⟩ := expose s
  refine ⟨s, ?_⟩
  filter_upwards [hc.strings (r := r) travel hs.active] with D hD
  intro k T u
  obtain ⟨c',h⟩ := c.stretch (u.loc v)
  obtain ⟨P⟩ := run u
  exact ⟨c',fun Ξ _ _ => P.ticket beam hc h hs Ξ,fun z hz => h (hD z hz)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
