module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career

/-!
# Recover the issue at an audited appointment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Almanac Filter _root_.Topology OrderDual Anchor Supply
variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} [GenericKit.{0}]
  {I : Type} {U : UFrame I} {W : I → WireSys B.N}

/-- Recover splitting at the remote representatives themselves. -/
lemma Almanac.Diary.Good.split {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
    {b : Banner l a} {s : I → Shipment} {D : Diary o b W s}
    {g c μ} (h : D.Good U g c μ) (p : Plaque S → Dispatch S W s) (e : ∀ Ω, D.Reads U Ω (p Ω)) :
    ∃ x, (∀ Ω, (meter S W s U g).Tracks (p Ω) (x Ω)) ∧ Mask.Split x (budget (μ/c)) := by
  choose x tr eq using fun Ω => (h.reads_iff _).mp (e Ω)
  have r : Rail (D.cash U g) c := h.calib.rail
  have sp : Mask.Split (D.cash U g ∘ x) (budget μ) := by
    simp only [Function.comp_def,eq]
    exact h.redeemed.fg.toSplit
  exact ⟨x,tr,fun _ _ l => r.le_iff.mp (sp.mono l),fun Ω t =>
    r.injective ((r.finset_sup ..).trans (sp.split Ω t)),fun Ω =>
    (mul_le_mul_iff_left₀ r.pos).mp <| by
      rw [← r.rank,budget,div_mul_eq_mul_div,div_mul_cancel₀ _ r.pos.ne']; exact sp.bound Ω⟩

namespace Stereo.Career

open Emission Cuisine Tide

variable {g : Foundry B S} {s : g.Shop} {K : Career s U W}
  [Serre.Available.{0}]
  [Lander.PrintedKit]
  {t : Buoy I B.N.op} {m : ℝ}

abbrev Meets (K : Career s U W) (t : Buoy I B.N.op) :=
  ∀ i (p q : (K.radio t i).cut), (K.radio t i).seal (p ⊔ q) =
    (K.radio t i).seal p ⊓ (K.radio t i).seal q

abbrev EarnsMass (K : Career s U W) (t : Buoy I B.N.op) (m : ℝ) :=
  Tendsto (fun i => (K.years i).rank (t.aux i) * K.st.unit t.mark i) U.f (𝓝 m)

omit [GenericKit] [Serre.Available] in
lemma Runs.epi (h : K.Runs) (v : t.Valid K.lot) :
    ∀ᶠ i in U.f, (K.radio t i).shot.feed.Epic := by
  filter_upwards [h.keyed, h.sound, v.focal.allowed.valid, v.focal.plain] with i k r u pl
  apply Shot.feed_epic
  obtain ⟨g,e⟩ := ((k.quotes r).bill u pl).1.split
  suffices (((K.radio t i).shot.eval.map g).seq (K.radio t i).shot.barrel).Epic from
    Mor.Epic.of_seq this
  rw [Shot.barrel,← AF.map_seq]
  erw [e,AF.map_aid]
  exact (Mor.IsIso.aid _).epic

omit [GenericKit] [Serre.Available] in
lemma Runs.true_meter (h : K.Runs) (v : t.Valid K.lot) (a : K.Meets t) (e : K.EarnsMass t m) :
    (K.radio t).TrueMeter U (K.stipend t.toSticker) m := by
  obtain ⟨_,g⟩ := h.metered t v
  refine ⟨⟨g.ok,g.on,g.pos,e.congr' ?_⟩,h.epi v,a⟩
  filter_upwards [h.pos _ v.focal,h.keyed] with i u k
  rw [stipend, Sight.factor,← mul_assoc]
  erw [div_mul_cancel₀ _ u.2.ne', mul_comm]
  exact congrArg _ (k.shiny.rank _)

variable [VelocityKit.{0}]

theorem Resonates.recover {M : Meeting S W} {w ν k} (h : K.Resonates M w ν k)
    (v : t.Valid K.lot) (wi : w t.fare) (a : K.Meets t) (e : K.EarnsMass t m)
    {c} (g : (K.diary M t.toSticker).Good U (K.stipend t.toSticker) c (ν t.fare))
    (r : Revenue (k.k t) (fun Ω => m * budget (ν t.fare / c) Ω))
    {Ω p} (l : K.Reads M t.toSticker Ω p) (b : (K.radio t).Domain) :
    ((K.radio t).table U).vote b = k.k t Ω ↔
      Tendsto (fun i => rdist ((K.radio t i).shot.feed.pull (b i)) ((K.radio t).glow p i))
        U.f (𝓝 0) := by
  classical
  let P := Function.update (K.issue M t.toSticker) Ω p
  have reads (Ω') : K.Reads M t.toSticker Ω' (P Ω') := by
    by_cases eq : Ω' = Ω
    · subst Ω'; simpa [P]
    · rw [show P Ω' = _ from Function.update_of_ne eq ..]
      exact h.reads ⟨wi,v.focal⟩ _
  obtain ⟨x,u,s⟩ := g.split P reads
  rw [show p = P Ω by simp [P]]
  exact (h.runs.true_meter v a e).recovers u s (h.voices t wi v P reads) r Ω b

end Stereo.Career
end OAI.NumberTheory.Langlands.LatticeModifications
