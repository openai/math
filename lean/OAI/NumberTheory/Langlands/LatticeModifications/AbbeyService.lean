module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cloister
public import OAI.NumberTheory.Langlands.AbbeyChoir
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Nativity
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-! # Abbey service -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

private lemma widen_aux [Price.InitialAPI] {ι : Type} {L : Lab ι} {V : Venue L}
    (v : V.Staffed) {z y} (hz : z ∈ L.tube) (hy : y ∈ L.tube) {K : ℝ} (hk : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {χ}, V.Funds z K χ → V.Funds y M χ := by
  obtain ⟨s, hs, b⟩ := (mem_tube.mp hy).exists_fitsC (z-y)
  exact ⟨_, mul_pos hk (Real.exp_pos _), fun h => h.cost v.bench
    (L.tube_subset_ctube hy) (L.tube_subset_ctube hz) hs.le b hk.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture XP DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]

variable [Db.Law] {W : Palace S}

structure Vigils (P : Pulp W) : Prop where
  awake : P.Awake
  bright : (W.hall.globe P.seat.dress).Bright
  lengths : AllLengths (W.hall.globe P.seat.dress).H
  curtain : CurtainLaw (W.hall.globe P.seat.dress).H

variable [Law.Calc] [Price.InitialAPI] [BookLaw] [SealLaw]
  [CoreLaw] [TimeLaw] [Service] [DayLaw] [CastLaw] [CanvasLaw] [PIT.NacelleLaw]
  [BoostLaw] [BareLaw] [Theme.GrowLaw] [ShineLaw] [SpreadLaw]
  [RankQuotients.{0}] [TicketKit] [Dust.ChartKit]
  [W.Installed] [W.Equipped]

section
variable {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
    {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
    (h : Vigils P) (ci : U.CI) (ne : G.Nonempty)
    (fit : (P.patch I).Fits ⊤ G P.face i)
    {χ : (P.chapel G i c).C.Obj → ℂ}
    (cre : P.Laud G i c χ ∨ P.Chorus G i c χ)

include h ci ne fit cre

omit [TimeLaw] in
lemma Vigils.refrains :
    Refrains ((W.hall.globe P.seat.dress).accel c P.ask G P.face i) χ := by
  let f := W.hall.globe P.seat.dress
  have := h.lengths
  have := h.curtain
  have r := h.awake.ringing ci ne (fit.pal.1.trans fit.pal.2)
  let T := {y | P.Laud G i c y}
  have gen : ∀ y ∈ T, Refrains (f.accel c P.ask G P.face i) y := by
    rintro y ⟨o, a, _, l, z, _, _, e, score⟩
    have raw := l.pledge h.awake ne U
    exact lantern h.bright ci
      (Loop.backed_of_pledge raw r.once fit) score e
      (Loop.trip c z r fit raw (l.pledge h.awake ne _) (P.echoFlame o U G))
  rcases cre with y | ch
  · exact gen χ y
  · exact Refrains.closed_span ci h.bright (r.once.grown fit) gen ch

lemma Vigils.counts :
    Counts (W.hall.globe P.seat.dress) U G i.data c χ := by
  have := h.lengths
  have r := h.awake.ringing ci ne (fit.pal.1.trans fit.pal.2)
  exact (h.refrains ci ne fit cre).counts h.bright r fit
end

theorem abbey
    (h : ∀ {P : Pulp W}, P.Viable → P.seat.sys.Attained → Vigils P) :
    Abbey W where
  counts v att ci ne fit c := (h v att).counts ci ne fit (.inl c)
  choir v att ci ne fit c := (h v att).counts ci ne fit (.inr c)
  widen := by
    intro P I U G i c z y K v att ci ne fit hz hy hk
    have r := (h v att).awake.ringing ci ne (fit.pal.1.trans fit.pal.2)
    obtain ⟨_, age⟩ := r.once.grown fit
    exact Venue.widen_aux (age.lights c).staffed hz hy hk

omit [TimeLaw] in
theorem nativity
    (h : ∀ {P : Pulp W}, P.Viable → P.seat.sys.Attained → Vigils P) :
    Nativity W where
  returns := by
    intro P I U G i c χ v att ci ne fit cre f x e k j
    have m := h v att
    have r := m.awake.ringing ci ne (fit.pal.1.trans fit.pal.2)
    have t := m.refrains ci ne fit cre
    have := m.lengths
    refine ⟨?_, TFun.hc_abbey_unit _⟩
    exact
      { bright := m.bright
        lengths := m.lengths
        greeting := m.bright.hello
        ring := ⟨_, _, r⟩
        fits := fit
        beckons := (t x k.toCamera).2
        admits := by
          intro y _ l z hz _
          exact (t y l.toCamera).1 z hz }
  bench := by
    intro P I U G i c v att ci ne fit
    have r := (h v att).awake.ringing ci ne (fit.pal.1.trans fit.pal.2)
    obtain ⟨_, age⟩ := r.once.grown fit
    exact ⟨_, (age.lights c).staffed.bench⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
