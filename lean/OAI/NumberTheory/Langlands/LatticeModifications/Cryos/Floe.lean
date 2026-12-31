module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall
public import OAI.NumberTheory.Langlands.UFrame.Branch.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Icicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Locomotive
import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Bora.Vertical

/-!
# Gale by ferry crossing, from width receipts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open _root_.Filter
open Solo Rush Emission Pair Illum _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ArithmeticIntersections Arith Supply DG PIT
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode} {G : Face}

structure Floe (μ : P.Posting pol G c) (n : ℕ) : Prop where
  duty : P.Duty pol
  sub : G ⊆ P.face
  ne : G.Nonempty
  each {y} (hy : G.cone.Pos y) :
    ∃ r : ℝ, 0 < r ∧ ∀ H : ℝ, 1 ≤ H →
      Icicle frame ((P.film pol).years (fun _ ↦ H)) (.id W.B.R.N.op)
        c G (P.terminal pol).data (μ H) n y r

variable [DayLaw] [CanvasLaw] [CastLaw]

lemma Floe.squall [Ferry W] [Db.Law] [Price.InitialAPI] {μ : P.Posting pol G c} {n} (f : Floe μ n)
    {I J : Type} {U : UFrame I} {V : UFrame J} [U.CI]
    {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}
    (far : b.Far w) (fit : (P.patch I).Fits ⊤ G P.face i) (att : P.seat.sys.Attained)
    {χ} (ok : P.Credited pol G c b w i μ χ)
    {g} (q : b.Replay w g)
    {h : I → _} (again : ∀ a, P.Credited pol G c (b.weft (g a)) (b.weftWidth w (g a)) i μ (h a)) :
    Squall P.payStar c P.ask G P.face i P.seat.dress.m.wire χ h n := by
  obtain ⟨t, rfl, rfl⟩ := Pulp.Credited.salary ok
  obtain ⟨r, hr, ice⟩ := f.each G.cone.unit_pos
  have ribbon : P.PayRibbon pol t G :=
    fun {H} e h ↦ (ice H e).ribbon fun _ ↦ h
  have cost := mul_pos hr (P.toll_pos G)
  have u : ic G.cone.unit ∈ G.cone.tube := by
    rw [mem_tube, im_ic]; exact G.cone.unit_pos
  have may (s : ℝ) (hs : 1 ≤ s) :
      P.MayTake pol t G (s • ic G.cone.unit) (r * P.toll G / s ^ n) := by
    have hs' : 0 < s := one_pos.trans_le hs
    refine ⟨?_, by positivity, ?_⟩
    · rw [mem_tube, map_smul]; exact (mem_tube.mp u).smul hs'
    · rw [div_right_comm, mul_div_cancel_right₀ _ (P.toll_pos G).ne']
      exact fun {H} e ↦ ⟨(ice H e).charge, (ice H e).budget s hs'⟩
  obtain ⟨ψ, p⟩ := Ferry.cross f.duty f.ne far fit att ribbon (may 1 le_rfl)
  let v := fun a ↦ P.salary pol t G (b.weft (g a)) (b.weftWidth w (g a)) i
  have eq : h = P.vol⁻¹ • v := funext fun a ↦ funext (again a).bill
  subst h
  have rep : ∀ᶠ a in U.f, ψ a = v a := by
    filter_upwards [q.eq, p.replay] with a e hr
    dsimp only [v]; rw [e]; exact hr
  have fast (a) : P.Windward pol t G i (v a) := by
    obtain ⟨_, p'⟩ := Ferry.cross f.duty f.ne (q.far a) fit att ribbon (may 1 le_rfl)
    exact p'.salary
  have wind : Bora P.payStar c P.ask G P.face i P.seat.dress.m.wire (P.salary pol t G b w i) v := by
    refine ⟨p.bright, p.lengths, p.greeting, ⟨_, _, p.ring⟩, fit, ?_,
      fun x _ k _ hz a ↦ (fast a).admits x k hz⟩
    exact fun Y X e ↦ (p.beckons Y X e).congr' (rep.mono fun _ e ↦ congrFun e _)
  have age := (Pulp.rankDeck fit f.ne).age f.duty.toAwake
  refine Squall.smul (wind.squall (age.grown.bench c) u cost ?_) _
  intro s hs
  exact ⟨p.salary.cap (may s hs), fun a ↦ (fast a).cap (may s hs)⟩

lemma Floe.trim [DriveLaw W.B.R.N.op] [BookLaw] [SealLaw]
    {μ : P.Posting pol G c} {n} (f : Floe μ n)
    {G₀} (th : P.Thin G₀ G) (cut : P.Cutting pol G₀ G) :
    Floe (P := P) (pol := pol) (c := c) (G := G₀) (fun H ↦ μ H ∘
      (P.widthEntry pol c G₀ G H (P.terminal pol).data).obj) n := by
  have sub := th.sub.trans f.sub
  have ne : G₀.Nonempty := by
    have e : G₀.slots.Nonempty := th.slots.symm ▸ f.ne.image _
    simpa [Face.slots] using e
  refine ⟨f.duty, sub, ne, fun {y} hy ↦ ?_⟩
  obtain ⟨z, hz, eq⟩ := th.hem hy
  obtain ⟨r, hr, ice⟩ := f.each hz
  refine ⟨_, hr, fun H h ↦ ?_⟩
  have : frame.CI := by unfold frame UFrame.bindConst; infer_instance
  have src := f.duty.actDeck_terminal sub ne h
  have tgt := f.duty.actDeck_terminal f.sub f.ne h
  have nominal := (cut.width c h tgt).nominal
  refine (ice H h).enter th.sub th.slots (src.age f.duty.toFits f.duty.warm).grown
    (tgt.age f.duty.toFits f.duty.warm).grown hy hz ?_ fun g hum ↦ (hum.drives frame c).gate g
  exact Chart.Quiet.ic_of_silent (nominal (by
    rw [map_sub, Face.route_vec, P.panels_extendTo th.sub, eq, sub_self]))

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
