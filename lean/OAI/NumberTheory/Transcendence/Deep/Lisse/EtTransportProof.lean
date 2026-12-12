module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
public import OAI.NumberTheory.Transcendence.Deep.Lisse.MarkTransfer
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkScalar

/-!
# Arithmetic transport and packets

Feed the scalar readings on the canonical finite étale cohomology
cover into the lamp transfer theorem. This completes ET transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET
open ArithKit MumfordTate.M Cell MumfordTate.L AlgebraicGeometry Curves Deep
open scoped LaurentSeries

variable [EtCellPBC.{0}]

section

variable {S : Stage} {m : ℕ} {h : S.atOrdinary.EtReady (ZMod m) S.r}
  {M : Cover S.base.line} (w : h.Plate M)

/-- Scalar attached to a function on the cohomology cover. -/
def scalar (a : M) : S.EtScalar m where
  val x hx y := w.sectionSol (S.isCart_ptOrd x hx) y a
  natural hx _ hx' f e y :=
    (w.sectionSol_pull _ _ f (S.comp_ev hx hx' f e) _
      (by simpa using! congrArg Along.base (S.change_ord f e hx hx')) y a).symm
  integral x hx y := by
    let t := w.sectionSol (S.isCart_ptOrd x hx) y
    have : (algebraMap S.R M).IsIntegralElem a := IsIntegral.of_finite S.R _
    have e : t.toRingHom.comp (algebraMap S.R M) = S.ev x hx :=
      RingHom.ext t.commutes'
    replace this := this.map t.toRingHom
    rw [e] at this
    exact this

theorem scalar_val (a : M) (z : TracePt S.base.line) (hz : S.On z.x) (y) :
    (scalar w a).val z.x hz y = w.sol (leg S z) y a :=
  w.sectionSol_geo _ (leg S z) y a

theorem expansion [Stage.EtScalarMarker] [NeZero m] (p : Nat.Primes) (hp : S.Fortified p) :
    ∃ (e : M →ₐ[S.R] ℚ⸨X⸩) (v : S.EtSeed m),
      ∀ a, Stage.ScalarReading p v (scalar w a) (e a) := by
  obtain ⟨v,hv⟩ := Stage.EtScalarMarker.exists_seed S p hp m
  choose e he using fun a => hv (scalar w a)
  let t := w.sectionSol (S.isCart_ptOrd _ v.on) v.y
  have eq (a) : v.i (e a) = t a := (he a).formal
  exact ⟨{
    toFun := e
    map_one' := v.i.injective (by simp [eq])
    map_mul' a b := v.i.injective (by simp [eq])
    map_zero' := v.i.injective (by simp [eq])
    map_add' a b := v.i.injective (by simp [eq])
    commutes' r := v.i.injective ((eq _).trans ((t.commutes r).trans (v.comm r).symm))
  }, v, he⟩

end

attribute [local instance] Stage.gaussFact

section

variable [ArtinKit] [Betti.StiffGeometry] [Stage.EtScalarMarker]
  {S : Setup} (P : S.Prepared) {F : Frame S.toStage S.indices}
  (h : Agree S F)
  (p : Nat.Primes) (hp : S.Fortified p)

local notation "legQ" => leg S.toStage (base S.base)
local notation "Y" => TracePt.gauss S.base.line p.val
local notation "legY" => leg S.toStage Y

local notation "evalGauss" =>
  (fun s => algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val s))

attribute [local implicit_reducible] Line.basePlane TracePt.evHom Sp.pt
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx Along.pullHet

include P h hp

/-- The cohomology cover carries all required markings. -/
theorem Agree.lamp (m : ℕ) [NeZero m] :
    ∃ W : Lamp F.rho S.P.η m,
      ∀ (M : Beacon.Model S.beacon p),
        W.Agrees (y := Y) evalGauss (PX.Decays p.val)
          (fun g => F.label (((F.ready m).trHet legQ legY g).symm
            (S.gaussClass M (ZMod m)))) := by
  obtain ⟨C, w⟩ : ∃ C : Cover S.base.line, Nonempty ((F.ready m).Plate C) := by
    obtain ⟨C, _, _, _, _, w⟩ := (F.ready m).plate
    exact ⟨.ofRing _ C, w⟩
  obtain ⟨w⟩ := w
  obtain ⟨e, _, he⟩ := expansion w p hp
  obtain ⟨v, beacon, coords⟩ := P.mark
  obtain ⟨a, ha, walk_eq⟩ := h.seed P m v
  refine ⟨{
    M := C
    put := fun t => F.label ((w.sol legQ).symm t)
    action := fun g t => by
      obtain ⟨b,rfl⟩ := (w.sol legQ).surjective t
      rw [w.trSol legQ legQ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact F.label_loop b g
    expand := e
    denom := fun r => (he r).denom
    seed := w.sol legQ a
    put_seed := by rw [Equiv.symm_apply_apply, ha, coords]; rfl
    sums := fun r => ?_
  }, fun M => ⟨fun r => (he r).decays, fun g => ?_⟩⟩
  · obtain ⟨δ,hδ, arch⟩ := (he r).arch beacon
    refine ⟨δ, hδ, fun z hz γ hγ => ?_⟩
    obtain ⟨y, hy, hs⟩ := arch z hz γ hγ
    rw [w.trSol legQ (leg S.toStage (cx S.base z))]
    have eq := (ArtinKit.EB _ _ m _).1
      ((walk_eq z (.mk γ)).trans (by rw [hy, castB_apply]; rfl) :
        _ = (S.atPt _).EB _ _ _ y)
    rw [eq, ← scalar_val w r (cx S.base z) (S.on_complex z)]
    exact hs
  · let k := (F.ready m).trHet legQ legY g
    exact ⟨w.sol legQ (k.symm (S.gaussClass M (ZMod m))),
      congrArg F.label ((w.sol legQ).symm_apply_apply _),
      fun r => ((he r).gauss M).trans ((scalar_val w r Y (S.on_Xc p.val) _).trans
        (by rw [w.trSol legQ legY, k.apply_symm_apply]))⟩

theorem Agree.lamp_gauss [Stage.GaussProjection] (M : Beacon.Model S.beacon p) (n : ℕ) :
    ∃ W : Lamp F.rho S.P.η (p.val ^ n),
      W.Agrees (y := Y) evalGauss (PX.Decays p.val)
        (fun g => PadicInt.toZModPow n ∘ F.transport.coord p.val g (S.gaussET M)) := by
  obtain ⟨W, hw⟩ := h.lamp P p hp (p.val ^ n)
  refine ⟨W, Eq.mp (congrArg _ (funext fun g => ?_)) (hw M)⟩
  exact F.label_prime_pow_transport p.val legY g n _ (S.gaussET M)
    ((LinearEquiv.apply_symm_apply _ _).trans (Stage.GaussProjection.proj S.toStage M n).symm)
end

open Filter

theorem EtTransport.assemblyStep [SmoothGeneric] [BeaconSpread]
    [ArtinKit] [Cover.Clopen] [Stage.EtScalarMarker] [Stage.GaussProjection] :
    EtTransport := by
  intro _ S P p hp A s η H
  obtain ⟨F,h⟩ := exists_agree S P
  refine ⟨_, F.transport, h.archComp, fun hg => ?_⟩
  let D := flagData P.valid F.continuous_rho (h.rho_arch P) hg
  have clear : ∀ᶠ q in cofinite, (D.report H).Clear q :=
    F.quiet.mono (fun _ hq => D.clear H hq)
  have full := D.fullMarks H rfl (fun m _ => (h.lamp P p hp m).nonempty)
  exact ⟨D, (D.report H).allLevels full, (D.report H).goodLevels full clear,
    fun M => D.packets H rfl _ _ _ clear (h.lamp_gauss P p hp M)⟩

end OAI.NumberTheory.Transcendence.MeasureET
