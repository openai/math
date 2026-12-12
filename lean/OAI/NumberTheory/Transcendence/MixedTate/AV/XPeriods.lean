module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XClasses
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XLinePeriods
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairExtract
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth

/-!
# Periods on algebraic groups via logarithms

For connected commutative algebraic groups, two results:

* the period of an invariant form is evaluation on the log;
* conversely, any F¹ class has period of that shape (we only need
  this with a complex-linear functional, in the quasi-projective case).
  Indeed the form is additive by the naturality of extraction.

Both apply also to relative cohomology with markers.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Cell Analytic Geo Module

variable {k : Type} [Field k] (σ : k →+* ℂ) {G H : AGp (Sp k)}

local notation "s" => Sp.pt σ

lemma imageForm_asForm (w : G.alg.AlgForms.E 1) :
    ImageForm w (asForm σ w) :=
  raw_asForm σ w

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD

attribute [local irreducible] toForm

variable [ExpTheory] [Geo.Comparison]

section

variable [PreconnectedSpace (G.pt (Sp.pt σ))]
variable {ι : Type} [DecidableEq ι] [Finite ι] (d : Labels ι) (j : (ι → ℤ) →+ G.ratPt)

section
variable [Smooth G.alg.π] {a : G.alg.AlgForms.E 1} {L : Dual ℂ (G.Lie (Sp.pt σ))}

lemma Z_period_formsD (ha : G.alg.AlgForms.Cycle a) (hl : LineEval (asForm σ a) L)
    (v : G.lattice s) :
    (G.bettiRule s).Z ((single G.alg).period σ 1
      (G.alg.formsD 1 (G.alg.AlgForms.cl a))) v = L v :=
  LineEval.hBetti_eq hl (asForm_closed σ ha) (restrictSmooth_period_formsD σ ha) v

lemma Labels.Z_period_pairForm (ha : PairFormCycle (SFT.markMap (d.markers j)) a 0)
    (hl : LineEval (asForm σ a) L) (x : G.Lambda j s) :
    (d.bettiRule j s).Z ((d.cell j).period σ 1
      (pairForm (SFT.markMap (d.markers j)) 1 a 0)) x = L x.log := by
  have rel := ha.pull_asForm σ
  have eq := relRestrictSmooth_period_pairForm σ ha
  rw [map_zero, map_zero] at rel
  rw [map_zero] at eq
  exact LineEval.hRel_eq hl (asForm_closed σ ha.1) d j rel eq x

variable [CharZero k]

lemma Z_period_invariantD (ℓ) (v : G.lattice s) :
    (G.bettiRule s).Z ((single G.alg).period σ 1 (G.invariantD ℓ)) v =
    extendDual s ℓ v := by
  rw [invariantD_apply]
  exact Z_period_formsD σ (G.cycle_invariantForm ℓ)
    (lineEval_invariantForm ℓ (imageForm_asForm σ _)) v

lemma Q_period_invariantD (ℓ) (v : G.latticeQ s) :
    (G.bettiRule s).Q ((single G.alg).period σ 1 (G.invariantD ℓ)) v =
    extendDual s ℓ v :=
  LinearMap.congr_fun ((G.bettiRule s).baseChange.algHom_ext _
    (((extendDual s ℓ).restrictScalars ℚ).comp (G.latticeQ s).subtype)
    (fun _ => by rw [BettiRule.Q_inc, Z_period_invariantD]; rfl)) v

lemma Labels.Z_period_invariantRelD (ℓ) (x : G.Lambda j s) :
    (d.bettiRule j s).Z ((d.cell j).period σ 1
      (G.invariantRelD (SFT.markMap (d.markers j)) ℓ)) x =
    extendDual s ℓ x.log := by
  rw [invariantRelD_apply]
  exact d.Z_period_pairForm σ j (pairFormCycle_one _ (G.cycle_invariantForm ℓ))
    (lineEval_invariantForm ℓ (imageForm_asForm σ _)) x

end

section
variable [PreconnectedSpace (H.pt (Sp.pt σ))]

omit [Geo.Comparison] in
lemma pullB_single_add {R : Type} [Ring R] (f g : G ⟶ H) (x) :
    pullB s R 1 (singleMap (f + g).alg) x =
      pullB s R 1 (singleMap f.alg) x + pullB s R 1 (singleMap g.alg) x := by
  apply (G.bettiRule s).Z.injective
  rw [map_add]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.add_apply, bettiRule_comm, bettiRule_comm, bettiRule_comm, ← map_add]
  congr 1
  exact Subtype.ext (LinearMap.congr_fun (d_add f g) v.val)

include σ in
lemma pullD_single_add (f g : G ⟶ H) (x) :
    pullD 1 (singleMap (f + g).alg) x =
      pullD 1 (singleMap f.alg) x + pullD 1 (singleMap g.alg) x := by
  apply (single G.alg).injective_period σ
  rw [map_add, period_pullD, period_pullD, period_pullD, pullB_single_add]

end

include σ in
lemma pullD_single_addHom (x) :
    pullD 1 (singleMap G.addHom) x =
      pullD 1 (singleMap (SFT.fst ..)) x + pullD 1 (singleMap (SFT.snd ..)) x := by
  have : PreconnectedSpace ((G.prod G).pt s) := by
    let e : G.pt s × G.pt s ≃ₜ (G.prod G).pt s := (SFT.prodPtHomeo G.alg G.alg s).symm
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  have e : (G.fst G + G.snd G).alg = G.addHom := by
    apply G.run_ext
    intro R _ t y
    rw [run_addHom, ← fst_alg, ← snd_alg, run_alg, run_alg, run_alg]
    rfl
  simpa only [e, fst_alg, snd_alg] using pullD_single_add σ (G.fst G) (G.snd G) x

variable [Geo.Extraction] [IsQuasiProjective G.alg.π]

lemma lineEval_extractD (hg : G.Good) (x : (single G.alg).FD 1 1) :
    ∃ L, LineEval (asForm σ (G.alg.extractD 1 x)) L := by
  have := hg.smooth
  have : IsQuasiProjective (G.alg.prod G.alg).π := by
    have := IsQuasiProjective.of_isPullback (SFT.prod_pb G.alg G.alg)
      (inferInstanceAs (IsQuasiProjective G.alg.π))
    rw [← (SFT.snd G.alg G.alg).over]
    infer_instance
  apply (imageForm_asForm σ _).lineEval_of_add hg
  have eq (f : G.alg.prod G.alg ⟶ G.alg) :
      pullForms s f (asForm σ (G.alg.extractD 1 x)) =
        asForm σ ((G.alg.prod G.alg).extractD 1
          ⟨pullD 1 (singleMap f) x, pullD_mem_FD _ x.property⟩) := by
    rw [← SFT.map_extractD σ]
    exact pull_asForm ..
  rw [eq, eq, eq, ← map_add, ← map_add]
  exact congrArg (fun z => asForm σ ((G.alg.prod G.alg).extractD 1 z))
    (Subtype.ext (pullD_single_addHom σ x.val))

omit [ExpTheory] [Comparison] [Extraction] in
lemma BettiRule.factor_F {X : Cell (SchFT k)}
    {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℚ V]
    {inc : U →ₗ[ℤ] V} (r : BettiRule s X inc)
    {P : Type*} [AddCommGroup P] [Module ℂ P] (log : U → P)
    (h : ∀ x ∈ X.FD 1 1, ∃ L : Dual ℂ P, ∀ v,
      r.Z (X.period σ 1 x) v = L (log v))
    {x} (hx : x ∈ X.F σ 1 1) :
    ∃ L : Dual ℂ P, ∀ v, r.Z x v = L (log v) := by
  rw [F, Submodule.spanMap] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,hL⟩ := hx
    obtain ⟨M,hM⟩ := hy
    exact ⟨L+M, by simp [hL,hM]⟩
  | smul c x _ hx =>
    obtain ⟨L,hL⟩ := hx
    exact ⟨c • L, by simp [hL]⟩

lemma Z_factor_F (hg : G.Good) {x} (hx : x ∈ (single G.alg).F σ 1 1) :
    ∃ L : Dual ℂ (G.Lie s), ∀ v : G.lattice s, (G.bettiRule s).Z x v = L v := by
  have := hg.smooth
  refine BettiRule.factor_F σ _ Subtype.val ?_ hx
  intro y hy
  obtain ⟨L,hL⟩ := lineEval_extractD σ hg ⟨y,hy⟩
  refine ⟨L, fun v => ?_⟩
  exact (congrArg (fun z => (G.bettiRule s).Z ((single G.alg).period σ 1 z) v)
    (SFT.formsD_extractD σ ⟨y,hy⟩).symm).trans
    (Z_period_formsD σ (SFT.cycle_extractD σ _) hL v)

lemma Labels.Z_factor_F (hg : G.Good) {x} (hx : x ∈ (d.cell j).F σ 1 1) :
    ∃ L : Dual ℂ (G.Lie s), ∀ v, (d.bettiRule j s).Z x v = L v.log := by
  have := hg.smooth
  have := IsProjective.isQuasiProjective (SFT.markObj (Sp k) (Option ι)).π
  refine BettiRule.factor_F σ _ Lambda.log ?_ hx
  intro y hy
  let y' : (d.cell j).FD 1 1 := ⟨y,hy⟩
  let f := SFT.markMap (d.markers j)
  obtain ⟨L,hL⟩ : ∃ L, LineEval (asForm σ (pairExtractD f 1 y')) L := by
    rw [pairExtractD_apply]
    exact lineEval_extractD σ hg _
  refine ⟨L, fun v => ?_⟩
  exact (congrArg (fun z => (d.bettiRule j s).Z ((d.cell j).period σ 1 z) v)
    (pairForm_pairExtractD σ y').symm).trans
    (d.Z_period_pairForm σ j (pairFormCycle_pairExtractD σ y') hL v)

end

section

omit [Comparison] [ExpTheory]
variable [Extraction] [CharZero k]
include σ

lemma AbVar.range_invariantD (hg : G.AbVar) :
    LinearMap.range G.invariantD = (single G.alg).FD 1 1 := by
  have := hg.smooth
  have := hg.projective
  have := IsProjective.isQuasiProjective G.alg.π
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ℓ,rfl⟩
    exact (SFT.extendsLog_of_projective σ G.alg _).mem_FD (G.cycle_invariantForm ℓ)
  · intro x hx
    obtain ⟨ℓ,hℓ⟩ := hg.invariantForm_bijective.2 (G.alg.extractD 1 ⟨x,hx⟩)
    exact ⟨ℓ, by rw [invariantD_apply, hℓ, SFT.formsD_extractD σ]⟩

lemma AbVar.injective_invariantD (hg : G.AbVar) :
    Function.Injective G.invariantD := by
  have := hg.smooth
  have := hg.projective
  have := IsProjective.isQuasiProjective G.alg.π
  rw [injective_iff_map_eq_zero]
  intro ℓ h
  apply hg.invariantForm_bijective.1
  rw [← SFT.extractD_eq σ (X := G.alg) (i := 1) 0
    (SFT.extendsLog_of_projective σ _ (G.invariantForm ℓ)) h,
    map_zero, map_zero]

end

end OAI.NumberTheory.Transcendence.AGp
