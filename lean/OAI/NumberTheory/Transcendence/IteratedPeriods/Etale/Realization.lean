module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.SmoothFiberExactness
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Et.Finite

import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiChartComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiEtaleComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiTrivializationCover
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointedEffacement

import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Lisse étale cohomology from Betti stiffness -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory AlgebraicGeometry Limits Cell Analytic

lemma nonempty_bettiTrivialization_pull {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
    {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {d : C(P, S.pt ℂ)} {e : C(Q, T.pt ℂ)} {ha : A.Stiff (SFT.anOver _) d}
    {hb : B.Stiff (SFT.anOver _) e} {R : Type} [Ring R] {i : ℤ} {u : T ⟶ S}
    {f : Along B A u} (hf : f.IsCart) (v : C(Q, P))
    (h : ∀ z, u.pt (e z) = d (v z)) :
    Nonempty (BettiTrivialization A _ _ R ha i) → Nonempty (BettiTrivialization B _ _ R hb i) := by
  rintro ⟨E⟩
  let c z := LinearEquiv.ofBijective _ (hf.bijective_pullB R i (h z))
  refine ⟨⟨E.M,E.finite,fun z => (c z).symm.toAddEquiv.trans (E.eqv (v z)),?_⟩⟩
  intro a b p x
  obtain ⟨x,rfl⟩ := (c a).surjective x
  have r : hb.tr R i p (c a x) = c b (ha.tr R i (p.map v) x) := by
    rw [ha.tr_map]
    exact (f.pullB_tr R i hb (ha.comp v) h p x).symm
  change E.eqv _ ((c b).symm _) = E.eqv _ ((c a).symm _)
  rw [r, (c a).symm_apply_apply, (c b).symm_apply_apply, E.tr]


lemma bettiLocalExactness_of_smooth_base [ArtinKit] [FiniteRET]
    {K : Type} [Field K] [IsAlgClosed K] [Countable K] (h : PointedEffacement K)
    {s : (Sp K).pt ℂ} {X T : SchFT K} [Smooth X.π]
    {A : Cell (SFT X.X)} (ha : BettiStiff A) {B : Cell (SFT T.X)}
    (u : T ⟶ X) {f : Along B A u.hom} (hf : f.IsCart)
    (x : T.pt s) (m : ℕ) [NeZero m] (i : ℤ) :
    BettiLocalExactness B (ZMod m) i x := by
  obtain ⟨r,b⟩ := (Set.finite_range B.deg).bddBelow
  obtain ⟨Y,g,y,et,e,p⟩ := exists_trivializingEtaleCover ha m (Set.Icc r i) (mapComplexFiber u x)
  let q := pullback.fst u g
  let v := pullback.snd u g
  have sq : IsPullback q.hom v.hom u.hom g.hom := SFT.pullback_hom u g
  have : Etale q.hom := MorphismProperty.of_isPullback sq.flip et
  obtain ⟨z,rfl⟩ : x ∈ Set.range (mapComplexFiber q) := by
    let hz : u.hom.pt x.val = g.hom.pt y.val := congrArg Subtype.val e.symm
    refine ⟨⟨sq.ptLift _ _ hz, ?_⟩, Subtype.ext (sq.ptLift_fst (e := hz) .. )⟩
    rw [← q.over, Scheme.pt.pt_comp, sq.ptLift_fst]; exact x.property
  apply bettiLocalExactness q h (ha.pull hf) z r (fun j => b (Set.mem_range_self j))
  intro k lo hi
  exact nonempty_bettiTrivialization_pull (ha := ha.comp (mapIntoComplexPoints (s := s) g)) hf (mapComplexFiber v) (fun t => sq.pt_comm t.val) (p k ⟨lo,hi⟩)


lemma geometricFiberExactness [ArtinKit] [FiniteRET] [EtIntegralBC.{0}] [Betti.AnRegular] :
    GeometricFiberExactness := by
  intro K _ _ _ S _ p _ A ha T u _ B f hf m _ i x
  have : IsSFT p := {}
  let X : SchFT K := ⟨_,p⟩
  have : Smooth X.π := inferInstanceAs (Smooth p)
  let Y : SchFT K := ⟨_, u ≫ p⟩
  exact (bettiLocalExactness_of_smooth_base PointedEffacement.holds ha (⟨u,rfl⟩ : Y ⟶ X) hf
    (⟨x,rfl⟩ : Y.pt (Y.π.pt x)) m i).fiberExactness

public theorem CohomologyTheory.of_comparison [ArtinKit] [FiniteRET]
    [EtIntegralBC.{0}] [Betti.AnRegular] [EtCellContinuous.{0}] [EtFinite] :
    CohomologyTheory :=
  CohomologyTheory.of_geometricFiberExactness geometricFiberExactness

/-- Lisse realization and Betti path compatibility over smooth rational bases. -/
public theorem CohomologyTheory.holds : CohomologyTheory :=
  @CohomologyTheory.of_comparison ArtinKit.assembled Analytic.FiniteRET.assembled
    EtIntegralBC.assembled Betti.AnRegular.assembled EtCellContinuous.assembled EtFinite.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
