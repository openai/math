module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeAPI
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.ProbeCover
public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Conditions
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacSpecialization
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! # From systems to the Jacobian Hodge conditions -/

@[expose] public section
noncomputable section

open Function Module Matrix AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open Cell Groups

variable {n : Type} [DecidableEq n] [Fintype n]
  {D U X : SchFT qbar} {d : D ⟶ U} {G : AGp (Sp ℂ)}

abbrev hpair (d : D ⟶ U) : H1 d qfiber ≃ₗ[ℚ] hmOne (pair d) :=
  (pairB qfiber ℚ 1 d).dualMap

abbrev toLie (r : ROne (pair d) n) (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber) :=
  ((l.restrictScalars ℚ).comp r.b.dualBasis.toQVec).comp (hpair d).toLinearMap

lemma hodgeCondition_of_F [MumfordTate.ArchTheory] (r : ROne (pair d) n)
    (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber)
    (hl : (HOne qbarHodgeGauge r).F id 0 ≤ l.ker) :
    HodgeCondition ((pair d).F qbarMap 1 1) (toLie r l) := by
  change (NSys.hodge _).F id 0 ≤ _ at hl
  rw [r.hodge_dual_nsys, (r.hsys_hasMHS .val).isMHS.exhausts.dual_F,
    r.hsys_F, sub_zero] at hl
  intro a
  obtain ⟨v,hv⟩ := (dotProductEquiv ℂ n).surjective (a.comp l)
  have e (w) : v ⬝ᵥ w = a (l w) := DFunLike.congr_fun hv w
  refine ⟨r.B v, (r.mem_F _ _).mp ?_, fun x xc hx => ?_⟩
  · rw [← dotPerp_dotPerp (r.F _), mem_dotPerp]
    intro w hw
    rw [e, LinearMap.mem_ker.mp (hl hw), map_zero]
  · change _ = a (l (r.b.dualBasis.toQVec (hpair d x)))
    rw [← e, Frames.B_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Basis.toQVec_eq, vecMap_apply, Basis.equivFun_apply,
      Basis.dualBasis_repr]
    exact congrArg _ (hx _)

lemma weightCondition_of_ker (r : ROne (pair d) n)
    (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber) (s : G.SemiData) (j : U ⟶ X)
    (hl : ∀ x, pushOne (singleMap j) x = 0 →
      s.p.d cfiber (l (r.b.dualBasis.toQVec (pushOne (inCone _) x))) = 0) :
    WeightCondition s j (toLie r l) := by
  intro x hx
  change s.p.d _ (l (r.b.dualBasis.toQVec (hpair d _))) = _
  have sq : hpair d ((Betti.πH ℚ (d.an qfiber) 1).dualMap x) =
      pushOne (inCone _) ((singleB qfiber ℚ 1 U).dualMap x) := by
    ext y; exact congrArg x (πH_pairB ..)
  rw [sq]
  apply hl
  ext y
  rw [pushOne, LinearMap.dualMap_apply, LinearEquiv.dualMap_apply, pullOne, singleB_pullB]
  exact DFunLike.congr_fun hx _

lemma hpair_push (p : SFT.base (Sp qbar) ⟶ X) (f : U ⟶ X)
    (w : d ≫ f = D.toBase ≫ p) (x) :
    pushOne (pairMap d p _ _ w.symm) (hpair d x) = hpair p ((Based.ofMor d p f w).push x) := by
  ext y
  rw [pushOne, LinearMap.dualMap_apply, hpair, LinearEquiv.dualMap_apply, pullOne, pairB_pullB,
    hpair, LinearEquiv.dualMap_apply, Based.push, LinearMap.dualMap_apply, Based.pull]
  congr 3
  exact ContinuousMap.ext fun z => SFT.basePt_unique _

lemma qbar_realization [JacSpecialization] [Smooth D.π]
    [Smooth G.alg.π] [IsQuasiProjective G.alg.π]
    (r : ROne (pair d) n) (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber)
    (h : IsRealized (toLie r l)) :
    ∃ (A : AGp (Sp qbar)) (p : SFT.base _ ⟶ A.alg) (f : U ⟶ A.alg)
        (w : D.toBase ≫ p = d ≫ f),
      (∀ x, pushOne (pairMap d p _ _ w) x = 0 ↔ l (r.b.dualBasis.toQVec x) = 0) ∧
      (G.latticeQ cfiber ≤ (toLie r l).range → Surjective (pushOne (pairMap d p _ _ w))) ∧
      Smooth A.alg.π ∧
      (PathConnectedSpace (G.alg.pt cfiber) → PathConnectedSpace (A.alg.pt qfiber)) ∧
      (IsProjective G.alg.π → IsProjective A.alg.π) := by
  have := MorphismProperty.of_isPullback (P := @Smooth) (D.cart cq).pb inferInstance
  have := Smooth.isReduced (D.baseChange cq).π
  obtain ⟨_,alg,k,sur⟩ := h
  obtain ⟨A,p,f,w,e,s,more⟩ := JacSpecialization.specialize alg
  refine ⟨A,p,f,w.symm, fun x => ?_, fun h y => ?_, more⟩
  · obtain ⟨x,rfl⟩ := (hpair d).surjective x
    rw [hpair_push p f w, LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, e]
    exact k x
  · obtain ⟨y,rfl⟩ := (hpair p).surjective y
    obtain ⟨x,rfl⟩ := s (sur h) y
    exact ⟨_, hpair_push p f w x⟩

lemma stable_test [NGaugeJumps] [Frames.Existence]
    [JacSpecialization] [Smooth D.π] [Smooth G.alg.π] [IsQuasiProjective G.alg.π]
    (r : ROne (pair d) n) (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber)
    (h : IsRealized (toLie r l)) :
    ∃ S, r.nsys.dual.IsSub S ∧ ∀ v : n → ℂ, IsRationalPoint ℚ v → (v ∈ S ↔ l v = 0) := by
  obtain ⟨_,p,_,w,e,_⟩ := qbar_realization r l h
  let b := (pair p).frames qbarMap 1
  refine ⟨_, (isHom_pushOne (pairMap _ _ _ _ w) r b).ker, fun v hv => ?_⟩
  obtain ⟨x,rfl⟩ := r.b.dualBasis.exists_toQVec hv
  rw [LinearMap.mem_ker, mulVecLin_apply, Basis.mulVec_toQVec,
    map_eq_zero_iff _ b.b.dualBasis.injective_toQVec, e]

lemma lattice_toLie (r : ROne (pair d) n) (l : (n → ℂ) →ₗ[ℂ] G.Lie cfiber)
    (h : ∀ v, IsRationalPoint ℚ v → l v ∈ G.latticeQ cfiber) :
    LinearMap.range (toLie r l) ≤ G.latticeQ cfiber := by
  rintro _ ⟨x,rfl⟩
  exact h _ (r.b.dualBasis.isRational_toQVec _)

end OAI.NumberTheory.Transcendence.MixedTate.Jac
