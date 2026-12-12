module

public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity
public import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Katz.AbsBC
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
import OAI.NumberTheory.Transcendence.Geo.RET.Branch

/-!
# Immersive analytic branch at a normal point

Let X be a normal integral d-dimensional variety, and suppose
at x : X(ℂ) there is a germ of map from a d-dimensional
complex manifold, with injective tangent to X, Zariski dense as a germ.

Then X is smooth at x. The analytic local ring admits a retraction
to the branch by the inverse function theorem; it is flat over
the algebraic local ring, so the branch argument applies
(`Branch.lean`).

This avoids having to prove general permanence of normality in
the analytic category.

Global form if the range is closed: `normal_cover`.

Also the algebraic model used as target: over the base X, starting from
a residue point from another variety Z, make a normal integral model
finite over X (`normalize_reference`); its marked point has relatively
algebraically closed eval-field (`IntegralLLP.mem_evalField`).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.Scheme.Hom

open HolRing

section tangents

variable {X S : Scheme.{0}} (π : X ⟶ S) {s : S.pt ℂ}

/-- Every algebraic tangent vector lifts to a tangent vector on
the analytic local ring. -/
public lemma surjective_tangentAOs (x : π.An s) :
    Function.Surjective (π.tangentAOs x) := by
  intro v
  have bc := Diff.OmegaBC.anOs x (φ := Prelog.trivHom (Prelog.triv _) _)
    (.of_trivial _ (fun _ => isUnit_one.map _) (fun _ => isUnit_one))
  let : Module (π.AOs x) ℂ := Module.compHom ℂ value.toRingHom
  have hd : (Diff.over (Prelog.triv _) (π.mapOs x.1.support)).IsOrd (π.anOs x) v := {
    add := map_add v
    mul := fun a b => by
      change v (a * b) = value (π.anOs x a) * _ + value (π.anOs x b) * _
      rw [value_anOs, value_anOs]
      exact v.leibniz a b
    const := by rintro _ ⟨c, rfl⟩; exact v.base c
    chain := by rintro _ _ _ _ ⟨⟩ }
  obtain ⟨δ, _, h, e, _⟩ := bc.extend hd.triv
  exact ⟨.mk δ h.add h.mul (fun z => h.const ⟨z, rfl⟩),
    RingHom.Tangent.ext (fun a => e a)⟩

lemma differences (x : π.An s) (g : HolRing.Hom (π.AOs x) (π.AOs x))
    (I : Ideal (π.AOs x)) (h : ∀ a, π.anOs x a - g (π.anOs x a) ∈ I) :
    ∀ b, b - g b ∈ I := by
  intro b
  obtain ⟨_, _, w, p, _, rfl⟩ := Free.exists_op b
  change op p (π.anOs x ∘ w) - g (op p (π.anOs x ∘ w)) ∈ I
  rw [g.map_op]
  exact op_sub_mem (fun i => h (w i)) _

end tangents

open Topology Filter

section derivative

variable {d : ℕ} (i : Fin d) (x : Fin d → ℂ)



noncomputable def dir (a : HolOs x) : HolOs x :=
  holGerm x (fun y => fderiv ℂ a.rep y (Pi.single i 1))

lemma dir_holGerm (f : (Fin d → ℂ) → ℂ) (hf : HolAt f x) :
    dir i x (holGerm x f) = holGerm x (fun y => fderiv ℂ f y (Pi.single i 1)) :=
  holGerm_congr (by
    filter_upwards [(rep_holGerm hf).fderiv (𝕜 := ℂ)] with y e
    rw [e])

lemma partials {R : Type} [CommRing R] (r : R →+* HolOs x)
    (h : ∀ a, ∃ c : ℂ, r a = algebraMap ℂ _ c) (i : Fin d) :
    ∃ v : r.Tangent (RingHom.id _), ∀ j,
      v (HolOs.coord x j) = if i = j then 1 else 0 := by
  let D (f : (Fin d → ℂ) → ℂ) (y : Fin d → ℂ) := fderiv ℂ f y (Pi.single i 1)
  have hol {f} (hf : HolAt f x) : HolAt (D f) x :=
    holAt_iff.mpr (((ContinuousLinearMap.apply ℂ ℂ
      (Pi.single i 1 : Fin d → ℂ)).analyticAt _).comp hf.analyticAt.fderiv)
  refine ⟨.mk (dir i x) ?_ ?_ ?_, ?_⟩
  · intro a b
    have ha := a.holAt_rep
    have hb := b.holAt_rep
    rw [← a.holGerm_rep, ← b.holGerm_rep, ← holGerm_add ha hb,
      dir_holGerm _ _ _ (ha.add hb), dir_holGerm _ _ _ ha, dir_holGerm _ _ _ hb,
      ← holGerm_add (hol ha) (hol hb)]
    apply holGerm_congr
    filter_upwards [ha.analyticAt.eventually_analyticAt, hb.analyticAt.eventually_analyticAt] with y h k
    rw [(h.differentiableAt.hasFDerivAt.fun_add k.differentiableAt.hasFDerivAt).fderiv]
    rfl
  · intro a b
    have ha := a.holAt_rep
    have hb := b.holAt_rep
    rw [RingHom.id_apply, RingHom.id_apply, ← a.holGerm_rep, ← b.holGerm_rep,
      ← holGerm_mul ha hb, dir_holGerm _ _ _ (ha.mul hb),
      dir_holGerm _ _ _ ha, dir_holGerm _ _ _ hb,
      ← holGerm_mul ha (hol hb), ← holGerm_mul hb (hol ha),
      ← holGerm_add (ha.mul (hol hb)) (hb.mul (hol ha))]
    apply holGerm_congr
    filter_upwards [ha.analyticAt.eventually_analyticAt, hb.analyticAt.eventually_analyticAt]
      with y h k
    rw [(h.differentiableAt.hasFDerivAt.fun_mul k.differentiableAt.hasFDerivAt).fderiv]
    rfl
  · intro a
    obtain ⟨c, hc⟩ := h a
    rw [hc, ← holGerm_const, dir_holGerm _ _ _ regAt_const]
    simp [holGerm_const]
  · intro j
    let L : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    change dir i x (holGerm x L) = _
    rw [dir_holGerm _ _ _ (holAt_iff.mpr (L.analyticAt _))]
    simp only [L.fderiv, holGerm_const]
    change algebraMap ℂ _ ((Pi.single i 1 : Fin d → ℂ) j) = _
    by_cases he : i = j <;> simp [he, Ne.symm]

end derivative

variable {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}
  (π : X ⟶ Sp k) [LocallyOfFiniteType π] {s : (Sp k).pt ℂ} {d : ℕ}

lemma isom
    (hn : ∀ x, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x))
    (hd : topologicalKrullDim X ≤ d)
    (x : π.An s) (t : Fin d → X.Os x.1.support)
    (c : Fin d → ℂ) (p : HolRing.Hom (π.AOs x) (HolOs c))
    (ht : ∀ i, p (π.anOs x (t i)) = HolOs.coord c i)
    (hi : Function.Injective (p ∘ π.anOs x)) :
    Function.Surjective ((π.tangentAOs x).comp p.tangent) := by
  let u := π.anOs x ∘ t
  have hval : value ∘ u = c := funext fun i => by
    rw [Function.comp_apply, ← p.value_apply]
    change value (p (π.anOs x (t i))) = _
    rw [ht, HolOs.value_coord]
  let q := HolOs.eval u hval
  have tq (i) : q (HolOs.coord c i) = π.anOs x (t i) := HolOs.eval_coord u hval i
  have hpq : p.comp q = .id _ := HolOs.hom_coord_ext fun i => by
    change p (q _) = HolOs.coord c i
    rw [tq, ht]
  have sec (a) : p (q a) = a := DFunLike.congr_fun hpq a

  have pinj : Function.Injective p := by
    obtain ⟨_, _⟩ := hn x.1.support
    have := π.noetherian_AOs x
    have : IsNoetherianRing (X.Os x.1.support) := by
      let e := (π.pt (X.ptOs x.1.support)).toRingHom
      let := e.toAlgebra
      have : Algebra.EssFiniteType k (X.Os x.1.support) := (π.fpAt _).essFiniteType_affine
      exact Algebra.EssFiniteType.isNoetherianRing k _
    refine BranchAlg.retract (π.mapOs _) t (fun _ _ => π.tangent_codimOne hn hd _ t)
      _ (π.flat_anOs x) p.toAlgHom.toRingHom q.toAlgHom.toRingHom sec ?_ ?_ ?_ hi ?_
    · intro i
      change q (p _) = _
      rw [ht, tq]
    · intro a
      rw [anOs_mapOs]
      change q (p _) = _
      rw [AlgHomClass.commutes, AlgHomClass.commutes]
    · intro I h b hb
      have hb' : p b = 0 := hb
      have := π.differences x (q.comp p) I h b
      change b - q (p b) ∈ I at this
      rwa [hb', map_zero, sub_zero] at this
    · intro i
      obtain ⟨v, hv⟩ := partials c (p.toAlgHom.toRingHom.comp
        ((π.anOs x).comp (π.mapOs _))) (fun a => by
          rw [RingHom.comp_apply, RingHom.comp_apply, anOs_mapOs]
          exact ⟨_, p.toAlgHom.commutes _⟩) i
      exact ⟨v, fun j => (congrArg v (ht j)).trans (hv j)⟩

  intro v
  obtain ⟨v, rfl⟩ := π.surjective_tangentAOs x v
  have e : p.tangent (q.tangent v) = v :=
    RingHom.Tangent.ext (fun b => congrArg v (pinj (sec _)))
  exact ⟨q.tangent v, congrArg (π.tangentAOs x) e⟩

variable {M : Type*} [TopologicalSpace M] [Plots M] {m : M}

open Function

omit [PerfectField k] [LocallyOfFiniteType π] in
lemma chooseCoordinates (hm : HasDim m d) (g : M → π.An s) (hg : HolAt g m)
    (hi : Function.Injective (π.tgToTangent (g m) ∘ dHol g m)) :
    ∃ z : Fin d → X.Raw, (∀ i, X.RegAt (g m).1.support (z i)) ∧
      HolIsoAt (fun m i => (g m).1.eval (z i)) m := by
  have := hm.finite_tg
  obtain rfl := hm.finrank_tg.symm
  let e := (π.tgToTangent (g m)).comp (dHol g m)
  obtain ⟨b, t, ht⟩ := exists_basis_pivot (fun a => (RingHom.Tangent.eval a).comp e)
    (fun v h => (injective_iff_map_eq_zero e).mp hi v (RingHom.Tangent.ext h))
  choose z hz hzt using fun i => X.exists_regAt (t i)
  let F : π.An s → Fin (Module.finrank ℂ (Tg m)) → ℂ :=
    fun x i => x.1.eval (z i)
  have hF : HolAt F (g m) := by
    apply regAt_pi.mpr
    exact fun i => (hz i).holAt_eval.comp regAt_subtype_val
  refine ⟨z, hz, HolIsoAt.of_bijective_dHol_of_hasDim hm (hasDim_cdim _)
    (show HolAt (fun x => F (g x)) m from hF.comp hg) ?_⟩
  suffices he : ⇑(dHol (fun x => F (g x)) m) =
      (tgModel (F (g m))).symm ∘ b.equivFun by
    exact he.symm ▸ (tgModel (F (g m))).symm.bijective.comp b.equivFun.bijective
  rw [dHol_comp hF hg]
  funext v
  rw [Function.comp_apply, LinearEquiv.eq_symm_apply]
  change derHol (fun p : π.An s => fun i => p.1.eval (z i)) (g m) (dHol g m v) = _
  rw [← tangentEval_tgToTangent z hz]
  funext i
  change e v (z i _) = b.repr v i
  rw [hzt, ht]
  rfl

lemma surj
    (hn : ∀ x, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x))
    (hd : topologicalKrullDim X ≤ d)
    (hm : HasDim m d) (g : M → π.An s) (hg : HolAt g m)
    (hi : Function.Injective (π.tgToTangent (g m) ∘ dHol g m))
    (hdom : ∀ U : X.Opens, (U : Set X).Nonempty → ∃ᶠ x in 𝓝 m, (g x).1.support ∈ U) :
    Function.Surjective (π.tgToTangent (g m) ∘ dHol g m) := by
  obtain ⟨z, hz, hF⟩ := π.chooseCoordinates hm g hg hi
  let F := fun x i => (g x).1.eval (z i)
  change HolIsoAt F m at hF
  obtain ⟨u, hu, huF, hFu⟩ := hF.exists_inverse
  let q := HolOs.pull' u hu (show u (F m) = m from huF.self_of_nhds)
  let p := q.comp ((HolOs.pull g hg).comp (π.anHolOs _))
  have pe (a : X.Raw) (ha : X.RegAt (g m).1.support a) :
      p (π.anOs (g m) (a _)) = holGerm (F m) (fun x => (g (u x)).1.eval a) := by
    change q (HolOs.pull _ _ (π.anHolOs _ (π.anRaw s a (g m)))) = _
    rw [π.anHolOs_anRaw ha, HolOs.pull_holGerm _ _ (π.regAt_eval ha)]
    exact HolOs.pull'_holGerm _ _ _ ((π.regAt_eval ha).comp hg)
  have pt (i : Fin d) : p (π.anOs (g m) (z i _)) = HolOs.coord (F m) i := by
    rw [pe _ (hz i)]
    exact holGerm_congr (hFu.mono (fun _ e => congrFun e i))

  have pj : Function.Injective (p ∘ π.anOs (g m)) := by
    apply (injective_iff_map_eq_zero (p.toAlgHom.toRingHom.comp _)).mpr
    intro a ha
    by_contra ne
    obtain ⟨a, hr, rfl⟩ := X.exists_regAt a
    have hol : HolAt (fun x => (g (u x)).1.eval a) (F m) := by
      refine RegAt.comp (g := fun y => (g y).1.eval a) ?_ hu
      rw [show u (F m) = m from huF.self_of_nhds]
      exact (π.regAt_eval hr).comp hg
    have ev := (holGerm_eq_iff hol (regAt_const (c := 0))).mp
      (by rw [← pe a hr, holGerm_const, map_zero]; exact ha)
    have := (hn (g m).1.support).1
    apply hdom (X.unitOpen a) (closure_nonempty_iff.mp
      ⟨_, hr.mem_closure_unitOpen (mem_nonZeroDivisors_of_ne_zero ne)⟩)
    filter_upwards [huF, hF.holAt.continuousAt.eventually ev] with x e he
    change u (F x) = x at e
    rw [e] at he
    exact fun h => (Scheme.pt.eval_ne_zero_iff _ _).mpr (isUnit_of_mem_unitOpen h) he

  intro v
  obtain ⟨w, rfl⟩ := π.isom hn hd _ _ _ p pt pj v
  refine ⟨q.tangent w, RingHom.Tangent.ext (fun a => ?_)⟩
  rw [Function.comp_apply, tgToTangent_apply, dHol_apply hg]
  rfl

/-- Normal branch principle. -/
public theorem normal_branch
    (hn : ∀ x, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x))
    (hd : topologicalKrullDim X ≤ d)
    (hm : HasDim m d) (g : M → π.An s) (hg : HolAt g m)
    (hi : Function.Injective (π.tgToTangent (g m) ∘ dHol g m))
    (hdom : ∀ U : X.Opens, (U : Set X).Nonempty → ∃ᶠ x in 𝓝 m, (g x).1.support ∈ U) :
    π.SmoothAt (g m).1.support ∧ HolIsoAt g m := by
  have hs := π.surj hn hd hm g hg hi hdom
  have smooth := π.smoothAt_of_param hm g hg rfl hs
  exact ⟨smooth, HolIsoAt.of_bijective_dHol_of_hasDim hm smooth.hasDim_an hg
    ⟨hi.of_comp, hs.of_comp_left smooth.bijective_tgToTangent.injective⟩⟩

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : SFT (Sp k)}
  {s : (Sp k).pt ℂ}
  {M : Type} [TopologicalSpace M] [Plots M] [ConnectedSpace M]
  {d : ℕ}

/-- Global form: Zariski dense map with closed range to a normal variety of
no greater dimension. Assume it composes into a smooth variety as an
immersion. Then the variety too is smooth, and the map is a surjective
local isomorphism. -/
public theorem normal_cover [Connectivity]
    (hm : ∀ m : M, HasDim m d)
    (p : Y ⟶ X) [Smooth X.π] [IsIntegral Y.X]
    (hn : ∀ y, IsDomain (Y.X.Os y) ∧ IsIntegrallyClosed (Y.X.Os y))
    (hd : topologicalKrullDim Y.X ≤ d)
    (g : M → Y.pt s) (hg : ∀ m, HolAt g m)
    (hdense : DenseRange (fun m => (g m).1.support))
    (hc : IsClosed (Set.range g))
    (hi : ∀ m, HolImmersionAt (p.pt ∘ g) m) :
    Smooth Y.π ∧ topologicalKrullDim Y.X = d ∧
      Function.Surjective g ∧ ∀ m, HolIsoAt g m := by
  have : CManifold M := ⟨fun m => ⟨_, hm m⟩⟩
  have h (m : M) : Y.π.SmoothAt (g m).1.support ∧ HolIsoAt g m := by
    refine Y.π.normal_branch hn hd (hm _) _ (hg m) ?_ ?_
    · intro v w e
      apply (hi m).injective_dHol
      apply (X.π.bijective_tgToTangent _).1
      change X.π.tgToTangent (p.hom.an p.over (g m))
        (dHol (fun x => p.hom.an p.over (g x)) m v) = X.π.tgToTangent _
          (dHol (fun x => p.hom.an p.over (g x)) m w)
      rw [dHol_comp (p.hom.regAt_an p.over _) (hg m),
        LinearMap.comp_apply, LinearMap.comp_apply,
        p.hom.tgToTangent_dHol_an, p.hom.tgToTangent_dHol_an]
      exact congrArg _ e
    · intro U hU
      exact mem_closure_iff_frequently.mp
        (Scheme.pt.dense_hol_preimage
          (fun x => regAt_subtype_val.comp (hg x)) U.isOpen
          (hdense.exists_mem_open U.isOpen hU) m)
  have ho : IsOpenMap g := isOpenMap_iff_nhds_le.mpr (fun m => (h m).2.map_nhds_eq.ge)
  have : ConnectedSpace (Y.pt s) := (Connectivity.conn_iff _ _).mpr inferInstance
  have hsurj := Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨hc, ho.isOpen_range⟩ (Set.range_nonempty _))
  refine ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun y => ?_), ?_, hsurj, fun m => (h m).2⟩
  · by_contra he
    have hu : IsOpen {y | Y.π.SmoothAt y} :=
      isOpen_iff_mem_nhds.mpr (fun _ => Scheme.Hom.SmoothAt.eventually)
    obtain ⟨z, hz⟩ := Y.π.exists_geom_of_locallyClosed s ⟨y, he⟩
      hu.isClosed_compl.isLocallyClosed
    obtain ⟨m, rfl⟩ := hsurj z
    exact hz (h m).1
  · obtain ⟨m⟩ := (inferInstance : Nonempty M)
    rw [← (h m).1.rdim_eq_of_irreducible,
      (h m).1.hasDim_an.unique ((h m).2.hasDim_iff.mp (hm m))]

end OAI.NumberTheory.Transcendence.Analytic

/-! ## The normalization in an extension

To construct the algebraic models we need also the residue property:
if Y normalizes X in a field K via y : Y(K), all elements of K
algebraic over the residue field from X come from the residue field
of y. The point y satisfies `IntegralLLP`; we show such
points have relatively algebraically closed eval-field.
-/

namespace OAI.NumberTheory.Transcendence.IntegralLLP

universe u

open AlgebraicGeometry.Scheme

variable {K L : Type u} [Field K] [Field L] {Y : Scheme.{u}}


private lemma lower {R : Type u} [CommRing R] [IsDomain R] [Algebra R L]
    (x : (Sp R).pt L) (hx : x.toRingHom = algebraMap R L)
    (a : L) (ha : IsAlgebraic x.evalField a) :
    IsAlgebraic R a := by
  let := ((algebraMap R L).codRestrict x.evalField (fun r => by
    rw [pt.evalField_eq_sp, hx]
    exact Subfield.subset_closure ⟨_, rfl⟩)).toAlgebra
  have : IsScalarTower R x.evalField L := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic R x.evalField := by
    constructor
    intro z
    obtain ⟨a, b, hb, e⟩ := (pt.mem_evalField_sp x _).mp z.2
    rw [hx] at hb e
    have eq : z = algebraMap R x.evalField a / algebraMap R x.evalField b :=
      Subtype.ext e
    rw [eq]
    have hb' : algebraMap R x.evalField b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hb')
      (isAlgebraic_algebraMap _) ?_
    rw [mul_div_cancel₀ _ hb']
    exact isAlgebraic_algebraMap _
  exact ha.restrictScalars R

private lemma affine
    {R : Type u} [CommRing R] {y : (Sp R).pt K} (hy : IntegralLLP y.hom)
    (j : K →+* L) (a : K) (ha : IsAlgebraic (y.map j).evalField (j a)) :
    a ∈ y.evalField := by
  let := y.toRingHom.toAlgebra
  let := (j.comp y.toRingHom).toAlgebra
  let g : K →ₐ[R] L := ⟨j, fun _ => rfl⟩
  have : IsIntegrallyClosedIn R K := ic_sp (by
    change IntegralLLP (Sp.pt y.toRingHom).hom
    rw [Sp.pt_toRingHom]
    exact hy)
  have inj := IsIntegralClosure.algebraMap_injective R R K
  have := inj.isDomain _
  have hh : IsAlgebraic R a :=
    (isAlgebraic_algHom_iff g g.injective).mp (lower _ (by simp; rfl) _ ha)
  obtain ⟨r, s, hr, e⟩ := hh.exists_smul_eq R
  have hr' : y.toRingHom r ≠ 0 := (map_ne_zero_iff _ inj).mpr hr
  refine (pt.mem_evalField_sp y a).mpr ⟨s, r, hr', (eq_div_iff hr').mpr ?_⟩
  rw [mul_comm]
  exact e

private lemma field_eq {X : Scheme.{u}} (i : X ⟶ Y) [SurjectiveOnStalks i] (y : X.pt K) :
    (i.pt y).evalField = y.evalField := by
  apply SetLike.coe_injective
  rw [pt.coe_evalField, pt.coe_evalField, pt.range_eval_pt]

public theorem mem_evalField
    {y : Y.pt K} (hy : IntegralLLP y.hom)
    (j : K →+* L) (a : K) (ha : IsAlgebraic (y.map j).evalField (j a)) :
    a ∈ y.evalField := by
  obtain ⟨idx, hidx⟩ : ∃ idx, y.support ∈ Set.range (Y.affineCover.f idx) :=
    ⟨_, Y.affineCover.covers y.support⟩
  let i := Y.affineCover.f idx
  obtain ⟨y, rfl⟩ := (pt.mem_range_pt_iff i y).mpr hidx
  rw [field_eq]
  rw [← pt.pt_map, field_eq] at ha
  apply affine _ j a ha
  apply hy.base_change (p := i) (i := 𝟙 _)
  exact .of_horiz_isIso_mono ⟨Category.id_comp _⟩

end OAI.NumberTheory.Transcendence.IntegralLLP

namespace AlgebraicGeometry.SFT

open Scheme

variable {k : Type} [Field k] [CharZero k] {X Z : SFT (Sp k)}

public lemma normalize_reference (t : Z ⟶ X) (z : Z.X)
    (d : ℕ) (hd : Order.height (t.hom z) ≤ d) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (y : Y.X.pt (Z.X.residueField z)),
      IsIntegral Y.X ∧ (∀ x, IsDomain (Y.X.Os x) ∧ IsIntegrallyClosed (Y.X.Os x)) ∧
      topologicalKrullDim Y.X ≤ d ∧ IsFinite p.hom ∧
      p.hom.pt y = t.hom.pt (Z.X.ptRes z) ∧
      (∀ x, x ≤ y.support) ∧ IntegralLLP y.hom := by
  let x := t.hom.pt (Z.X.ptRes z)
  have : IsFinite x.hom.fromNormalization :=
    x.hom.finite_fromNormalization X.π (by
      have e : x.hom ≫ X.π = (Z.π.pt (Z.X.ptRes z)).hom := by
        change (_ ≫ t.hom) ≫ _ = _ ≫ Z.π
        rw [Category.assoc, t.over]
      rw [e]
      exact (Z.π.fpAt z).essFiniteType_res)
  have : IsSFT (x.hom.fromNormalization ≫ X.π) := ⟨⟩
  let Y := SFT.mk _ (x.hom.fromNormalization ≫ X.π)
  let p : Y ⟶ X := ⟨x.hom.fromNormalization, rfl⟩
  let y : Y.X.pt _ := ⟨x.hom.toNormalization⟩
  have hp : IsFinite p.hom := (inferInstance : IsFinite x.hom.fromNormalization)
  have e : p.hom.pt y = t.hom.pt (Z.X.ptRes z) :=
    Scheme.pt.ext x.hom.toNormalization_fromNormalization
  have hy (w : Y.X) : w ≤ y.support := by
    rw [le_iff_specializes, specializes_iff_mem_closure]
    refine closure_mono ?_ (x.hom.toNormalization.denseRange w)
    rintro _ ⟨a, rfl⟩
    exact Set.mem_singleton_iff.mpr
      (congrArg x.hom.toNormalization (Subsingleton.elim a _))
  refine ⟨Y, p, y, (inferInstance : IsIntegral x.hom.normalization),
    x.hom.normal_normalization, ?_, hp, e, hy, IntegralLLP.toNormalization x.hom⟩
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  refine iSup_le (fun w => ?_)
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  refine (Order.height_mono (hy w)).trans
    ((Order.height_le_height_apply_of_strictMono p.hom
      p.hom.strictMono_of_locallyQuasiFinite _).trans ?_)
  rwa [← Scheme.pt.support_pt, e, Scheme.pt.support_pt, Scheme.pt.support_ptRes]

end AlgebraicGeometry.SFT
