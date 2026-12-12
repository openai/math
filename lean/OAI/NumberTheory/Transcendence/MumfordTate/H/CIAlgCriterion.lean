module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgJacSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgTangent
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Proj.Separates
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Jacobian criterion for complete intersections

The locus of goodness descends along arbitrary changes of base.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open MvPolynomial Function
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable (f : Eqns P R)

@[expose] def GoodAt (x : f.scheme.X) : Prop :=
  f.scheme.π.SmoothAt x ∧ f.scheme.π.rdim x = P.m

theorem good_iff : f.Good ↔ ∀ x, f.GoodAt x :=
  ⟨fun h x => ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mp h.smooth x, h.rdim x⟩,
    fun h => ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => (h x).1), fun x => (h x).2⟩⟩

theorem isOpen_goodAt : IsOpen {x | f.GoodAt x} :=
  isOpen_iff_forall_mem_open.mpr fun x h => by
    have h : f.GoodAt x := h
    exact mem_nhds_iff.mp ((h.1.eventually.and h.1.eventually_rdim).mono fun _ ⟨hs,e⟩ =>
      ⟨hs, e.trans h.2⟩)

local notation "Y" => (Sp R ⨯ PSpace P.J : Scheme)
local notation "π" => (prod.fst : (Y) ⟶ _)

instance : IsClosedImmersion f.project := inferInstanceAs (IsClosedImmersion f.ι.hom)

theorem stalk_ker (y : Y) :
    f.project.ker.stalk y = Ideal.span (Set.range fun i => PSpace.poly (f i) y) := by
  rw [show f.project.ker = f.idealSheaf from f.ker_ι]
  exact PSpace.stalk_zeroIdeal ..

open Scheme.IdealSheafData in
instance : LocallyOfFinitePresentation f.project := by
  apply Scheme.Hom.fp_iff_fg_ker.mpr
  choose D hD using fun i => exists_ideal_line (PSpace.reg_poly (f.homog i))
  have : f.project.ker = iSup D := by
    refine ext_stalk fun y => ?_
    simp only [stalk_ker, stalk_iSup, hD]
    rw [Ideal.span_range_eq_iSup]
  rw [this]
  exact fg_iSup fun i => fg_line (PSpace.reg_poly (f.homog i)) (hD i)

theorem goodAt_iff_coord (x : f.scheme.X) :
    f.GoodAt x ↔ (π).Coord (f.project x) (fun i => PSpace.poly (f i) (f.project x)) := by
  rw [GoodAt, ← project_fst]
  have d : (π).rdim (f.project x) = P.m + Nat.card P.I := by
    rw [PSpace.rdim_fst, Nat.card_fin, Nat.card_fin]; rfl
  refine ⟨fun ⟨h,h'⟩ => Scheme.Hom.coord_of_closed h ((π).smoothAt _) (f.stalk_ker _)
    (by rw [d,h']), fun h => ⟨h.closed (f.project.fpAt _) (f.stalk_ker _),
      Nat.add_right_cancel ((h.rdim_closed (f.stalk_ker _)).symm.trans d)⟩⟩

/-- Elementary chain rule for point derivations on polynomials. -/
theorem diff_poly {R A B ι : Type} [CommRing R] [CommRing A] [CommRing B]
    [Fintype ι] (e : MvPolynomial ι R →+* A) (g : A →+* B)
    (v : A →+ B) (hv : ∀ a b, v (a*b) = g a * v b + g b * v a)
    (hb : ∀ c, v (e (C c)) = 0)
    (p : MvPolynomial ι R) :
    v (e p) = ∑ j, g (e (pderiv j p)) * v (e (X j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp [hb]
  | add p q h h' => simp [h, h', add_mul, Finset.sum_add_distrib]
  | mul_X p i h =>
    simp [apply_ite e, apply_ite g, pderiv_X, Pi.single_apply, hv, h, add_mul, mul_assoc,
      Finset.sum_add_distrib, ite_mul, Finset.mul_sum]

variable (x : f.scheme.X)

private theorem chain (a : f.scheme.X.Os x →+* S)
    (v : ((π).mapOs (f.project x)).Tangent (a.comp (f.project.mapOs x))) (i : P.I) :
    v (PSpace.poly (f i) (f.project x)) =
      ((f.jac x).map a *ᵥ fun j => v (PSpace.relX (Sp R) j (f.project x))) i := by
  let e := (Pi.evalRingHom (Y).Os (f.project x)).comp (PSpace.poly (ι := P.J) (R := R))
  refine (diff_poly e _ (AddMonoidHom.mk' v (map_add v)) v.leibniz
    (fun c => ?_) (f i)).trans (Finset.sum_congr rfl fun j _ => ?_)
  · change v (PSpace.poly _ _) = 0
    rw [PSpace.poly_C, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply]
    exact v.base _
  · change a (f.project.mapOs x (PSpace.poly _ _)) * v (PSpace.poly _ _) =
      a (f.pol _ x) * v _
    rw [← f.rawMap_poly, PSpace.poly_X]
    rfl

theorem surjective_jac (h : f.GoodAt x) (a : f.scheme.X.Os x →+* S) :
    Surjective ((f.jac x).map a).mulVec := by
  intro t
  obtain ⟨v,hv⟩ := ((f.goodAt_iff_coord x).mp h).formal.surjective_evalPi
    (a.comp (f.project.mapOs x)) t
  exact ⟨_, funext fun i => (chain f x a v i).symm.trans (congrFun hv i)⟩

theorem jac_right_inv (h : f.GoodAt x) :
    ∃ B : Matrix P.J P.I (f.scheme.X.Os x), f.jac x * B = 1 := by
  choose b hb using fun j => f.surjective_jac x h (RingHom.id _) ((1 : Matrix P.I P.I _).col j)
  exact ⟨.of fun i j => b j i, Matrix.ext fun i j => congrFun (hb j) i⟩

local notation "z" => PSpace.relX (ι := P.J) (Sp R)

/-- Radial direction supplements projective tangent space. -/
private theorem cone_tangent (y : Y) (b : (Y).Os y →+* K) [IsLocalHom b]
    (u : P.J → K) :
    ∃ (v : ((π).mapOs y).Tangent b) (c : K),
      u = (fun j => v (z j y)) - c • (fun j => b (z j y)) := by
  obtain ⟨p,e,rfl⟩ : ∃ (p : (Y).pt K) (e : p.support = y), b = p.evalOs' y e :=
    ⟨((Y).ptOs y).map b, by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs], by simp⟩
  subst y
  let d := RingHom.Tangent.evalPi ((π).mapOs p.support) p.evalOs (fun j => z j p.support)
  let ℓ : (π).Tangent p × K →ₗ[K] (P.J → K) :=
    d.comp (LinearMap.fst ..) -
    (LinearMap.snd ..).smulRight (fun j => p.eval (z j))
  suffices Surjective ℓ from
    let ⟨⟨v,c⟩,h⟩ := this u; ⟨v,c,h.symm⟩
  have := Module.Finite.of_basis (((π).smoothAt p.support).basis_tangent.some)
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank,
    injective_iff_map_eq_zero]
  · rintro ⟨v,c⟩ h
    have : Mono (prod.lift π prod.snd) := by rw [prod.lift_fst_snd]; infer_instance
    obtain ⟨rfl,rfl⟩ := (PSpace.hasCoords_relX _).jetSeparatesAt π _ p rfl v c
      (fun j => sub_eq_zero.mp (congrFun h j))
    rfl
  · rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      ((π).smoothAt p.support).finrank_tangent, PSpace.rdim_fst, Nat.card_fin, Fintype.card_fin]
    rfl

theorem jac_mul_coord : f.jac x *ᵥ (fun j => f.coord j x) = 0 := by
  ext i
  change (∑ j, f.pol (pderiv j (f i)) x * f.coord j x) = 0
  have h := congrArg f.pol (f.homog i).sum_X_mul_pderiv
  simpa [map_sum, pol_self, mul_comm] using congrFun h x

theorem goodAt_iff_jac (a : f.scheme.X.Os x →+* K) [IsLocalHom a] :
    f.GoodAt x ↔ Surjective ((f.jac x).map a).mulVec := by
  refine ⟨fun h => f.surjective_jac x h a, fun h => ?_⟩
  have hs := (π).smoothAt (f.project x)
  refine (f.goodAt_iff_coord x).mpr ⟨hs.fpAt,
    (RingHom.formalCoord_iff_surjective_evalPi hs.formal hs.fpAt.essFiniteType
      (a.comp (f.project.mapOs x))).mpr (fun t => ?_)⟩
  obtain ⟨u,hu⟩ := h t
  obtain ⟨v,c,e⟩ := cone_tangent _ (a.comp (f.project.mapOs x)) u
  have hz : ((f.jac x).map a) *ᵥ
      (fun j => (a.comp (f.project.mapOs x)) (z j (f.project x))) = 0 :=
    funext fun i => (a.map_mulVec _ (fun j => f.coord j x) i).symm.trans
      (by rw [jac_mul_coord, Pi.zero_apply, map_zero]; rfl)
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, hz, smul_zero, sub_zero] at hu
  exact ⟨v, funext fun i => (chain f x a v i).trans (congrFun hu i)⟩

section Base

variable (a : R →+* S) {f' : Eqns P S} (h : f.map a = f')

theorem jac_cart (x' : f'.scheme.X) :
    (f.jac ((f.cart a h).hom x')).map ((f.cart a h).hom.mapOs x') = f'.jac x' := by
  subst f'
  ext i j
  change (f.cart a rfl).hom.rawMap (f.pol (pderiv j (f i))) x' =
    (f.map a).pol (pderiv j (f.map a i)) x'
  rw [cart_pol, map_apply, pderiv_map]

theorem goodAt_cart (x' : f'.scheme.X) :
    f.GoodAt ((f.cart a h).hom x') ↔ f'.GoodAt x' := by
  rw [f.goodAt_iff_jac _ ((IsLocalRing.residue _).comp ((f.cart a h).hom.mapOs x')),
    f'.goodAt_iff_jac x' (IsLocalRing.residue _), ← f.jac_cart a h]
  rfl

/-- Largest open of the base where the equations give smooth
complete intersections. -/
def locus : (Sp R).Opens := ⟨(f.scheme.π '' {x | f.GoodAt x}ᶜ)ᶜ,
  (f.scheme.π.isClosedMap _ f.isOpen_goodAt.isClosed_compl).isOpen_compl⟩

theorem mem_locus (p : Sp R) :
    p ∈ f.locus ↔ ∀ x, f.scheme.π x = p → f.GoodAt x := by
  change p ∉ (_ '' _ᶜ) ↔ _
  simp [Set.mem_image, not_imp_not]

theorem good_iff_locus : f.Good ↔ ∀ p, p ∈ f.locus := by
  simp_rw [mem_locus]
  rw [good_iff]
  exact ⟨fun h _ x _ => h x, fun h x => h _ x rfl⟩

include h in
theorem mem_locus_map (p : Sp S) :
    p ∈ f'.locus ↔ Sp.map a p ∈ f.locus := by
  rw [mem_locus, mem_locus]
  refine ⟨fun hp x e => ?_, fun hp x e => (f.goodAt_cart a h x).mp (hp _ ?_)⟩
  · obtain ⟨y,rfl,hy⟩ := Scheme.exists_preimage_of_isPullback (f.cart a h).pb x p e
    exact (f.goodAt_cart a h y).mpr (hp y hy)
  · rw [← Scheme.Hom.comp_apply, (f.cart a h).over, Scheme.Hom.comp_apply, e]

include h in
theorem good_iff_map : f'.Good ↔ ∀ p, Sp.map a p ∈ f.locus := by
  simp_rw [good_iff_locus, f.mem_locus_map a h]

open IsLocalRing

theorem good_iff_closed [IsLocalRing R] :
    f.Good ↔ (show Sp R from closedPoint R) ∈ f.locus := by
  rw [good_iff_locus]
  refine ⟨fun h => h _, fun h p => ?_⟩
  exact (specializes_closedPoint p).mem_open f.locus.isOpen h

include h in
theorem good_iff_of_local [IsLocalRing R] [IsLocalRing S] [IsLocalHom a] :
    f'.Good ↔ f.Good := by
  rw [good_iff_closed, good_iff_closed, f.mem_locus_map a h,
    show Sp.map a (closedPoint S) = closedPoint R from comap_closedPoint a]

theorem good_iff_residue [IsLocalRing R] :
    f.Good ↔ (f.map (residue R)).Good :=
  (f.good_iff_of_local _ rfl).symm

end Base

theorem independent_iff_surj {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J K) :
    LinearIndependent K M.row ↔ Surjective M.mulVec := by
  classical
  constructor
  · intro h
    apply (LinearMap.range_eq_top (f := M.mulVecLin)).mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact h.rank_matrix
  · intro h
    refine Matrix.vecMul_injective_iff.mp (fun u v e => funext fun i => ?_)
    change u ᵥ* M = v ᵥ* M at e
    obtain ⟨t,ht⟩ := h (Pi.single i 1)
    rw [← mul_one (u i), ← mul_one (v i), ← dotProduct_single, ← dotProduct_single,
      ← ht, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, e]

section Pt

variable [IsLocalRing S] (p : f.scheme.X.pt S)

@[expose] def base : R →+* S := (f.scheme.π.pt p).toRingHom

@[expose] def vec : P.J → S := fun j => p.eval (f.coord j)

theorem eval_map (q : MvPolynomial P.J R) :
    eval (f.vec p) (MvPolynomial.map (f.base p) q) = p.eval (f.pol q) := by
  induction q using MvPolynomial.induction_on with
  | C => simp [base]
  | add _ _ h h' => simp [h,h']
  | mul_X _ _ h => simp [h,vec]

theorem eval_vec_self (i : P.I) :
    eval (f.vec p) (f.map (f.base p) i) = 0 := by
  rw [map_apply, eval_map, pol_self, map_zero]

theorem rep_vec :
    PSpace.Rep ((f.project ≫ prod.snd).pt p) (f.vec p) :=
  ((PSpace.hasCoords_relX _).comp f.project).rep p

theorem vec_ne_zero : f.vec p ≠ 0 := by
  obtain ⟨j,h⟩ := (f.rep_vec p).unimod.exists_isUnit
  intro e
  rw [e] at h
  exact h.ne_zero rfl

end Pt

theorem exists_vec (a : R →+* K) (w : P.J → K) (hw : w ≠ 0)
    (hz : ∀ i, eval w (f.map a i) = 0) :
    ∃ (p : f.scheme.X.pt K) (u : Kˣ), f.base p = a ∧ u • f.vec p = w := by
  have hwu : PSpace.Unimod w := by simpa [PSpace.unimod_iff, funext_iff] using hw
  let y : (Y).pt K := ⟨prod.lift (Sp.pt a).hom (PSpace.ofVec w hwu).hom⟩
  have hy : PSpace.Rep ((prod.snd : (Y) ⟶ _).pt y) w := by
    convert PSpace.rep_ofVec w hwu
    exact Scheme.pt.ext (prod.lift_snd ..)
  have hy' : ((π).pt y).toRingHom = a := by
    rw [show (π).pt y = Sp.pt a from Scheme.pt.ext (prod.lift_fst ..)]
    simp
  have hk : f.project.ker ≤ y.hom.ker := by
    rw [show f.project.ker = f.idealSheaf from f.ker_ι]
    refine (PSpace.zeroIdeal_le_ker_iff ..).mpr (fun i =>
      (hy.rawMap_poly_eq_zero_iff (f.homog i)).mpr ?_)
    rw [hy']
    exact (MvPolynomial.eval_map a w _).symm.trans (hz i)
  let p : f.scheme.X.pt K := ⟨IsClosedImmersion.lift _ _ hk⟩
  have hp : p.hom ≫ f.project = y.hom := IsClosedImmersion.lift_fac ..
  have hpt {T : Scheme} (m : (Y) ⟶ T) : (f.project ≫ m).pt p = m.pt y :=
    Scheme.pt.ext ((Category.assoc ..).symm.trans (congrArg (· ≫ m) hp))
  rw [← hpt] at hy
  rw [← hpt, project_fst] at hy'
  obtain ⟨u,e⟩ := (f.rep_vec p).exists_unit_smul hy
  exact ⟨p,u,hy',e⟩

@[expose] def jacEval (a : R →+* S) (w : P.J → S) : Matrix P.I P.J S :=
  .of fun i j => eval w (pderiv j (f.map a i))

theorem jacEval_vec [IsLocalRing S] (p : f.scheme.X.pt S) :
    f.jacEval (f.base p) (f.vec p) = (f.jac p.support).map p.evalOs := by
  ext i j
  rw [jacEval, Matrix.of_apply, map_apply, pderiv_map, eval_map]
  rfl

theorem jacEval_smul (a : R →+* S) (w : P.J → S) (u : S) (i : P.I) (j : P.J) :
    f.jacEval a (u • w) i j = u ^ (P.d i - 1) * f.jacEval a w i j :=
  PSpace.hom_eval_scale (((f.map a).homog i).pderiv (i := j)) (eval (u • w)) (eval w) u (by simp) (by simp)

theorem goodAt_iff_jacEval (p : f.scheme.X.pt K) :
    f.GoodAt p.support ↔ LinearIndependent K (f.jacEval (f.base p) (f.vec p)).row := by
  rw [jacEval_vec, independent_iff_surj, f.goodAt_iff_jac _ p.evalOs]

variable {f} in
theorem Good.independent (hf : f.Good) (a : R →+* K) (w : P.J → K)
    (hw : w ≠ 0) (hz : ∀ i, eval w (f.map a i) = 0) :
    LinearIndependent K (f.jacEval a w).row := by
  obtain ⟨p,u,rfl,rfl⟩ := f.exists_vec a w hw hz
  have h := ((f.goodAt_iff_jacEval p).mp (f.good_iff.mp hf _)).units_smul
    (fun i => u ^ (P.d i - 1))
  convert h using 1
  funext i j
  simpa [Units.smul_def] using f.jacEval_smul (f.base p) (f.vec p) u i j

theorem jacobian_criterion :
    f.Good ↔ ∀ (K : Type) [Field K] (a : R →+* K)
      (w : P.J → K), w ≠ 0 → (∀ i, eval w (f.map a i) = 0) →
        LinearIndependent K (fun i j => eval w (pderiv j (f.map a i))) := by
  refine ⟨fun hf _ _ => hf.independent, fun h => f.good_iff.mpr fun x => ?_⟩
  let p := (f.scheme.X.ptOs x).map (IsLocalRing.residue _)
  have e : p.support = x := by
    rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]
  rw [← e]
  exact (f.goodAt_iff_jacEval p).mpr (h _ _ _ (f.vec_ne_zero p) (f.eval_vec_self p))

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

theorem JacSpec.assemblyStep : JacSpec where
  right_inv hf x := Eqns.jac_right_inv _ x ((Eqns.good_iff _).mp hf x)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
