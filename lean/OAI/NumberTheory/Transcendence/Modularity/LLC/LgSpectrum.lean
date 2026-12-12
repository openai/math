module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBridge
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TH
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmPi
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

/-!
# Adelic Eichler–Shimura spectrum and the 2-dimensional representation

Write H for generic Tate-twisted etale cohomology H¹, adelic limit.
A = weight 2 adelic holomorphic cusp forms.
Fix comparison data as in `EtBridge`. We obtain:

* Adelic Eichler–Shimura: H ≃ A².
* Finite levels exactly the invariants: HLevel.
* For each simple packet f, a 2-dimensional representation on its
  multiplicity space in H. Continuous and odd.
* Support on parabolic classes.

Auxiliary input for modularity in Paper 6.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Nat (Primes)
open Arith Matrix
open scoped CScalar

structure Spec (p : Primes) where
  pat : GalPat p
  cmp : pat.Cmp

namespace Spec

variable {p : Primes} (S : Spec p)

abbrev Forms := Rep.pi (fun _ : Fin 2 => A.rep 2)

def esLevel (m : Lvl) :
    (HSys p).V m ≃ₗ[ℂ] (Fin 2 → (A.rep 2).Fixed (K m)) :=
  (hEquiv p m).symm.trans (S.cmp.es m)

def realization : (HSys p).Realization Forms where
  ι m := LinearMap.pi fun i =>
    ((A.rep 2).Fixed (K m)).subtype ∘ₗ LinearMap.proj i ∘ₗ (S.esLevel m).toLinearMap
  comm {m n _} h x := by
    obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
    funext i
    rw [act_hEquiv p h]
    change (S.cmp.es _ ((hEquiv p _).symm (hEquiv p _ _)) i).val =
      (A.rep 2).ρ _ (S.cmp.es _ ((hEquiv p _).symm (hEquiv p _ _)) i)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact S.cmp.es_pull h x i
  inj m _ _ h := by exact (S.esLevel m).injective (funext fun i => Subtype.ext (congrFun h i))
  full m := by
    intro x h
    let x' (i) : (A.rep 2).Fixed (K m) :=
      ⟨x i, (Rep.mem_Fixed _).mpr fun g hg => congrFun ((Rep.mem_Fixed _).mp h g hg) i⟩
    obtain ⟨y,hy⟩ := (S.esLevel m).surjective x'
    exact ⟨y,funext fun i => congrArg Subtype.val (congrFun hy i)⟩

end Spec

theorem HLevel.assemblyStep (he : EtBridge) : HLevel :=
  ⟨fun p => let ⟨P, ⟨C⟩⟩ := he p
    (Spec.realization ⟨P,C⟩).sys_full⟩

namespace Spec

variable {p : Primes} (S : Spec p) [Packets]

open Filter in
lemma forms_smooth : Forms.IsSmooth := by
  have hs : (A.rep 2).IsSmooth := by
    intro x
    induction x using A.span_induction (m := 0) with
    | zero => exact Eventually.of_forall fun _ => map_zero _
    | add x y hx hy =>
        filter_upwards [hx,hy] with g h1 h2
        rw [map_add, h1, h2]
    | single f x =>
        filter_upwards [f.gl_ai.smooth x] with g h
        rw [← f.incl.map_ρ, h]
  intro x
  filter_upwards [eventually_all.mpr (fun i => hs (x i))] with g h using funext h

abbrev ad (p : Primes) : Rep ℂ GLAd := (H p).pull (MonoidHom.inl _ _)

def es : (ad p).Equiv' Forms where
  toLinearEquiv := (S.realization.equiv forms_smooth).toLinearEquiv
  isIntertwining' g := by
    rw [show (ad p).ρ g = _ from H_ad p g]
    exact (S.realization.equiv forms_smooth).isIntertwining' _

lemma es_iH (m x i) : S.es (iH p m x) i = (S.cmp.es m x i).val := by
  change (S.cmp.es m ((hEquiv p _).symm (hEquiv p _ _)) i).val = _
  rw [LinearEquiv.symm_apply_apply]

lemma es_conj (x i) : S.es ((H p).ρ (1,conjQ) x) i = S.es x i.rev := by
  obtain ⟨m,y,rfl⟩ := exists_iH p x
  rw [gal_iH, es_iH, es_iH, S.cmp.es_conj]

variable (f : NF 0)

/- The next three decomposition API helpers as in Aut/PacketResults
(private lemmas there). -/

def part : (A.rep 2).Hom' f.gl := by
  classical exact (Rep.dsumProj (A.parts 0) f).comp' (A.decomp 0).symm.toIntertwiningMap

lemma part_ext {x y : A.rep 2} (h : ∀ f : NF 0, part f x = part f y) : x = y := by
  classical exact (A.decomp 0).symm.injective (Rep.dsum_ext _ h)

lemma part_incl (x) : part f (f.incl x) = x := by
  classical
  rw [← A.decomp_In]
  change Rep.dsumProj _ _ ((A.decomp 0).symm _) = x
  rw [(A.decomp 0).symm_apply_apply, Rep.dsumProj_In]

lemma part_mem_space (x : A.rep 2) (hx : x ∈ f.space) : f.incl (part f x) = x :=
  congrArg f.incl (part_incl f ⟨x,hx⟩)

lemma part_ne (g : NF 0) (h : g ≠ f) (L : g.gl.Hom' (A.rep 2)) (x) :
    part f (L x) = 0 :=
  DFunLike.congr_fun
    (g.gl_ai.irred.eq_zero f.gl_ai.irred (mt (g.gl_inj f) h) ((part f).comp' L)) x

lemma part_scalar (L : f.gl.Hom' (A.rep 2)) : ∃ a : ℂ, ∀ x, L x = a • f.incl x := by
  obtain ⟨a, ha⟩ := f.gl_ai.scalar ((part f).comp' L)
  refine ⟨a, fun x => part_ext fun g => ?_⟩
  rw [map_smul]
  rcases eq_or_ne f g with rfl | h
  · rw [part_incl]; exact ha x
  · rw [part_ne g _ h, part_ne g _ h, smul_zero]

def leg (i : Fin 2) : (ad p).Hom' (A.rep 2) :=
  (Rep.piProj _ i).comp' S.es.hom'

abbrev mult (p : Primes) (f : NF 0) := (H p).mult f.gl

abbrev Pair := Fin 2 → ℂ

def toMult : Pair →ₗ[ℂ] mult p f where
  toFun a := (Rep.Equiv'.hom' S.es.symm).comp' (Rep.piLift fun i => a i • f.incl)
  map_add' a b := by
    refine DFunLike.ext _ _ fun x => ?_
    change S.es.symm (fun i => (a i + b i) • _) =
      S.es.symm (fun i => a i • _) + S.es.symm (fun i => b i • _)
    rw [← map_add]
    exact congrArg _ (funext fun _ => add_smul ..)
  map_smul' c a := by
    refine DFunLike.ext _ _ fun x => ?_
    change S.es.symm (fun i => (c * a i) • _) =
      c • S.es.symm (fun i => a i • _)
    rw [← map_smul]
    exact congrArg _ (funext fun _ => mul_smul ..)

lemma es_toMult (a x i) : S.es (S.toMult f a x) i = a i • f.incl x :=
  congrFun (S.es.apply_symm_apply _) i

lemma toMult_bijective : Function.Bijective (S.toMult f) := by
  constructor
  · have := f.gl_ai.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (0 : f.gl)
    intro a b h
    funext i
    refine smul_left_injective ℂ ((map_ne_zero_iff f.incl f.incl_injective).mpr hx) ?_
    beta_reduce
    rw [← S.es_toMult f a x i, ← S.es_toMult f b x i, h]
  · intro L
    choose a ha using fun i => part_scalar f ((S.leg i).comp' L)
    refine ⟨a, DFunLike.ext _ _ fun x => S.es.injective (funext fun i => ?_)⟩
    rw [es_toMult]
    exact (ha i x).symm

def basis : Pair ≃ₗ[ℂ] mult p f :=
  LinearEquiv.ofBijective (S.toMult f) (S.toMult_bijective f)

/-- The 2-dimensional Galois representation of f in the ES basis. -/
def rho : GR GQ ℂ :=
  (toLinAlgEquiv'.symm.toMonoidHom.comp
    (((S.basis f).symm.conjAlgEquiv ℂ).toMonoidHom.comp (mult p f).ρ)).toHomUnits

lemma basis_mulVec (σ a) :
    S.basis f ((S.rho f σ).val *ᵥ a) = (mult p f).ρ σ (S.basis f a) := by
  rw [← toLinAlgEquiv'_apply]
  change S.basis f ((toLinAlgEquiv' (toLinAlgEquiv'.symm _)) _) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (S.basis f).apply_symm_apply _

lemma es_basis (a x i) : S.es (S.basis f a x) i = a i • f.incl x :=
  S.es_toMult f a x i

lemma gal_basis (σ a x) :
    (H p).ρ (1,σ) (S.basis f a x) = S.basis f ((S.rho f σ).val *ᵥ a) x := by
  rw [basis_mulVec]; rfl

lemma rho_conj_mulVec (a i) :
    ((S.rho f conjQ).val *ᵥ a) i = a i.rev := by
  have := f.gl_ai.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : f.gl)
  refine smul_left_injective ℂ ((map_ne_zero_iff f.incl f.incl_injective).mpr hx) ?_
  have h := S.es_conj (S.basis f a x) i
  rw [gal_basis, es_basis, es_basis] at h
  exact h

lemma rho_conj (i j) : (S.rho f conjQ).val i j = if i.rev = j then 1 else 0 := by
  have h := S.rho_conj_mulVec f (Pi.single j 1) i
  rwa [mulVec_single_one, Pi.single_apply] at h

lemma odd : (S.rho f).det conjQ = -1 := by
  apply Units.ext
  change (S.rho f conjQ).val.det = -1
  simp [Matrix.det_fin_two, rho_conj]

lemma tr_conj : (S.rho f).tr conjQ = 0 := by
  simp [GR.tr, Matrix.trace, rho_conj]

lemma continuous [EtCellContinuous.{0}] [EtFinite] :
    Continuous ((S.rho f).map (ιp p).symm.toRingHom) := by
  have := f.gl_ai.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : f.gl)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ
    ((map_ne_zero_iff f.incl f.incl_injective).mpr hx)
  refine GR.continuous_iff.mpr fun i j =>
    (H_continuous p (L ∘ₗ (S.leg i).toLinearMap) (S.basis f (Pi.single j 1) x)).congr ?_
  intro σ
  change (ιp p).symm (L (S.es ((H p).ρ (1,σ) (S.basis f (Pi.single j 1) x)) i)) = (ιp p).symm ((S.rho f σ).val i j)
  rw [gal_basis, es_basis, mulVec_single_one, map_smul, hL, smul_eq_mul, mul_one]
  rfl

def proj (i : Fin 2) : (ad p).Hom' f.gl := (part f).comp' (S.leg i)

lemma proj_def (i x) : S.proj f i x = part f (S.es x i) := rfl

lemma proj_ext {x y : H p}
    (h : ∀ (f : NF 0) i, S.proj f i x = S.proj f i y) : x = y :=
  S.es.injective (funext fun i => part_ext fun f => h f i)

lemma proj_basis (i a x) : S.proj f i (S.basis f a x) = a i • x := by
  rw [proj_def, es_basis, map_smul, part_incl]

lemma proj_basis_ne (g : NF 0) (hne : f ≠ g) (i a x) :
    S.proj f i (S.basis g a x) = 0 := by
  rw [proj_def, es_basis, map_smul, part_ne f _ hne.symm, smul_zero]

lemma induction {P : H p → Prop} (x : H p) (zero : P 0)
    (single : ∀ (f : NF 0) a y, P (S.basis f a y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨x',rfl⟩ := S.es.symm.surjective x
  rw [← Finset.univ_sum_single x', Fin.sum_univ_two, map_add]
  suffices ∀ i y, P (S.es.symm (Pi.single i y)) from add _ _ (this ..) (this ..)
  intro i y
  induction y using A.span_induction (m := 0) with
  | zero => rw [Pi.single_zero, map_zero]; exact zero
  | add x y hx hy => rw [Pi.single_add, map_add]; exact add _ _ hx hy
  | single f y =>
    have : S.es.symm (Pi.single i (f.incl y)) = S.basis f (Pi.single i 1) y := by
      apply S.es.injective
      rw [S.es.apply_symm_apply]
      funext j
      rw [es_basis, Pi.single_apply, Pi.single_apply]
      split <;> simp
    rw [this]; exact single ..

lemma proj_gal (i σ x) :
    S.proj f i ((H p).ρ (1,σ) x) =
      ∑ j, (S.rho f σ).val i j • S.proj f j x := by
  induction x using S.induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, smul_add]
  | single g a y =>
    rw [gal_basis]
    rcases eq_or_ne f g with rfl | h
    · rw [proj_basis, Matrix.mulVec, dotProduct, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [proj_basis, mul_smul]
    · rw [proj_basis_ne _ _ _ h]
      exact (Finset.sum_eq_zero fun j _ => by rw [proj_basis_ne _ _ _ h, smul_zero]).symm

lemma es_gal {x : H p} (hx : ∀ i, S.es x i ∈ f.space) (σ i) :
    S.es ((H p).ρ (1,σ) x) i =
      ∑ j, (S.rho f σ).val i j • S.es x j := by
  refine part_ext fun g => ?_
  rw [← proj_def, proj_gal, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, proj_def]
  rcases eq_or_ne f g with rfl | h
  · rfl
  · rw [← part_mem_space f _ (hx j), part_ne _ _ h, smul_zero, smul_zero]

lemma supports : S.pat.Supports S.rho := by
  intro f m x hx σ i
  obtain ⟨y,rfl⟩ := (S.cmp.cx m).surjective x
  have hy : ∀ j, S.es (iH p m y) j ∈ f.space := fun j => by rw [es_iH]; exact hx j
  rw [← S.cmp.cx_gal]
  apply Subtype.ext
  change (S.cmp.es m (galOneC p (X m) σ y) i).val = _
  rw [← es_iH, ← gal_iH, S.es_gal f hy, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [es_iH]; rfl

/-! ## Multiplicity for away from q -/

end Spec

namespace Spec

variable (f : NF 0) (q : Primes)

abbrev MA (f : NF 0) (q : Primes) :=
  (f.away {q}).Hom' ((A.rep 2).res' (GLAd.Away {q}))

lemma split_act (g : GLAd.Away {q}) :
    (A.onHere 2 q).ρ (g,1) = (A.rep 2).ρ g := by
  change (A.rep 2).ρ ((GLAd.splitHere q).symm (g,1)) = _
  simp [GLAd.splitHere_symm]

def unsplit : (A.onHere 2 q).mult (f.away {q}) ≃ₗ[ℂ] MA f q where
  toFun L := Rep.hom _ _ L.toLinearMap fun g x => by
    change L _ = (A.rep 2).ρ g _
    rw [← split_act]
    exact Rep.mult_apply_ρ ..
  invFun L := Rep.hom _ _ L.toLinearMap fun g x => by
    change L _ = (A.onHere 2 q).ρ (g,1) _
    rw [split_act]
    exact L.map_ρ ..
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable [Multiplicity]

def here : (f.loc q).Equiv' ((A.onHere 2 q).mult (f.away {q})) :=
  Classical.choice (Multiplicity.here f q).symm

def resol : f.loc q ≃ₗ[ℂ] MA f q :=
  (here f q).toLinearEquiv.trans (unsplit f q)

def liftA (x : f.away {q}) : f.loc q →ₗ[ℂ] A.rep 2 :=
  Rep.evalHom _ ((A.rep 2).res' (GLAd.Away {q})) x ∘ₗ (resol f q).toLinearMap

lemma liftA_act (g x v) :
    liftA f q x ((f.loc q).ρ g v) = (A.rep 2).ρ (GLAd.single q g) (liftA f q x v) := by
  change here f q _ x = _
  rw [(here f q).map_ρ, Rep.mult_ρ_apply]
  change (A.rep 2).ρ ((GLAd.splitHere q).symm (1,g)) (liftA f q x v) = _
  simp [GLAd.splitHere_symm]

lemma liftA_space (x v) : liftA f q x v ∈ f.space :=
  Multiplicity.space f _ (resol f q v) x

lemma liftA_injective [Packets] {x} (hx : x ≠ 0) :
    Function.Injective (liftA f q x) :=
  ((f.away_ai _).irred.eval_injective hx).comp (resol f q).injective

end

end Spec

namespace Spec

abbrev away (p q : Primes) := (ad p).res' (GLAd.Away {q})

abbrev MH (p : Primes) (f : NF 0) (q : Primes) :=
  (f.away {q}).Hom' (away p q)

variable {p : Primes} (S : Spec p) [Packets]
variable (f : NF 0) (q : Primes)

def pairEs : MH p f q ≃ₗ[ℂ] (Fin 2 → MA f q) where
  toFun L i := ((S.leg i).pull (GLAd.Away {q}).subtype).comp' L
  invFun L :=
    ((Rep.Equiv'.hom' S.es.symm).pull (GLAd.Away {q}).subtype).comp' (Rep.piLift L)
  left_inv _ := DFunLike.ext _ _ fun _ => S.es.symm_apply_apply _
  right_inv _ := funext fun i => DFunLike.ext _ _ fun _ => congrFun (S.es.apply_symm_apply _) i
  map_add' _ _ := funext fun _ => DFunLike.ext _ _ fun _ => map_add (S.leg _) _ _
  map_smul' _ _ := funext fun _ => DFunLike.ext _ _ fun _ => map_smul (S.leg _) _ _

variable [Multiplicity]

abbrev Doub (f : NF 0) (q : Primes) := Rep.pi (fun _ : Fin 2 => f.loc q)

/-- Away multiplicity parametrization by two local vectors. -/
def realize : Doub f q ≃ₗ[ℂ] MH p f q :=
  (LinearEquiv.piCongrRight fun _ => resol f q).trans (S.pairEs f q).symm

/-- Evaluation, with an away test vector. -/
def realizeAt (x : f.away {q}) : Doub f q →ₗ[ℂ] H p :=
  Rep.evalHom _ (away p q) x ∘ₗ (S.realize f q).toLinearMap

lemma realizeAt_apply (x v) : S.realizeAt f q x v = S.realize f q v x := rfl

lemma realizeAt_injective {x} (hx : x ≠ 0) :
    Function.Injective (S.realizeAt f q x) :=
  ((f.away_ai _).irred.eval_injective hx).comp (S.realize f q).injective

lemma es_realize (v x i) : S.es (S.realize f q v x) i = liftA f q x (v i) :=
  congrFun (S.es.apply_symm_apply _) i

lemma act_realize (g v x) :
    (H p).ρ (GLAd.single q g,1) (S.realize f q v x) =
      S.realize f q ((Doub f q).ρ g v) x := by
  refine S.es.injective (funext fun i => ?_)
  change S.es ((ad p).ρ _ _) i = _
  rw [S.es.map_ρ, es_realize, Rep.pi_ρ_apply, es_realize, Rep.pi_ρ_apply, liftA_act]

lemma fixed_realize {v} {K : Subgroup (GLq q)}
    (hv : v ∈ (Doub f q).Fixed K) (x) {g} (hg : g ∈ K) :
    (H p).ρ (GLAd.single q g,1) (S.realize f q v x) = S.realize f q v x := by
  rw [act_realize, (Rep.mem_Fixed _).mp hv g hg]

lemma fixed_of_realize {v} {K : Subgroup (GLq q)}
    (hv : ∀ x, ∀ g ∈ K, (H p).ρ (GLAd.single q g,1) (S.realize f q v x) = S.realize f q v x) :
    v ∈ (Doub f q).Fixed K :=
  (Rep.mem_Fixed _).mpr fun g hg =>
    (S.realize f q).injective (DFunLike.ext _ _ fun x => (S.act_realize f q g v x).symm.trans (hv x g hg))

end Spec

namespace Spec

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

section pair

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

def rot (M : Mat) : (Fin 2 → V) →ₗ[ℂ] (Fin 2 → V) where
  toFun v i := ∑ j, M i j • v j
  map_add' _ _ := funext fun _ => by simp [Finset.sum_add_distrib]
  map_smul' c _ := funext fun _ => by simp [smul_comm _ c]

lemma rot_apply (M : Mat) (v : Fin 2 → V) (i) : rot M v i = ∑ j, M i j • v j := rfl

lemma rot_map (M : Mat) (L : V →ₗ[ℂ] W) (v : Fin 2 → V) (i) :
    rot M (fun j => L (v j)) i = L (rot M v i) := by simp [rot_apply]

lemma rot_complex (M : Mat) (a : Pair) : rot M a = M *ᵥ a := rfl

def outer (x : V) : Pair →ₗ[ℂ] (Fin 2 → V) where
  toFun a i := a i • x
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' _ _ := funext fun _ => mul_smul ..

lemma outer_apply (x : V) (a : Pair) (i) : outer x a i = a i • x := rfl

lemma outer_injective {x : V} (hx : x ≠ 0) : Function.Injective (outer x) :=
  fun _ _ h => funext fun i => smul_left_injective ℂ hx (congrFun h i)

lemma rot_outer (M : Mat) (x : V) (a : Pair) : rot M (outer x a) = outer x (M *ᵥ a) := by
  funext i
  simp only [rot_apply, outer_apply, mulVec, dotProduct, Finset.sum_smul, mul_smul]

end pair

lemma doub_act_outer (f : NF 0) (q : Primes) (g x a) :
    (Doub f q).ρ g (outer x a) = outer ((f.loc q).ρ g x) a :=
  funext fun i => map_smul ((f.loc q).ρ g) (a i) x

lemma doub_fixed (f : NF 0) (q : Primes) (v : Doub f q) (K) :
    v ∈ (Doub f q).Fixed K ↔ ∀ i, v i ∈ (f.loc q).Fixed K := by
  rw [Rep.mem_Fixed]
  simp only [Rep.mem_Fixed]
  exact ⟨fun h i g hg => congrFun (h g hg) i, fun h g hg => funext fun i => h i g hg⟩

lemma doub_fixed_outer (f : NF 0) (q : Primes) {x : f.loc q} {K}
    (hx : x ∈ (f.loc q).Fixed K) (a) : outer x a ∈ (Doub f q).Fixed K :=
  (doub_fixed ..).mpr fun i => Submodule.smul_mem _ (a i) hx

variable {p : Primes} (S : Spec p) [Packets] [Multiplicity]
variable (f : NF 0) (q : Primes)

lemma gal_realize (σ v x) :
    (H p).ρ (1,σ) (S.realize f q v x) =
      S.realize f q (rot (S.rho f σ).val v) x := by
  refine S.es.injective (funext fun i => ?_)
  have h j : S.es (S.realize f q v x) j ∈ f.space := by rw [es_realize]; exact liftA_space f q x (v j)
  rw [S.es_gal f h, es_realize, rot_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [es_realize, map_smul]

lemma outer_realize (v a x) :
    S.realize f q (outer v a) x = S.basis f a (part f (liftA f q x v)) := by
  refine S.es.injective (funext fun i => ?_)
  rw [es_realize, es_basis, outer_apply, map_smul, part_mem_space _ _ (liftA_space f q x v)]

end Spec

namespace Spec

/-! ## Fixed-depth multiplicity -/

lemma liftOn {G : Type*} [Group G] {W V Z : Rep ℂ G}
    (F : V.Hom' Z) (L : W.Hom' Z)
    (N : Submodule ℂ V) (hN : ∀ g, ∀ v ∈ N, V.ρ g v ∈ N)
    (hinj : Set.InjOn F N)
    (hl : ∀ w, L w ∈ F '' N) :
    ∃ l : W.Hom' V, (∀ w, l w ∈ N) ∧ (∀ w, F (l w) = L w) := by
  choose f h1 h2 using hl
  let l : W →ₗ[ℂ] V := {
    toFun := f
    map_add' x y := hinj (h1 _) (N.add_mem (h1 _) (h1 _)) (by simp only [map_add, h2])
    map_smul' c x := hinj (h1 _) (N.smul_mem _ (h1 _)) (by simp [h2]) }
  refine ⟨Rep.hom _ _ l (fun g x => hinj (h1 _) (hN g _ (h1 x)) ?_), h1, h2⟩
  rw [F.map_ρ, h2, show l x = f x from rfl, h2, L.map_ρ]

open Arith.Local

abbrev MD (p : Primes) (f : NF 0) (q : Primes) (d : ℕ) :=
  (Hdepth p q d).mult (f.away {q})

def upAway (p q : Primes) (d : ℕ) :
    ((Hdepth p q d).pull (MonoidHom.inl _ _)).Hom' (away p q) :=
  Rep.hom _ _ (fromHdepth p q d) (fun g v => by
    change fromHdepth p q d ((Hdepth p q d).ρ (g,1,1) v) = _
    rw [fromHdepth_ρ, depthEmbed_away, OneMemClass.coe_one, map_one]
    rfl)

variable {p : Primes} (S : Spec p) [Packets] [Multiplicity]
variable (f : NF 0) (q : Primes) (d : ℕ)

/-- Recover local pair from away multiplicity at fixed depth. -/
def recover : MD p f q d →ₗ[ℂ] Doub f q :=
  (S.realize f q).symm.toLinearMap ∘ₗ {
    toFun := fun L => (upAway p q d).comp' L
    map_add' := fun _ _ => DFunLike.ext _ _ fun _ => map_add (upAway p q d) _ _
    map_smul' := fun _ _ => DFunLike.ext _ _ fun _ => map_smul (upAway p q d) _ _ }

lemma realize_recover (L x) :
    S.realize f q (S.recover f q d L) x = fromHdepth p q d (L x) :=
  DFunLike.congr_fun ((S.realize f q).apply_symm_apply _) x

lemma recover_act (L) (k : GLq.K q) :
    S.recover f q d ((MD p f q d).ρ (k,1) L) =
      (Doub f q).ρ k (S.recover f q d L) := by
  refine (S.realize f q).injective (DFunLike.ext _ _ fun x => ?_)
  rw [← act_realize, realize_recover, realize_recover, Rep.mult_ρ_apply, fromHdepth_ρ,
    depthEmbed_here, OneMemClass.coe_one, map_one]

lemma recover_inertia (L) (σ : inertia q) :
    S.recover f q d ((MD p f q d).ρ (1,σ) L) =
      rot ((S.rho f).loc q σ).val (S.recover f q d L) := by
  refine (S.realize f q).injective (DFunLike.ext _ _ fun x => ?_)
  change _ = S.realize f q (rot (S.rho f (loc q σ)).val _) _
  rw [← gal_realize, realize_recover, realize_recover, Rep.mult_ρ_apply, fromHdepth_ρ,
    depthEmbed_away, OneMemClass.coe_one]

variable [HLevel]

lemma recover_injective : Function.Injective (S.recover f q d) := by
  intro L L' e
  refine DFunLike.ext _ _ fun x => fromHdepth_injective p q d ?_
  rw [← S.realize_recover, e, S.realize_recover]

lemma exists_recover {v}
    (hv : v ∈ (Doub f q).Fixed (GLq.Kp q d)) :
    ∃ L, S.recover f q d L = v := by
  apply Exists.imp (p := fun L => ∀ x, upAway p q d (L x) = S.realize f q v x)
  · intro L h
    exact (S.realize f q).injective <| DFunLike.ext _ _ fun x =>
      (S.realize_recover f q d L x).trans (h x)
  refine Exists.imp (fun _ h => h.2) (liftOn (upAway p q d) (S.realize f q v)
    ⊤ (by simp) (fromHdepth_injective p q d).injOn ?_)
  intro x
  have h : S.realize f q v x ∈ (fromHdepth p q d).range :=
    (fromHdepth_range p q d).ge ((Rep.mem_Fixed _).mpr fun _ => S.fixed_realize f q hv x)
  obtain ⟨y,hy⟩ := h
  exact ⟨y, trivial, hy⟩

omit [Multiplicity] [HLevel] in
lemma depth (v : f.loc q) :
    ∃ n : ℕ, 0 < n ∧ v ∈ (f.loc q).Fixed (GLq.Kp q n) := by
  have h := (f.hasFactor q).ai.smooth v
  obtain ⟨n, _, hn⟩ := (GLq.Kp_basis q).mem_iff.mp h
  exact ⟨n + 1, Nat.succ_pos n, (Rep.mem_Fixed _).mpr fun _ hx =>
    hn (GLq.Kp_anti q (Nat.le_succ n) hx)⟩

end Spec
end OAI.NumberTheory.Transcendence.Modularity.LLC
