module

public import OAI.NumberTheory.Transcendence.Groups.Group.Components
public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-! # Splitting of models from a decomposition on geometric points -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

open scoped TensorProduct

section Domain
variable {K : Type} [Field K] [Algebra K ℂ]
  {B : Type} [CommRing B] [Algebra K B]

open Algebra.TensorProduct

private theorem domain_tensor_complex
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (F : Type) [Field F] [Algebra ℂ F] :
    IsDomain (F ⊗[ℂ] R) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have : IsDomain (F ⊗[ℂ] FractionRing R) := by
    refine tensor_domain_of_regular fun x hx => ?_
    have hm : x ∈ algebraicClosure ℂ F := hx.isIntegral
    rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ F)] at hm
  let i := IsScalarTower.toAlgHom ℂ R (FractionRing R)
  apply Function.Injective.isDomain (map (.id ℂ F) i)
  exact Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap (IsFractionRing.injective R _)

private theorem domain_tensor_of_complex (h : IsDomain (ℂ ⊗[K] B)) (E : Type) [Field E] [Algebra K E] :
    IsDomain (E ⊗[K] B) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (ℂ ⊗[K] E)
  let F := (ℂ ⊗[K] E) ⧸ m
  let : Field F := Ideal.Quotient.field _
  let i : E →ₐ[K] F := (Ideal.Quotient.mkₐ K m).comp includeRight
  have : IsDomain (F ⊗[ℂ] (ℂ ⊗[K] B)) := domain_tensor_complex F
  have : IsDomain (F ⊗[K] B) := (cancelBaseChange K ℂ ℂ F B).symm.injective.isDomain _
  apply Function.Injective.isDomain (map i (.id K B))
  exact Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap i.injective

end Domain

open Matrix modelCoords

variable {K : Type} [Field K] [Algebra K ℂ]
  {n : Type} [DecidableEq n] [Fintype n] {s : Set (GL n ℂ)}
  {ι : Type} [Finite ι] {c : ι → Set (GL n ℂ)}

public theorem ZIrreducible.domain_modelCoords (hs : ZIrreducible s) (h : DefinedOver K s)
    (E : Type) [Field E] [Algebra K E] : IsDomain (E ⊗[K] modelCoords K s) := by
  have := hs.isDomain
  rw [h.modelCoords_eq_rcoords]
  exact domain_tensor_of_complex (h.baseChange.injective.isDomain _) E

private theorem crt
    (f : ι → Set (GL n ℂ)) (hd : Pairwise (Function.onFun Disjoint f))
    (hc : ∀ i, modelPoints K (f i) ℂ = f i) :
    Function.Surjective (AlgHom.pi fun i => subst K (f i)) := by
  have h : Pairwise (Function.onFun IsCoprime (fun i => RingHom.ker (subst K (f i)))) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra he
    obtain ⟨_,hm,hb⟩ := Ideal.exists_le_maximal _ he
    obtain ⟨p,rfl⟩ := exists_algHom_ker K ℂ hm
    have hp (k) (hk : RingHom.ker (subst K (f k)) ≤ RingHom.ker p) :
        ∃ x ∈ f k, MvPolynomial.aeval (glEntries x) = p := by
      rw [← hc k]
      let q := (subst K (f k)).liftOfSurjective (surjective_subst _ _) p hk
      refine ⟨_, modelPoints.map_mem q (gl_mem K (f k)), ?_⟩
      ext r
      rw [aeval_glEntries_map]
      exact AlgHom.liftOfSurjective_apply ..
    obtain ⟨x,hx,hx'⟩ := hp i (le_sup_left.trans hb)
    obtain ⟨y,hy,hy'⟩ := hp j (le_sup_right.trans hb)
    have e : x = y := Units.ext (Matrix.ext fun a b => by
      simpa using DFunLike.congr_fun (hx'.trans hy'.symm) (MvPolynomial.X (false,a,b)))
    exact (hd hij).notMem_of_mem_left hx (e.symm ▸ hy)
  intro x
  choose y hy using fun i => surjective_subst K (f i) (x i)
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective h fun i => Ideal.Quotient.mk _ (y i)
  refine ⟨r, funext fun i => ?_⟩
  rw [← hy]
  simpa [RingHom.mem_ker, sub_eq_zero] using Ideal.Quotient.eq.mp (hr i)

/-- A finite partition on complex points splits the scheme as soon as
the parts descend, with geometric integrality even under arbitrary base
change if each is irreducible. -/
public theorem Components.of_partition (hs : modelPoints K s ℂ = s)
    (hc : ∀ i, modelPoints K (c i) ℂ = c i) (hi : ∀ i, ZIrreducible (c i))
    (hu : ∀ x, x ∈ s ↔ ∃ i, x ∈ c i)
    (hd : Pairwise (Function.onFun Disjoint c)) :
    Components K s c where
  finite := inferInstance
  model := hs
  model_c := hc
  subset i _ hm := (hu _).mpr ⟨i, hm⟩
  geometrically i E _ _ := (hi i).domain_modelCoords (by
    rw [← hc i, modelPoints_complex]
    exact definedOver_zClosureOver) E
  coordinates := by
    have hci (i) : c i ⊆ s := fun x hx => (hu _).mpr ⟨i,hx⟩
    let r (i) := modelPoints.eval ⟨gl K (c i), modelPoints_mono (hci i) (gl_mem K _)⟩
    let f := AlgHom.pi r
    have hf (p) (i) : f (subst K s p) i = subst K (c i) p := modelPoints.eval_subst ..
    refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, fun i => modelPoints.eval_gl _⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨p,rfl⟩ := surjective_subst _ _ z
      rw [← RingHom.mem_ker, ker_subst]
      intro x hx
      obtain ⟨i,hxi⟩ := (hu _).mp hx
      apply mem_GLRelations.mp _ _ hxi
      rw [← ker_subst, RingHom.mem_ker, ← hf, hz]; rfl
    · intro y
      obtain ⟨p,rfl⟩ := crt c hd hc y
      exact ⟨subst K s p, funext (hf p)⟩

end OAI.NumberTheory.Transcendence.Groups
