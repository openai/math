import OAI.RepresentationTheory.Graded.TwistingCochains

/-!
Tensor decompositions of graded actions and their cofree comparisons for a product group.
-/

/-! Künneth formula on forms of products. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {N M K H : Type} [Group N] [Group M] [Group K] [Group H]
    {R : DilationGroup N} {S : DilationGroup M} {T : DilationGroup K} {U : DilationGroup H}

namespace DilationHom

theorem tau_const (p : Prop) (a : DilationHom R S) (h : ∀ x, a.groupHom x = 1) (f : S.O) :
    R.tau p (a.pull f) = 0 := by
  have e : a.pull f = ev 1 f • 1 :=
    ev_ext fun x => by simp [pull,h]
  rw [e, map_smul, R.tau_one, smul_zero]

theorem tau_mul (a b u : DilationHom R S)
    (e : ∀ x, u.groupHom x = a.groupHom x * b.groupHom x) (f : S.O) :
    R.tau True (u.pull f) = R.tau True (a.pull f) + R.tau True (b.pull f) := by
  obtain ⟨ι, _, c, d, h⟩ := S.regular.coproductExpansion f
  have w : u.pull f = ∑ i, b.pull (c i) * a.pull (d i) :=
    ev_ext fun x => by simpa [pull,e] using h (b.groupHom x) (a.groupHom x)
  rw [w]
  conv => rhs; lhs; rw [← h.counit_l]
  conv => rhs; rhs; rw [← h.counit_r]
  simp only [pull, map_sum, R.tau_mul True trivial, ev_pull, map_one,
    Finset.sum_add_distrib, map_smul]

theorem pull_like {a b : DilationHom R S}
    (e : ∀ x, a.groupHom x = b.groupHom x) (f : S.O) : a.pull f = b.pull f := by
  rw [DilationHom.ext e]

end DilationHom

structure ProductDiagram (R : DilationGroup N) (S : DilationGroup M) (T : DilationGroup K)
    extends CommutingMaps R S T where
  fst : DilationHom R S
  snd : DilationHom R T
  fst_l (x : M) : fst.groupHom (l.groupHom x) = x
  fst_r (y : K) : fst.groupHom (r.groupHom y) = 1
  snd_l (x : M) : snd.groupHom (l.groupHom x) = 1
  snd_r (y : K) : snd.groupHom (r.groupHom y) = y
  both (x : N) : l.groupHom (fst.groupHom x) * r.groupHom (snd.groupHom x) = x

namespace ProductDiagram

variable (C : ProductDiagram R S T)
open GradedTensor

theorem split_fst (p : Prop) :
    (C.split p).comp (C.fst.forms p) = left _ _ := by
  apply (S.tau_gen p).ext
  intro f
  have h : C.l.pull (C.fst.pull f) = f :=
    DilationHom.pull_like (a := C.fst.comp C.l) (b := .id S) C.fst_l f
  have h' : T.tau p (C.r.pull (C.fst.pull f)) = 0 :=
    DilationHom.tau_const p (C.fst.comp C.r) C.fst_r f
  rw [AlgHom.comp_apply, DilationHom.tau, CommutingMaps.split_tau, h, h', map_zero, add_zero]

theorem split_snd (p : Prop) :
    (C.split p).comp (C.snd.forms p) = right _ _ := by
  apply (T.tau_gen p).ext
  intro f
  have h : C.r.pull (C.snd.pull f) = f :=
    DilationHom.pull_like (a := C.snd.comp C.r) (b := .id T) C.snd_r f
  have h' : S.tau p (C.l.pull (C.snd.pull f)) = 0 :=
    DilationHom.tau_const p (C.snd.comp C.l) C.snd_l f
  rw [AlgHom.comp_apply, DilationHom.tau, CommutingMaps.split_tau, h, h', map_zero, zero_add]

def merge :
    GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True) →ₐ[ℂ] R.Form True :=
  desc _ _ ((R.g_super True trivial).cross
    (C.fst.dforms True).graded (C.snd.dforms True).graded)

theorem split_merge :
    (C.split True).comp C.merge = .id .. :=
  GradedTensor.ext
    (fun v => by
      rw [merge, AlgHom.comp_apply, desc_left]
      exact DFunLike.congr_fun (C.split_fst True) v)
    (fun v => by
      rw [merge, AlgHom.comp_apply, desc_right]
      exact DFunLike.congr_fun (C.split_snd True) v)

theorem merge_split :
    C.merge.comp (C.split True) = .id .. := by
  apply (R.tau_gen True).ext
  intro f
  rw [AlgHom.comp_apply, CommutingMaps.split_tau, merge, map_add, desc_left, desc_right,
      DilationHom.tau, DilationHom.tau]
  exact (DilationHom.tau_mul (C.l.comp C.fst) (C.r.comp C.snd) (.id R)
    (fun x => (C.both x).symm) f).symm

def externalTensor :
    GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True) ≃ₐ[ℂ] R.Form True :=
  AlgEquiv.ofAlgHom C.merge (C.split True) C.merge_split C.split_merge

theorem externalTensor_tmul (u : S.Form True) (v : T.Form True) :
    C.externalTensor (tmul _ _ u v) = C.fst.forms True u * C.snd.forms True v := rfl

end ProductDiagram

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace ProductDiagram

variable {N P Q : Type} [Group N] [Group P] [Group Q]
    {R : DilationGroup N} {S : DilationGroup P} {T : DilationGroup Q} (C : ProductDiagram R S T)
    {U V X Y : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ U] [Module ℂ V] [Module ℂ X] [Module ℂ Y]
    {D : Complex ℂ U} {E : Complex ℂ V} {F : Complex ℂ X} {G : Complex ℂ Y}
    {ρ : RationalRep S.O U} {σ : RationalRep T.O V}

abbrev pair (ρ : RationalRep S.O U) (σ : RationalRep T.O V) : RationalRep R.O (U ⊗[ℂ] V) :=
  (ρ.along _ C.fst.arrow.reg).tensor (σ.along _ C.snd.arrow.reg)

theorem compatibleAction (h : S.CompatibleAction D ρ) (k : T.CompatibleAction E σ) :
    R.CompatibleAction (tensorCx D E) (C.pair ρ σ) :=
  (h.intertwinesAlong C.fst.arrow).tensor (k.intertwinesAlong C.snd.arrow)

variable {h : S.CompatibleAction D ρ} {k : T.CompatibleAction E σ}
    {f : U →ₗ[ℂ] X} {g : V →ₗ[ℂ] Y}
    {a : DgAction (S.form True) F} {b : DgAction (T.form True) G}
    {s : DgAction (R.form True) (tensorCx F G)}

def TensorActionCompatible
    (a : DgAction (S.form True) F) (b : DgAction (T.form True) G)
    (s : DgAction (R.form True) (tensorCx F G)) : Prop :=
  ∀ u v, s.action u v = tensorPair (T.formGrading True) F.toGrading a.action b.action
    (C.split True u) v

private theorem tauPair (e : C.TensorActionCompatible a b s) (c : S.O) (d : T.O) (x : X) (y : Y) :
    s.action (R.tau True (C.fst.pull c * C.snd.pull d)) (x ⊗ₜ[ℂ] y) =
      a.action (S.tau True c) x ⊗ₜ[ℂ] (ev 1 d • y) +
        (ev 1 c • flipSign F.toGrading x) ⊗ₜ[ℂ] b.action (T.tau True d) y := by
  have p :
      C.split True (R.tau True (C.fst.pull c)) = GradedTensor.left _ _ (S.tau True c) := by
    rw [← C.fst.tau]
    exact DFunLike.congr_fun (C.split_fst True) _
  have q :
      C.split True (R.tau True (C.snd.pull d)) = GradedTensor.right _ _ (T.tau True d) := by
    rw [← C.snd.tau]
    exact DFunLike.congr_fun (C.split_snd True) _
  rw [e, R.tau_mul True trivial, map_add, map_smul, map_smul, p, q]
  change tensorPair _ _ _ _ (_ • (1 ⊗ₜ[ℂ] T.tau True d) +
    _ • (S.tau True c ⊗ₜ[ℂ] 1)) _ = _
  have l :
      tensorPair (T.formGrading True) F.toGrading a.action b.action
        (1 ⊗ₜ[ℂ] T.tau True d) (x ⊗ₜ[ℂ] y) =
      flipSign F.toGrading x ⊗ₜ[ℂ] b.action (T.tau True d) y := by
    exact T.shifted_odd.induction d (by simp)
      (by intro _ _ ih jh; simp [TensorProduct.tmul_add, ih, jh])
      (by
        intro i hi z hz
        rw [tensor_left _ _ (T.tau_graded True hz), hi, a.one])
  have u : 1 ∈ (T.formGrading True).component 0 := (T.formAlgebraGrading True).unit
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    l, tensor_left _ _ u, signElement_zero, b.one]
  simp [DilationHom.pull, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_comm]

theorem rowPair {ι κ : Type} [Fintype ι] [Fintype κ]
    {u : U} {v : V} {c : ι → S.O} {d : κ → T.O} {x : ι → U} {y : κ → V}
    (r : ρ.OrbitExpansion u c x) (t : σ.OrbitExpansion v d y) :
    (C.pair ρ σ).OrbitExpansion (u ⊗ₜ[ℂ] v)
      (fun i : ι × κ => C.fst.pull (c i.1) * C.snd.pull (d i.2))
      (fun i => x i.1 ⊗ₜ[ℂ] y i.2) := by
  intro n
  change ρ _ u ⊗ₜ[ℂ] σ _ v = _
  have r₁ := r (C.fst.groupHom n)
  have t₁ := t (C.snd.groupHom n)
  dsimp only at r₁ t₁
  rw [r₁, t₁, TensorProduct.sum_tmul, Fintype.sum_prod_type]
  simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
      DilationHom.pull, mul_comm]

theorem twistingIdentity (e : C.TensorActionCompatible a b s) (p : a.TwistingIdentity h f)
    (q : b.TwistingIdentity k g) :
    s.TwistingIdentity (C.compatibleAction h k) (TensorProduct.map f g) where
  grade := by rw [tensorCx_levels,tensorCx_levels]; exact p.grade.tensor q.grade
  d {ι} _ {w c z} r := by
    let t := TensorProduct.map f g
    let L := s.extend t ∘ₗ ((R.tau True).rTensor _) ∘ₗ (C.pair ρ σ).coact
    have eq {κ : Type} [Fintype κ] {w c z}
        (r : (C.pair ρ σ).OrbitExpansion (ι := κ) w c z) :
        L w = ∑ i, s.action (R.tau True (c i)) (t (z i)) := by
      simp [L, r.coact]
    rw [← eq r]
    clear r c z
    induction w with
    | add w w' ih jh => simp only [map_add,ih,jh]; abel
    | tmul u v =>
      obtain ⟨j, _, c, x, r⟩ := ρ.orbitExpansion u
      obtain ⟨l, _, d, y, r'⟩ := σ.orbitExpansion v
      rw [eq (C.rowPair r r'), TensorProduct.map_tmul, tensor_d, tensor_d, p.d r, q.d r']
      simp only [t, map_add, TensorProduct.map_tmul, Fintype.sum_prod_type, C.tauPair e,
        Finset.sum_add_distrib]
      have hu := congrArg (fun u => flipSign F.toGrading (f u)) r.counit
      have hv := congrArg (fun v => g v) r'.counit
      simp only [map_sum, map_smul] at hu hv
      simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hu, hv]
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add,
        show f (flipSign D.toGrading u) = flipSign F.toGrading (f u)
        from p.grade.scale _ _]
      abel

def combineCoordinates : S.O ⊗[ℂ] T.O →ₗ[ℂ] R.O :=
  TensorProduct.lift ((LinearMap.mul ℂ (↥R.O)).compl₁₂ C.fst.pull.toLinearMap
      C.snd.pull.toLinearMap)

@[simp] theorem combineCoordinates_tmul (c : S.O) (d : T.O) :
    C.combineCoordinates (c ⊗ₜ[ℂ] d) = C.fst.pull c * C.snd.pull d := rfl

theorem combineCoordinates_bijective : Function.Bijective C.combineCoordinates := by
  have ev_weld (n : N) (z : S.O ⊗[ℂ] T.O) :
      ev n (C.combineCoordinates z) = ev (C.snd.groupHom n) (evalTensor (C.fst.groupHom n) z) := by
    induction z with
    | add => simp [*]
    | tmul => simp [DilationHom.pull]
  constructor
  · intro z z' h
    exact evalTensor_ext fun p => ev_ext fun q => by
      simpa only [ev_weld, map_mul, C.fst_l, C.fst_r, C.snd_l, C.snd_r, mul_one, one_mul]
        using congrArg (ev (C.l.groupHom p * C.r.groupHom q)) h
  · intro c
    obtain ⟨_, _, f, g, cop⟩ := R.regular.coproductExpansion c
    refine ⟨∑ i, C.l.pull (g i) ⊗ₜ[ℂ] C.r.pull (f i), ev_ext fun n => ?_⟩
    simp only [ev_weld, map_sum, evalTensor_tmul, map_smul, DilationHom.pull, ev_pull, smul_eq_mul]
    conv => rhs; rw [← C.both n, cop]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem segal_pair
    (p : Function.Bijective (f.lTensor _ ∘ₗ ρ.coact))
    (q : Function.Bijective (g.lTensor _ ∘ₗ σ.coact)) :
    Function.Bijective ((TensorProduct.map f g).lTensor _ ∘ₗ (C.pair ρ σ).coact) := by
  let pack := TensorProduct.map (f.lTensor _ ∘ₗ ρ.coact) (g.lTensor _ ∘ₗ σ.coact)
  let mix := TensorProduct.tensorTensorTensorComm ℂ (↥S.O) X (↥T.O) Y
  let both := TensorProduct.map C.combineCoordinates (LinearMap.id (M := X ⊗[ℂ] Y))
  suffices (TensorProduct.map f g).lTensor _ ∘ₗ (C.pair ρ σ).coact =
      both ∘ₗ mix.toLinearMap ∘ₗ pack by
    rw [this]
    have h₁ : Function.Bijective both :=
      TensorProduct.map_bijective C.combineCoordinates_bijective Function.bijective_id
    exact h₁.comp (mix.bijective.comp (TensorProduct.map_bijective p q))
  ext u v
  obtain ⟨_, _, _, _, r⟩ := ρ.orbitExpansion u
  obtain ⟨_, _, _, _, r'⟩ := σ.orbitExpansion v
  simp [both, mix, pack, (C.rowPair r r').coact, r.coact, r'.coact, Fintype.sum_prod_type,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]

theorem cofreeComparison (e : C.TensorActionCompatible a b s) (p : a.CofreeComparison h f)
    (q : b.CofreeComparison k g) :
    s.CofreeComparison (C.compatibleAction h k) (TensorProduct.map f g) :=
  ⟨C.twistingIdentity e p.toTwistingIdentity q.toTwistingIdentity,
      C.segal_pair p.cofree_bijective q.cofree_bijective⟩

end ProductDiagram

end

end OAI.RepresentationTheory.Graded
