module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionGeometry
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionFiber
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Rf
import OAI.NumberTheory.Transcendence.Geo.Betti.FinType

/-!
# Low degree in Kuga–Sato cohomology

Proper base change for singular cohomology, plus torus monodromy.
We give a linear-algebra construction of a suitable integral
linear combination of scalings.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open UpperHalfPlane CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LowDegree

open FreeAbelianGroup Betti

/-! ## Joint annihilation -/

variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma annihilate [FiniteDimensional ℚ V]
    (v : ℤ → V) (m : ℕ) (F : V →ₗ[ℚ] V)
    (eq : ∀ a, F (v a) = v (2*a) - (2^m : ℤ) • v a)
    (inj : ∀ x ∈ Submodule.span ℚ (Set.range v), F x = 0 → x = 0) :
    ∃ z : FreeAbelianGroup ℤ, lift (fun a : ℤ => a^m) z ≠ 0 ∧ lift v z = 0 := by
  let S := Submodule.span ℚ (Set.range v)
  have mem (a) : v a ∈ S := Submodule.subset_span ⟨a,rfl⟩
  have hf : S ≤ S.comap F := by
    rw [Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    change F (v a) ∈ S
    rw [eq]
    exact S.sub_mem (mem _) (zsmul_mem (mem _) _)
  let G : S →ₗ[ℚ] S := F.restrict hf
  have gi : Function.Injective G :=
    (injective_iff_map_eq_zero _).mpr fun x hx =>
      Subtype.ext (inj x x.property (congrArg Subtype.val hx))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp gi ⟨_,mem 1⟩
  suffices ∀ y ∈ S, ∃ (n : ℤ) (z : FreeAbelianGroup ℤ),
      n ≠ 0 ∧ lift (fun a : ℤ => a^m) z = 0 ∧ lift v z = n • F y by
    have he : F x = v 1 := congrArg Subtype.val hx
    obtain ⟨n,z,hn,hz,hzz⟩ := this x x.property
    exact ⟨n • of 1 - z, by simp [↓map_sub, ↓map_zsmul, hz, hn], by simp [↓map_sub, ↓map_zsmul, hzz, he]⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨a,rfl⟩ := hy
    exact ⟨1, of (2*a) - (2^m : ℤ) • of a, by simp [↓map_sub, ↓map_zsmul, eq,mul_pow]⟩
  | zero => exact ⟨1,0, by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨n,z,hn,hz,e⟩ := h
    obtain ⟨m,z',hm,hz',e'⟩ := h'
    refine ⟨m*n,m • z + n • z', mul_ne_zero hm hn, by simp [↓map_add, ↓map_zsmul, hz,hz'], ?_⟩
    rw [map_add, map_zsmul, map_zsmul, e, e', map_add, smul_add, mul_smul, mul_smul, smul_comm n m]
  | smul q y _ h =>
    obtain ⟨n,z,hn,hz,e⟩ := h
    refine ⟨n*q.den, q.num • z, mul_ne_zero hn (by positivity), by simp [↓map_zsmul, hz], ?_⟩
    rw [map_zsmul, e, smul_comm q.num n, mul_smul, map_smul,
      ← Int.cast_smul_eq_zsmul ℚ q.num, ← Int.cast_smul_eq_zsmul ℚ (q.den : ℤ), ← mul_smul]
    congr 2
    simp

variable {X : Type} [TopologicalSpace X] (D : C(X,X)) (s : ℤ → C(X,X))

def v (R : Type) [Field R] (i : ℤ) (a : ℤ) : Module.End R (cohom R X i) :=
  (pullH R D i - LinearMap.id) ∘ₗ pullH R (s a) i

lemma lift_v_apply (R : Type) [Field R] (i : ℤ) (z : FreeAbelianGroup ℤ)
    (x : cohom R X i) :
    lift (v D s R i) z x =
      (pullH R D i - LinearMap.id : Module.End R (cohom R X i)) (lift (fun a => pullH R (s a) i x) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of => simp [v]
  | neg _ ih => simp only [map_neg, LinearMap.neg_apply, ih]
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']

lemma lift_v_complex (fin : MVFinite X) {i : ℤ} {z : FreeAbelianGroup ℤ}
    (h : lift (v D s ℚ i) z = 0) : lift (v D s ℂ i) z = 0 := by
  have flat : (algebraMap ℚ ℂ).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  let φ := (algebraMap ℚ ℂ).toAddMonoidHom
  let f := (post X φ).H i
  have eq (g : C(X,X)) (x) : pullH ℂ g i (f x) = f (pullH ℚ g i x) := by
    have := congrArg (fun a => a.H i x) (post_pull φ g).symm
    simp at this
    exact this
  refine ((fin.hbc flat).isBC i).ext (fun x => ?_)
  suffices ∀ z', lift (v D s ℂ i) z' (f x) = f (lift (v D s ℚ i) z' x) by
    simpa only [h, LinearMap.zero_apply, map_zero] using this z
  intro z'
  induction z' using FreeAbelianGroup.induction_on with
  | zero => simp
  | of => simp [v, eq]
  | neg _ ih => simp only [map_neg, LinearMap.neg_apply, ih]
  | add _ _ h k => simp [h,k]

lemma exists_z_aux (fin : MVFinite X) (m : ℕ)
    (mul : ∀ a, s (2*a) = (s a).comp (s 2))
    (comm : D.comp (s 2) = (s 2).comp D)
    (inj : ∀ (i : ℤ), i ≤ m →
      ∀ y ∈ LinearMap.range (pullH ℚ D i - LinearMap.id),
        pullH ℚ (s 2) i y = (2^m : ℤ) • y → y = 0) :
    ∃ z : FreeAbelianGroup ℤ, lift (fun a : ℤ => a^m) z ≠ 0 ∧
      ∀ (i : ℤ), i ≤ m → lift (v D s ℂ i) z = 0 := by
  let I := Set.Icc (0 : ℤ) (m : ℤ)
  let W := ∀ i : I, Module.End ℚ (cohom ℚ X i.val)
  have : ∀ i, Module.Finite ℚ (cohom ℚ X i) := fin.finite ℚ ℚ
  let vv : ℤ → W := fun a i => v D s ℚ i.val a
  let B (i : ℤ) : Module.End ℚ (cohom ℚ X i) :=
    pullH ℚ (s 2) i - (2^m : ℤ) • LinearMap.id
  let F : Module.End ℚ W := LinearMap.piMap fun i => LinearMap.compRight ℚ (B i.val)
  have eq (a) : F (vv a) = vv (2*a) - (2^m : ℤ) • vv a := by
    funext i
    apply LinearMap.ext
    intro x
    change pullH ℚ (s 2) i.val (vv a i x) - (2^m : ℤ) • vv a i x = vv (2*a) i x - (2^m : ℤ) • vv a i x
    simp only [vv, v, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub]
    rw [← pullH_comp_apply, comm, pullH_comp_apply, mul, pullH_comp_apply]
  have ker : ∀ u ∈ Submodule.span ℚ (Set.range vv), F u = 0 → u = 0 := by
    intro u hu he
    funext i
    apply LinearMap.ext
    intro x
    refine inj _ i.property.2 (u i x) ?_ (sub_eq_zero.mp ?_)
    · clear he
      induction hu using Submodule.span_induction with
      | mem _ hr =>
        obtain ⟨a,rfl⟩ := hr
        exact ⟨pullH ℚ (s a) _ x, rfl⟩
      | zero => exact zero_mem _
      | add _ _ _ _ h k => exact add_mem h k
      | smul _ _ _ h => exact Submodule.smul_mem _ _ h
    · exact DFunLike.congr_fun (congrFun he i) x
  obtain ⟨z,hz,he⟩ := annihilate vv m F eq ker
  refine ⟨z,hz, fun i hi => lift_v_complex _ _ fin ?_⟩
  rcases lt_or_ge i 0 with h|h
  · exact LinearMap.ext fun _ => (cohom_subsingleton_neg h).allEq ..
  have proj (y) : lift (v D s ℚ i) y = lift vv y ⟨i,h,hi⟩ := by
    induction y using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | of => rw [lift_apply_of, lift_apply_of]
    | neg _ ih => rw [map_neg, map_neg, ih]; rfl
    | add _ _ h k => rw [map_add, map_add, h, k]; rfl
  rw [proj, he]; rfl

open FiberTorus

lemma pencil_torus (m : ℕ) (d : ℤ) (hd : d < m) :
    Function.Bijective (fun y : cohom ℚ (T m) d =>
      pullH ℚ ((2:ℤ) • ContinuousMap.id (T m)) d y - (2^m : ℤ) • y) := by
  rcases lt_or_ge d 0 with h|h
  · have := cohom_subsingleton_neg (A := ℚ) (X := T m) h
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  have e : (2:ℚ)^d.toNat - 2^m ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_right₀ (by norm_num) (by omega)).ne
  rw [gen.pull_zsmul]
  simp only [LinearMap.smul_apply, pullH_id, LinearMap.id_apply,
    ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_ofNat, ← sub_smul]
  exact (LinearEquiv.smulOfNeZero _ _ _ e).bijective

lemma pencil_inj [AnRegular] {M : ℕ} (S : Model M) (m : ℕ) (γ : Gamma0 M)
    (i : ℤ) (hi : i ≤ m) :
    ∀ y ∈ LinearMap.range (pullH ℚ ((S.kDiamond γ m).an Qc) i - LinearMap.id),
      pullH ℚ ((S.kScale (fun _ => 2)).an Qc) i y = (2^m : ℤ) • y → y = 0 := by
  intro y hy he
  have : IsProper (S.kBase m).hom := IsProjective.isProper _
  refine eigen_zero ((S.kuga m).bettiRegular Qc) ((S.kBase m).an Qc)
    ((S.kBase m).hom.isProperMap_an (S.kBase m).over) _ ?_ _ _ he (fun p => ?_)
  · intro x
    simp only [SFT.Hom.an_apply, ← SFT.pt_comp, Model.kScale_base]
  have := ((S.kuga m).bettiRegular Qc).t2
  obtain ⟨z,rfl⟩ := S.surj_u p
  refine ⟨T m, inferInstance, FiberTorus.regular, S.torus m z,
    fiber_cart_of_bijOn (S.torus_bijOn m z), ?_,
    (2:ℤ) • ContinuousMap.id _, S.torus_zsmul z 2,
    fun d hd => pencil_torus m d (hd.trans_le hi)⟩
  change pullH ℚ _ i y = 0
  obtain ⟨x,rfl⟩ := hy
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, S.pull_torus_diamond, sub_self]

public theorem assemblyStep [AnRegular] : LowDegree := by
  refine ⟨fun S m γ => ?_⟩
  let D := (S.diamond m γ).base.an Qc
  let s := fun a => (S.scale m a).base.an Qc
  have mul (a) : s (2*a) = (s a).comp (s 2) := by
    unfold s
    rw [S.scale_mul, SmFT.comp_base, SFT.comp_an]
  have comm : D.comp (s 2) = (s 2).comp D :=
    SFT.an_comm Qc (congrArg SmFT.Hom.base (S.scale_diamond m 2 γ))
  obtain ⟨z,hz,he⟩ := exists_z_aux D s ((S.kuga m).mvFinite Qc) m
    mul comm (pencil_inj S m γ)
  refine ⟨z,hz,fun i hi x => ?_⟩
  have h := lift_v_apply D s ℂ i z x
  rw [he i hi, LinearMap.zero_apply, LinearMap.sub_apply] at h
  exact sub_eq_zero.mp h.symm

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LowDegree
