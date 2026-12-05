module

public import OAI.Yamabe.Cohomology.AlexanderSpanier

namespace OAI

/-!
# Alexander–Spanier cohomology algebra

- `H X`: shorthand for `(A X).H` (total cohomology);
- `(cochainComplex X).ClassHasDegree n`: homogeneous of integer degree n;
- `(A X).π n`: projector to degree n;
- `H.pull`, `H.σ`, `H.point`: as on cochains.

`(A X).cl` is the ℚ-linear class map (defined arbitrarily on non-cocycles).
`A.cl_mul`, `H.pull_cl`, etc. let one compute on cocycle reps.
-/

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology

public abbrev H (X : Type*) [TopologicalSpace X] := (cochainComplex X).H

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

public section
namespace cochainComplex

variable {x y : cochainComplex X}

theorem dm_zero (hx : (cochainComplex X).d x = 0) (hy : (cochainComplex X).d y = 0) :
    (cochainComplex X).d (x*y) = 0 := by simp [d_mul,hx,hy]

theorem dσ_zero (hx : (cochainComplex X).d x = 0) : (cochainComplex X).d (σ x) = 0 := by simp [d_σ,hx]

theorem dp_zero (hx : (cochainComplex X).d x = 0) (n) : (cochainComplex X).d
    ((cochainComplex X).p n x) = 0 := by
  simp [RationalComplex.d_project,hx]

end cochainComplex
end

open cochainComplex

namespace H

private def μ (a b : H X) : H X :=
    (cochainComplex X).cl ((cochainComplex X).representative a * (cochainComplex X).representative b)

private theorem μ_cl {x y : cochainComplex X} (hx : (cochainComplex X).d x = 0)
    (hy : (cochainComplex X).d y = 0) :
    μ ((cochainComplex X).cl x) ((cochainComplex X).cl y) = (cochainComplex X).cl (x*y) := by
  obtain ⟨v,hv⟩ := (cochainComplex X).rcl hx
  obtain ⟨w,hw⟩ := (cochainComplex X).rcl hy
  unfold μ
  apply ((cochainComplex X).cl_eq (dm_zero ((cochainComplex X).dr _) ((cochainComplex X).dr _)) (dm_zero hx hy)).mpr
  refine ⟨v * (cochainComplex X).representative ((cochainComplex X).cl y) + (cochainComplex.σ x) * w, ?_⟩
  rw [map_add, d_mul, (cochainComplex X).dr, mul_zero, add_zero,
      d_mul, dσ_zero hx, zero_mul, zero_add, σ_σ, hv, hw, sub_mul, mul_sub,
      ← add_sub_assoc, sub_add_cancel]

public def product : ProductData (H X) where
  e := (cochainComplex X).cl 1
  mul := μ
  left a := by
    obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
    rw [μ_cl d_one hx, one_mul]
  right a := by
    obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
    rw [μ_cl hx d_one, mul_one]
  assoc a b c := by
    obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
    obtain ⟨y,hy,rfl⟩ := (cochainComplex X).cl_surjective b
    obtain ⟨z,hz,rfl⟩ := (cochainComplex X).cl_surjective c
    rw [μ_cl hx hy, μ_cl hy hz, μ_cl (dm_zero hx hy) hz, μ_cl hx (dm_zero hy hz), mul_assoc]
  mul_add a b c := by simp [μ,mul_add]
  add_mul a b c := by simp [μ,add_mul]
  mul_smul a b r := by simp [μ]
  smul_mul a b r := by simp [μ]

public instance : Ring (H X) := product.toRing
public instance : Algebra ℚ (H X) := product.toMonopole

end H

public section
namespace cochainComplex

theorem cl_mul {x y : cochainComplex X} (hx : (cochainComplex X).d x = 0)
    (hy : (cochainComplex X).d y = 0) :
    (cochainComplex X).cl (x*y) = (cochainComplex X).cl x * (cochainComplex X).cl y := (H.μ_cl hx hy).symm

@[simp] theorem cl_one : (cochainComplex X).cl 1 = 1 := by
  change (cochainComplex X).cl 1 = (cochainComplex X).cl 1
  exact Eq.refl _

end cochainComplex

namespace H

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- Descend any linear map killing boundaries and preserving multiplication
on cocycles. -/
def desc (F : cochainComplex X →ₗ[ℚ] B) (h₁ : F 1 = 1)
    (hd : ∀ x, F ((cochainComplex X).d x) = 0)
    (hm : ∀ x y, (cochainComplex X).d x = 0 → (cochainComplex X).d y = 0 → F (x*y) = F x * F y) :
    H X →ₐ[ℚ] B :=
  AlgHom.ofLinearMap (F ∘ₗ (cochainComplex X).representative)
    (by rw [← cl_one, LinearMap.comp_apply, (cochainComplex X).rcl_map F hd d_one, h₁])
    (by
      intro a b
      obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
      obtain ⟨y,hy,rfl⟩ := (cochainComplex X).cl_surjective b
      rw [← cl_mul hx hy, LinearMap.comp_apply, (cochainComplex X).rcl_map F hd (dm_zero hx hy),
          LinearMap.comp_apply, (cochainComplex X).rcl_map F hd hx, LinearMap.comp_apply, (cochainComplex X).rcl_map F hd hy,
          hm x y hx hy])

theorem desc_cl (F : cochainComplex X →ₗ[ℚ] B) (h₁ : F 1 = 1)
    (hd : ∀ x, F ((cochainComplex X).d x) = 0)
    (hm : ∀ x y, (cochainComplex X).d x = 0 → (cochainComplex X).d y = 0 → F (x*y) = F x * F y)
    {x} (hx : (cochainComplex X).d x = 0) :
    desc F h₁ hd hm ((cochainComplex X).cl x) = F x := (cochainComplex X).rcl_map F hd hx

/-- Evaluate on singleton strings. -/
def point : H X →ₐ[ℚ] (X → ℚ) :=
  desc cochainComplex.point.toLinearMap (map_one cochainComplex.point) cochainComplex.point_d (fun x y _ _ => map_mul cochainComplex.point x y)

theorem point_cl {x : cochainComplex X} (hx : (cochainComplex X).d x = 0) :
    point ((cochainComplex X).cl x) = cochainComplex.point x := desc_cl _ _ _ _ hx

def σ : H X →ₐ[ℚ] H X :=
  desc ((cochainComplex X).cl ∘ₗ cochainComplex.σ.toLinearMap) (by simp)
    (by
      intro x
      change (cochainComplex X).cl (cochainComplex.σ _) = 0
      rw [← neg_neg (cochainComplex.σ _), ← d_σ, map_neg, (cochainComplex X).cl_d, neg_zero])
    (by
      intro x y hx hy
      change (cochainComplex X).cl (cochainComplex.σ _) = _
      rw [map_mul]
      exact cl_mul (dσ_zero hx) (dσ_zero hy))

theorem σ_cl {x : cochainComplex X} (hx : (cochainComplex X).d x = 0) :
    σ ((cochainComplex X).cl x) = (cochainComplex X).cl (cochainComplex.σ x) := desc_cl _ _ _ _ hx

@[simp] theorem σ_σ (a : H X) : σ (σ a) = a := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [σ_cl hx, σ_cl (dσ_zero hx), cochainComplex.σ_σ]

@[expose] def pull (f : C(X,Y)) : H Y →ₐ[ℚ] H X :=
  AlgHom.ofLinearMap (cochainComplex.pullbackHom f).onCohomology
    (by rw [← cl_one, (pullbackHom f).h_cl d_one, pullHom_apply, map_one, cl_one])
    (by
      intro a b
      obtain ⟨x,hx,rfl⟩ := (cochainComplex Y).cl_surjective a
      obtain ⟨y,hy,rfl⟩ := (cochainComplex Y).cl_surjective b
      rw [← cl_mul hx hy, (pullbackHom f).h_cl (dm_zero hx hy),
          (pullbackHom f).h_cl hx, (pullbackHom f).h_cl hy,
          ← cl_mul ((pullbackHom f).dx hx) ((pullbackHom f).dx hy),
          pullHom_apply, map_mul, pullHom_apply, pullHom_apply])

theorem pull_apply (f : C(X,Y)) (a : H Y) : pull f a =
    (cochainComplex.pullbackHom f).onCohomology a := rfl

theorem pull_cl (f : C(X,Y)) {y : cochainComplex Y} (hy : (cochainComplex Y).d y = 0) :
    pull f ((cochainComplex Y).cl y) = (cochainComplex X).cl (cochainComplex.pull f y) := (cochainComplex.pullbackHom f).h_cl hy

@[simp] theorem pull_id (a : H X) : pull (.id X) a = a := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [pull_cl _ hx, cochainComplex.pull_id]

theorem pull_comp (g : C(Y,Z)) (f : C(X,Y)) (a : H Z) :
    pull (g.comp f) a = pull f (pull g a) := by
  obtain ⟨z,hz,rfl⟩ := (cochainComplex Z).cl_surjective a
  rw [pull_cl _ hz, pull_cl _ hz, pull_cl f (by rw [d_pull,hz,map_zero]), cochainComplex.pull_comp]

theorem π_pull (f : C(X,Y)) (n : ℤ) (a : H Y) :
    (cochainComplex X).π n (pull f a) = pull f ((cochainComplex Y).π n a) := (pullbackHom f).π n a

theorem point_pull (f : C(X,Y)) (a : H Y) : point (pull f a) = point a ∘ f := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex Y).cl_surjective a
  rw [pull_cl _ hx, point_cl hx, point_cl (by rw [d_pull,hx,map_zero]), cochainComplex.point_pull]

theorem σ_pull (f : C(X,Y)) (a : H Y) : σ (pull f a) = pull f (σ a) := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex Y).cl_surjective a
  rw [pull_cl _ hx, σ_cl (by rw [d_pull,hx,map_zero]), σ_cl hx,
      pull_cl _ (dσ_zero hx), cochainComplex.σ_pull]

theorem σ_π (n : ℤ) (a : H X) :
    σ ((cochainComplex X).π n a) = (-1:ℚ)^n • (cochainComplex X).π n a := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [(cochainComplex X).π_cl n hx, σ_cl (dp_zero hx _), cochainComplex.σ_p, map_smul]

theorem π_σ (n : ℤ) (a : H X) :
    (cochainComplex X).π n (σ a) = (-1:ℚ)^n • (cochainComplex X).π n a := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [σ_cl hx, (cochainComplex X).π_cl n (dσ_zero hx), cochainComplex.p_σ, map_smul, (cochainComplex X).π_cl n hx]

theorem π_π_mul (m n : ℤ) (a b : H X) :
    (cochainComplex X).π (m+n) ((cochainComplex X).π m a * b) = (cochainComplex X).π m a * (cochainComplex X).π n b := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  obtain ⟨y,hy,rfl⟩ := (cochainComplex X).cl_surjective b
  rw [(cochainComplex X).π_cl m hx, (cochainComplex X).π_cl n hy, ← cl_mul (dp_zero hx _) hy,
      (cochainComplex X).π_cl _ (dm_zero (dp_zero hx _) hy), cochainComplex.p_p_mul, cl_mul (dp_zero hx _) (dp_zero hy _)]

theorem π_mul_π (m n : ℤ) (a b : H X) :
    (cochainComplex X).π (m+n) (a * (cochainComplex X).π n b) = (cochainComplex X).π m a * (cochainComplex X).π n b := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  obtain ⟨y,hy,rfl⟩ := (cochainComplex X).cl_surjective b
  rw [(cochainComplex X).π_cl m hx, (cochainComplex X).π_cl n hy, ← cl_mul hx (dp_zero hy _),
      (cochainComplex X).π_cl _ (dm_zero hx (dp_zero hy _)), cochainComplex.p_mul_p, cl_mul (dp_zero hx _) (dp_zero hy _)]

theorem π_negative (n : ℤ) (hn : n < 0) (a : H X) : (cochainComplex X).π n a = 0 := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [(cochainComplex X).π_cl n hx, p_negative n hn, map_zero]

theorem π_zero (a : H X) :
    (cochainComplex X).π 0 a = (cochainComplex X).cl (cochainComplex.embed (point a)) := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [(cochainComplex X).π_cl 0 hx, point_cl hx, cochainComplex.embed_point]

@[simp] theorem on_one : (cochainComplex X).ClassHasDegree 0 1 :=
  (cl_one (X := X)) ▸ (is_one.cl d_one)

theorem Z_negative (n : ℤ) (hn : n < 0) : (cochainComplex X).Vanishes n :=
  fun a ha => ha.eq.symm.trans (π_negative n hn a)

theorem safe : (cochainComplex X).BoundedBelow := ⟨0,Z_negative⟩

end H

theorem RationalComplex.ClassHasDegree.mul {m n : ℤ} {a b : AlexanderSpanier.H X}
    (ha : (cochainComplex X).ClassHasDegree m a) (hb : (cochainComplex X).ClassHasDegree n b) :
    (cochainComplex X).ClassHasDegree (m+n) (a*b) := by
  rw [RationalComplex.ClassHasDegree]
  simpa only [ha.eq,hb.eq] using AlexanderSpanier.H.π_π_mul m n a b

theorem RationalComplex.ClassHasDegree.H_pull {n : ℤ} {a : AlexanderSpanier.H Y}
    (ha : (cochainComplex Y).ClassHasDegree n a) (f : C(X,Y)) :
    (cochainComplex X).ClassHasDegree n (AlexanderSpanier.H.pull f a) := (cochainComplex.pullbackHom f).maps_classHasDegree ha

theorem RationalComplex.ClassHasDegree.σ_eq {n : ℤ} {a : AlexanderSpanier.H X}
    (ha : (cochainComplex X).ClassHasDegree n a) :
    AlexanderSpanier.H.σ a = (-1:ℚ)^n • a := by simpa only [ha.eq] using AlexanderSpanier.H.σ_π n a

end

public section

/-- Cocycles are locally exact up to a constant. Primitive by inserting the basepoint
as initial entry. -/
theorem cochainComplex.local_exact {x : cochainComplex X} (p : X)
    (hx : GermEq p ((cochainComplex X).d x) 0) :
    ∃ y : cochainComplex X, GermEq p ((cochainComplex X).d y) (x - cochainComplex.point x p • 1) := by
  obtain ⟨a,rfl⟩ := cochainComplex.of_surjective x
  rw [cochainComplex.d_of, GermEq.of_zero_iff] at hx
  refine ⟨cochainComplex.of (TupleCochain.prepend p a), ?_⟩
  rw [cochainComplex.d_of, cochainComplex.point_of, ← map_one cochainComplex.of, ← map_smul, ← map_sub, GermEq.of_iff]
  have hS : TupleCochain.GermEq p (TupleCochain.prepend p (TupleCochain.d a)) 0 := by
    obtain ⟨s,hs,h⟩ := hx
    refine ⟨_,hs,TupleCochain.agrees_iff.mpr ?_⟩
    intro y hy l hl
    rw [← TupleCochain.run_cons]
    have hl' : ∀ z ∈ y :: l, z ∈ s := by simpa using And.intro hy hl
    exact TupleCochain.agrees_iff.mp h p (mem_of_mem_nhds hs) _ hl'
  rw [TupleCochain.S_d] at hS
  simpa using hS.symm.add (TupleCochain.GermEq.rfl (a := TupleCochain.d (TupleCochain.prepend p a)))

theorem H.pull_const (p : X) (a : H X) :
    H.pull (.const Y p) a = H.point a p • 1 := by
  obtain ⟨x,hx,rfl⟩ := (cochainComplex X).cl_surjective a
  obtain ⟨z,hz⟩ := cochainComplex.local_exact p (x := x) (by rw [hx]; exact .refl)
  rw [H.pull_cl _ hx,H.point_cl hx]
  have h : cochainComplex.pull (.const Y p) ((cochainComplex X).d z) = cochainComplex.pull (.const Y p) _ :=
    GermEq.ext fun _ => GermEq.pull hz
  rw [← d_pull, map_sub, map_smul, map_one] at h
  have e := congrArg (cochainComplex Y).cl h
  rw [(cochainComplex Y).cl_d,map_sub,map_smul,cl_one] at e
  exact sub_eq_zero.mp e.symm

theorem H.eq_smul_point_of_subsingleton [Subsingleton X] (p : X) (a : H X) :
    a = H.point a p • 1 := by
  rw [← H.pull_const, show ContinuousMap.const X p = .id X from
    ContinuousMap.ext fun _ => Subsingleton.elim .., H.pull_id]

theorem H.smul_one_injective [Nonempty X] : Function.Injective (· • (1 : H X) : ℚ → H X) := by
  intro a b hab
  have h := congrArg H.point hab
  rw [map_smul, map_smul, map_one] at h
  simpa using congrFun h (Classical.arbitrary X)

end

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
