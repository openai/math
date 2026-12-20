module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Mirror

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

instance [IsTopologicalGroup G] : One (Amp G) := ⟨point 1⟩

instance [IsTopologicalGroup G] : Mul (Amp G) :=
  ⟨fun A B => (A.prod B).push (fun z => z.1 * z.2)⟩

variable [IsTopologicalGroup G]

lemma point_one : point (1:G) = 1 := rfl

lemma one_apply (hf : Continuous f) : (1 : Amp G) f = f 1 := point_apply 1 hf

lemma mul_def (A B : Amp G) :
    A * B = (A.prod B).push (fun z => z.1 * z.2) := rfl

lemma mul_apply (A B : Amp G) (hf : Continuous f) :
    (A*B) f = A (fun x => B (fun y => f (x*y))) := by
  rw [mul_def,push_apply _ continuous_mul hf,prod_apply _ _ (by fun_prop)]

lemma Bound.mul (h : A.Bound C s) (h' : B.Bound C' t) :
    (A*B).Bound (C*C') (s*t) :=
  ((h.prod h').push _).mono le_rfl (by
    rintro _ ⟨_,⟨hx,hy⟩,rfl⟩
    exact Set.mul_mem_mul hx hy)

lemma Within.mul (h : A.Within s) (h' : B.Within t) :
    (A*B).Within (s*t) :=
  ((h.prod h').push _).mono (by
    rintro _ ⟨_,⟨hx,hy⟩,rfl⟩
    exact Set.mul_mem_mul hx hy)

lemma point_mul (x y : G) : point (x*y) = point x * point y := by
  rw [mul_def, point_prod_point, push_point continuous_mul]

lemma mul_point_push (A : Amp G) (y : G) :
    A * point y = A.push (fun x => x*y) := by
  rw [mul_def,prod_point,push_push _ (by fun_prop) continuous_mul]

lemma point_mul_push (x : G) (A : Amp G) :
    point x * A = A.push (fun y => x*y) := by
  rw [mul_def,point_prod,push_push _ (by fun_prop) continuous_mul]

lemma mul_point_apply (A : Amp G) (y : G) (hf : Continuous f) :
    (A * point y) f = A (fun x => f (x*y)) := by
  rw [mul_point_push,push_apply _ (by fun_prop) hf]

lemma point_mul_apply (x : G) (A : Amp G) (hf : Continuous f) :
    (point x * A) f = A (fun y => f (x*y)) := by
  rw [point_mul_push,push_apply _ (by fun_prop) hf]

instance : Ring (Amp G) where
  one_mul A := by
    rw [← point_one, point_mul_push]
    simp only [one_mul]
    exact A.push_id
  mul_one A := by
    rw [← point_one, mul_point_push]
    simp only [mul_one]
    exact A.push_id
  mul_assoc A B D := by
    ext f hf
    rw [mul_apply _ _ hf, mul_apply A B (by fun_prop), mul_apply _ _ hf]
    refine congrArg _ (funext fun x => ?_)
    rw [mul_apply B D (by fun_prop)]
    simp only [mul_assoc]
  left_distrib _ _ _ := by simp only [mul_def,prod_add,push_add]
  right_distrib _ _ _ := by simp only [mul_def,add_prod,push_add]
  zero_mul _ := by rw [mul_def,zero_prod,push_zero]
  mul_zero _ := by rw [mul_def,prod_zero,push_zero]

instance : Algebra ℂ (Amp G) := Algebra.ofModule
  (by intros; simp only [mul_def,smul_prod,push_smul])
  (by intros; simp only [mul_def,prod_smul,push_smul])

def pointHom : G →* Amp G where
  toFun := point
  map_mul' := point_mul
  map_one' := point_one

lemma mirror_mul (A B : Amp G) : (A*B).mirror = A.mirror * B.mirror := by
  rw [mul_def, mirror_push,mirror_prod,mul_def]

lemma inv_mul_push (A B : Amp G) :
    (A*B).push (·⁻¹) = B.push (·⁻¹) * A.push (·⁻¹) := by
  rw [mul_def,push_push _ continuous_mul continuous_inv, mul_def,
    prod_push _ _ continuous_inv continuous_inv,
    push_push _ (by fun_prop) continuous_mul,
    ← prod_swap A B,push_push _ (by fun_prop) (by fun_prop)]
  simp only [mul_inv_rev,Prod.fst_swap,Prod.snd_swap]

instance : StarRing (Amp G) where
  star A := A.mirror.push (·⁻¹)
  star_involutive A := by
    change (A.mirror.push _).mirror.push _ = _
    rw [mirror_push, mirror_mirror, push_push _ continuous_inv continuous_inv]
    simp only [inv_inv]; exact A.push_id
  star_mul A B := by
    change (A*B).mirror.push _ = _
    rw [mirror_mul, inv_mul_push]
  star_add A B := by
    change (A+B).mirror.push _ = _
    rw [mirror_add,push_add]

lemma star_def (A : Amp G) : star A = A.mirror.push (·⁻¹) := rfl

instance : StarModule ℂ (Amp G) where
  star_smul c A := by rw [star_def,mirror_smul,push_smul,star_def]

lemma star_apply (A : Amp G) (hf : Continuous f) :
    star A f = star (A (fun x => star (f x⁻¹))) := by
  rw [star_def,push_apply _ continuous_inv hf,mirror_apply _ (by fun_prop)]

@[simp] lemma star_point (x : G) : star (point x) = point x⁻¹ := by
  rw [star_def,mirror_point,push_point continuous_inv]

lemma Within.star (h : A.Within s) : (star A).Within (s⁻¹) :=
  (h.mirror.push _).mono (by rintro _ ⟨x,hx,rfl⟩; simpa)

lemma Bound.star (h : A.Bound C s) : (star A).Bound C (s⁻¹) :=
  (h.mirror.push _).mono le_rfl (by rintro _ ⟨x,hx,rfl⟩; simpa)

lemma Within.commute_of_point (h : A.Within s) (e : ∀ x ∈ s, Commute (point x) B) :
    Commute A B := by
  show A*B=B*A
  ext f hf
  rw [mul_apply _ _ hf,mul_apply _ _ hf,B.swap A (by fun_prop)]
  refine h (by fun_prop) (by fun_prop) (fun x hx => ?_)
  rw [← point_mul_apply _ _ hf, (e x hx).eq, mul_point_apply _ _ hf]

lemma Within.commute (h : A.Within s) (h' : B.Within t)
    (e : ∀ x ∈ s, ∀ y ∈ t, Commute x y) :
    Commute A B :=
  h.commute_of_point fun x hx => (h'.commute_of_point fun y hy =>
    (e x hx y hy).symm.map pointHom).symm

section hom
variable {M : Type*} [FunLike M G H] [MonoidHomClass M G H] {p : M}

lemma push_one (hp : Continuous p) : push p (1 : Amp G) = 1 := by
  rw [← point_one,push_point hp,map_one,point_one]

lemma push_mul (A B : Amp G) (hp : Continuous p) :
    (A*B).push p = A.push p * B.push p := by
  rw [mul_def,push_push _ continuous_mul hp, mul_def, prod_push _ _ hp hp,
    push_push _ (by fun_prop) continuous_mul]
  simp only [map_mul]

lemma push_star (A : Amp G) (hp : Continuous p) :
    (star A).push p = star (A.push p) := by
  rw [star_def,push_push _ continuous_inv hp, star_def, mirror_push,
    push_push _ hp continuous_inv]
  simp only [map_inv]

def pushHom (p : M) (hp : Continuous p) : Amp G →⋆ₐ[ℂ] Amp H where
  __ := pushLinear p
  map_zero' := push_zero p
  map_mul' A B := push_mul A B hp
  map_one' := push_one hp
  commutes' c := by
    change (algebraMap ℂ (Amp G) c).push p = _
    rw [Algebra.algebraMap_eq_smul_one,push_smul,push_one hp,Algebra.algebraMap_eq_smul_one]
  map_star' A := push_star A hp

@[simp] lemma pushHom_apply (hp : Continuous p) (A : Amp G) :
    pushHom p hp A = A.push p := rfl

end hom

section product


omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cont_inl : Continuous (MonoidHom.inl G H) :=
  continuous_id.prodMk continuous_const

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cont_inr : Continuous (MonoidHom.inr G H) :=
  continuous_const.prodMk continuous_id

attribute [local fun_prop] cont_inl cont_inr

lemma prod_eq_mul (A : Amp G) (B : Amp H) :
    A.prod B = A.push (MonoidHom.inl G H) * B.push (MonoidHom.inr G H) := by
  rw [mul_def, prod_push _ _ cont_inl cont_inr, push_push _ (by fun_prop) continuous_mul]
  simp
  exact (A.prod B).push_id.symm

lemma prod_commute (A : Amp G) (B : Amp H) :
    Commute (A.push (MonoidHom.inl G H)) (B.push (MonoidHom.inr G H)) := by
  apply ((within_univ A).push _).commute ((within_univ B).push _)
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
  show (x,1)*(1,y)=(1,y)*(x,1)
  simp

lemma prod_one_one : (1 : Amp G).prod (1 : Amp H) = 1 :=
  point_prod_point 1 1

lemma prod_mul (A D : Amp G) (B E : Amp H) :
    (A*D).prod (B*E) = A.prod B * D.prod E := by
  rw [prod_eq_mul,push_mul _ _ (cont_inl (G := G) (H := H)),push_mul _ _ (cont_inr (G := G) (H := H)),prod_eq_mul,prod_eq_mul,
    mul_assoc, (prod_commute D B).left_comm, ← mul_assoc]

lemma prod_star (A : Amp G) (B : Amp H) :
    (star A).prod (star B) = star (A.prod B) := by
  rw [prod_eq_mul,(prod_commute ..).eq,push_star _ (cont_inl (G := G) (H := H)),push_star _ (cont_inr (G := G) (H := H)),
    prod_eq_mul,star_mul]

end product

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℂ}
/-- Total mass, the test against `1`. -/
def mass (A : Amp X) : ℂ := A (fun _ => 1)

lemma eval_const (A : Amp X) (c : ℂ) : A (fun _ => c) = A.mass * c := by
  simpa [mass] using A.eval_right c (continuous_const (y := 1))

@[simp] lemma mass_point (x : X) : (point x).mass = 1 :=
  point_apply x continuous_const


@[simp] lemma mass_zero : (0 : Amp X).mass = 0 := rfl
lemma mass_add (A B : Amp X) : (A+B).mass = A.mass + B.mass := rfl
lemma mass_smul (c : ℂ) (A : Amp X) : (c • A).mass = c*A.mass := rfl

lemma mass_push (A : Amp X) {p : X → Y} (hp : Continuous p) :
    (A.push p).mass = A.mass := A.push_apply hp continuous_const

lemma mass_weigh (A : Amp X) (hf : Continuous f) :
    (A.weigh f).mass = A f := by
  rw [mass,weigh_apply _ hf continuous_const]
  simp only [mul_one]

lemma mass_mirror (A : Amp X) : A.mirror.mass = star A.mass := by
  rw [mass,mirror_apply _ continuous_const]; simp only [star_one, mass]

lemma mass_prod (A : Amp X) (B : Amp Y) : (A.prod B).mass = A.mass * B.mass := by
  rw [mass,prod_apply _ _ continuous_const]
  exact A.eval_const _

end

lemma mass_star (A : Amp G) : (star A).mass = star A.mass := by
  rw [star_def, mass_push _ continuous_inv,mass_mirror]

@[simp] lemma mass_one : (1 : Amp G).mass = 1 := mass_point _

lemma mass_mul (A B : Amp G) : (A*B).mass = A.mass * B.mass := by
  rw [mass,mul_apply _ _ continuous_const, eval_const]; rfl

lemma Within.mul_of_point_mul (h : A.Within s)
    (e : ∀ x ∈ s, point x * B = D) : A * B = A.mass • D := by
  ext f hf
  rw [smul_apply, ← eval_const, mul_apply _ _ hf]
  refine h (by fun_prop) continuous_const fun x hx => ?_
  rw [← point_mul_apply _ _ hf,e x hx]

lemma Within.mul_of_mul_point (h : A.Within s)
    (e : ∀ x ∈ s, B * point x = D) : B * A = A.mass • D := by
  ext f hf
  rw [smul_apply, ← eval_const, mul_apply _ _ hf, B.swap A (by fun_prop)]
  refine h (by fun_prop) continuous_const fun x hx => ?_
  rw [← mul_point_apply _ _ hf,e x hx]

end OAI.NumberTheory.RankCircuits.LT.Amp
