module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Smooth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

variable {K L : Subgroup G}

/-- Normalized left-invariant average within a subgroup. -/
structure Avg (A : Amp G) (K : Subgroup G) : Prop where
  within : A.Within K
  mass : A.mass = 1
  left : ∀ x ∈ K, point x * A = A

lemma Avg.eq_of_right (h : A.Avg K) (b : B.Within K) (m : B.mass = 1)
    (r : ∀ x ∈ K, B * point x = B) : B = A := by
  have e := b.mul_of_point_mul h.left
  rw [m,one_smul,h.within.mul_of_mul_point r,h.mass,one_smul] at e
  exact e

lemma Avg.star_eq (h : A.Avg K) : star A = A := by
  apply h.eq_of_right
  · exact h.within.star.mono (fun x hx => (K.inv_mem_iff).mp hx)
  · rw [mass_star,h.mass,star_one]
  intro x hx
  rw [← inv_inv x, ← star_point, ← star_mul,h.left _ (K.inv_mem hx)]

lemma Avg.right (h : A.Avg K) (x : G) (hx : x ∈ K) : A * point x = A := by
  rw [← h.star_eq, ← inv_inv x, ← star_point, ← star_mul,h.left _ (K.inv_mem hx)]

lemma Avg.unique (h : A.Avg K) (h' : B.Avg K) : A = B :=
  h'.eq_of_right h.within h.mass h.right

lemma Avg.mirror_eq (h : A.Avg K) : A.mirror = A := by
  apply h.eq_of_right h.within.mirror
  · rw [mass_mirror,h.mass,star_one]
  intro x hx
  rw [← mirror_point x, ← mirror_mul,h.right x hx]

lemma Avg.push_inv (h : A.Avg K) : A.push (·⁻¹) = A := by
  have := h.star_eq; rwa [star_def,h.mirror_eq] at this

lemma Avg.mul_of_left (h : A.Avg K) (e : ∀ x ∈ K, point x * B = B) :
    A * B = B := by rw [h.within.mul_of_point_mul e,h.mass,one_smul]

lemma Avg.mul_of_right (h : A.Avg K) (e : ∀ x ∈ K, B * point x = B) :
    B * A = B := by rw [h.within.mul_of_mul_point e,h.mass,one_smul]

lemma Avg.mul_eq_iff (h : A.Avg K) : A * B = B ↔ ∀ x ∈ K, point x * B = B :=
  ⟨fun e x hx => by rw [← e, ← mul_assoc,h.left x hx], h.mul_of_left⟩

lemma Avg.rightMul_eq_iff (h : A.Avg K) : B * A = B ↔ ∀ x ∈ K, B * point x = B :=
  ⟨fun e x hx => by rw [← e,mul_assoc,h.right x hx], h.mul_of_right⟩

lemma Avg.idem (h : A.Avg K) : A * A = A := h.mul_of_left h.left

lemma Avg.push_of_surj (h : A.Avg K) {J : Subgroup H} {p : G → H}
    (c : Continuous p) (e : p '' (K : Set G) = J)
    (m : ∀ x ∈ K, ∀ y ∈ K, p (x*y) = p x * p y) :
    (A.push p).Avg J := by
  constructor
  · rw [← e]; exact h.within.push p
  · rw [mass_push _ c,h.mass]
  intro x hz
  obtain ⟨x,hx,rfl⟩ := show x ∈ p '' (K : Set G) by rw [e]; exact hz
  trans (point x * A).push p
  · rw [point_mul_push,push_push _ c (by fun_prop),point_mul_push,push_push _ (by fun_prop) c]
    exact h.within.push_eq (by fun_prop) (by fun_prop) (fun y hy => (m x hx y hy).symm)
  rw [h.left x hx]

lemma Avg.push (h : A.Avg K) {M : Type*} [FunLike M G H] [MonoidHomClass M G H]
    {p : M} (hp : Continuous p) : (A.push p).Avg (K.map p) :=
  h.push_of_surj hp rfl (fun _ _ _ _ => map_mul ..)

lemma Avg.prod {B : Amp H} {J : Subgroup H} (h : A.Avg K) (h' : B.Avg J) :
    (A.prod B).Avg (K.prod J) := by
  refine ⟨h.within.prod h'.within, ?_, ?_⟩
  · rw [mass_prod,h.mass,h'.mass,mul_one]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [← point_prod_point, ← prod_mul,h.left x hx,h'.left y hy]

lemma sandwich_apply (A B D : Amp G) (hf : Continuous f) :
    (A*D*B) f = D (fun x => (A * point x * B) f) := by
  rw [mul_assoc,mul_apply _ _ hf]
  simp only [mul_assoc, mul_apply _ _ hf]
  -- expand
  have e (a : G) : (D * B) (fun b => f (a*b)) =
      D (fun x => B (fun b => f (a*(x*b)))) :=
    mul_apply D B (by fun_prop)
  simp_rw [e]
  rw [A.swap D (by fun_prop)]
  refine congrArg _ (funext fun x => congrArg _ (funext fun a => ?_))
  exact (point_mul_apply x B (f := fun b => f (a*b)) (by fun_prop)).symm

lemma Within.sandwich (h : D.Within s) {P : Amp G}
    (e : ∀ x ∈ s, A * point x * B = P) :
    A * D * B = D.mass • P := by
  ext f hf
  rw [sandwich_apply _ _ _ hf,smul_apply, ← eval_const]
  refine h ?_ continuous_const (fun x hx => by rw [e x hx])
  simp_rw [mul_apply _ _ hf]
  -- (A * point x) _
  simp_rw [mul_point_apply A _ (f := fun a => B fun b => f (a*b)) (by fun_prop)]
  fun_prop

lemma Avg.factor {J : Subgroup G} (h : D.Avg J) (a : A.Avg K) (b : B.Avg L)
    (k : K ≤ J) (l : L ≤ J) (fac : (J : Set G) ⊆ (K : Set G) * (L : Set G)) :
    D = A * B := by
  have e (x) (hx : x ∈ J) : A * point x * B = A * B := by
    obtain ⟨y,hy,z,hz,rfl⟩ := fac hx
    rw [point_mul, ← mul_assoc A,a.right y hy,mul_assoc,b.left z hz]
  have r := h.within.sandwich e
  rwa [h.mass,one_smul,a.mul_of_left (fun x hx => h.left x (k hx)),
    b.mul_of_right (fun x hx => h.right x (l hx))] at r

lemma avg_one : (1 : Amp G).Avg ⊥ := by
  refine ⟨within_point 1,mass_one,?_⟩
  rintro x (rfl : x = 1)
  rw [point_one,mul_one]

end OAI.NumberTheory.RankCircuits.LT.Amp
