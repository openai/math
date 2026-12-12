module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Quotient

/-!
# Induction of Artin representations; Frobenius reciprocity

We use the usual coinduction model. Besides the usual right adjunction,
in our open finite-index situation with injective group map
we also give the left adjunction, using the natural extension-by-zero
inside the function model. In particular our inductions include
from open subgroups.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

theorem finite_quotient_range (ho : IsOpenMap f) : Finite (H ⧸ f.range) :=
  f.range.quotient_finite_of_isOpen ho.isOpen_range

/-- Evaluation on the induced representation. -/
def eval (h : H) : (A.coind f ho).V →ₗ[k] A.V where
  toFun x := x.val h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_rho (h t : H) (x : (A.coind f ho).V) :
    A.eval f ho t ((A.coind f ho).ρ h x) = A.eval f ho (t*h) x := rfl

theorem eval_mul (g : G) (t : H) (x : (A.coind f ho).V) :
    A.eval f ho (f g * t) x = A.ρ g (A.eval f ho t x) := x.prop g t


theorem eval_ext {x y : (A.coind f ho).V}
    (e : ∀ h, A.eval f ho h x = A.eval f ho h y) : x = y :=
  Subtype.ext (funext e)

def coindCounit : ((A.coind f ho).comp f hc).Hom A :=
  ⟨A.eval f ho 1, fun g => LinearMap.ext fun x => by
    change A.eval f ho (1 * f g) x = _
    rw [one_mul, ← mul_one (f g), eval_mul]
    rfl⟩

section Right

def liftToCoind (p : (B.comp f hc).Hom A) :
    B.Hom (A.coind f ho) where
  toLinearMap := {
    toFun x := ⟨fun h => p (B.ρ h x), fun g h => by
      change p (B.ρ (f g * h) x) = _
      rw [B.rho_mul_apply]
      exact p.map_rho g _⟩
    map_add' x y := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = p (B.ρ h x) + p (B.ρ h y)
      rw [map_add,map_add])
    map_smul' c x := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = c • p (B.ρ h x)
      rw [map_smul,map_smul]) }
  isIntertwining' t := LinearMap.ext fun x => Subtype.ext (funext fun h => by
    change p (B.ρ h (B.ρ t x)) = p (B.ρ (h*t) x)
    rw [B.rho_mul_apply])


/-- Right adjunction, evaluation at the identity. -/
def homToCoind : B.Hom (A.coind f ho) ≃ₗ[k] (B.comp f hc).Hom A where
  toFun p := (A.coindCounit f ho hc).comp (B.homComp _ f hc p)
  invFun := A.liftToCoind B f ho hc
  left_inv p := DFunLike.ext _ _ fun x => A.eval_ext f ho fun h => by
    change A.eval f ho 1 (p (B.ρ h x)) = _
    rw [p.map_rho,eval_rho,one_mul]
  right_inv p := DFunLike.ext _ _ fun x => by
    change p (B.ρ 1 x) = p x
    rw [map_one]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem homToCoind_apply (p : B.Hom (A.coind f ho)) (x : B.V) :
    A.homToCoind B f ho hc p x = A.eval f ho 1 (p x) := rfl

@[simp] theorem eval_homToCoind_symm (p : (B.comp f hc).Hom A) (x : B.V) (h : H) :
    A.eval f ho h ((A.homToCoind B f ho hc).symm p x) = p (B.ρ h x) := rfl

theorem pair_coind_right : B.pair (A.coind f ho) = (B.comp f hc).pair A :=
  (A.homToCoind B f ho hc).finrank_eq

end Right


section Generator

/-- Generator in the identity coset. -/
def generator (hi : Function.Injective f) : A.V →ₗ[k] (A.coind f ho).V where
  toFun v := ⟨fun h => Function.extend f A.ρ 0 h v, by
    intro g h
    change Function.extend f A.ρ 0 (f g * h) v =
      A.ρ g (Function.extend f A.ρ 0 h v)
    by_cases hh : h ∈ f.range
    · obtain ⟨y,rfl⟩ := hh
      rw [← map_mul, hi.extend_apply, hi.extend_apply, A.rho_mul_apply]
    · have nh : f g * h ∉ f.range :=
        mt (f.range.mul_mem_cancel_left ⟨g,rfl⟩).mp hh
      rw [Function.extend_apply' _ _ _ nh, Function.extend_apply' _ _ _ hh]
      simp⟩
  map_add' v w := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_add v w)
  map_smul' c v := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_smul c v)

theorem eval_generator (h : H) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = Function.extend f A.ρ 0 h v := rfl

@[simp] theorem eval_generator_apply (g : G) (v : A.V) :
    A.eval f ho (f g) (A.generator f ho hi v) = A.ρ g v := by
  rw [eval_generator, hi.extend_apply]

@[simp] theorem eval_one_generator (v : A.V) :
    A.eval f ho 1 (A.generator f ho hi v) = v := by
  simpa using eval_generator_apply A f ho hi 1 v


theorem eval_generator_of_notMem {h : H} (hn : h ∉ f.range) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = 0 := by
  rw [eval_generator, Function.extend_apply' _ _ _ hn]
  rfl

theorem generator_map (g : G) (v : A.V) :
    A.generator f ho hi (A.ρ g v) = (A.coind f ho).ρ (f g) (A.generator f ho hi v) := by
  refine A.eval_ext f ho fun h => ?_
  rw [eval_rho]
  by_cases hh : h ∈ f.range
  · obtain ⟨y,rfl⟩ := hh
    rw [← map_mul, eval_generator_apply, eval_generator_apply, A.rho_mul_apply]
  · have hn : h * f g ∉ f.range :=
      mt (f.range.mul_mem_cancel_right ⟨g,rfl⟩).mp hh
    rw [eval_generator_of_notMem _ _ _ _ hh, eval_generator_of_notMem _ _ _ _ hn]

def coindUnit (hi : Function.Injective f) :
    A.Hom ((A.coind f ho).comp f hc) :=
  ⟨A.generator f ho hi, fun g => LinearMap.ext (generator_map A f ho hi g)⟩

theorem coindUnit_apply (v : A.V) :
    A.coindUnit f ho hc hi v = A.generator f ho hi v := rfl

/-- Generator in coset `h`, represented by `h`. -/
def packet (hi : Function.Injective f) (h : H) :
    A.V →ₗ[k] (A.coind f ho).V :=
  (A.coind f ho).ρ h ∘ₗ A.generator f ho hi


theorem rho_packet (h t : H) (v : A.V) :
    (A.coind f ho).ρ h (A.packet f ho hi t v) = A.packet f ho hi (h*t) v :=
  ((A.coind f ho).rho_mul_apply ..).symm

theorem packet_mul (t : H) (g : G) (v : A.V) :
    A.packet f ho hi (t * f g) v = A.packet f ho hi t (A.ρ g v) := by
  rw [packet, LinearMap.comp_apply, rho_mul_apply, ← generator_map]
  rfl

theorem eval_packet (h t : H) (v : A.V) :
    A.eval f ho h (A.packet f ho hi t v) = A.eval f ho (h * t) (A.generator f ho hi v) := rfl

@[simp] theorem eval_inv_packet (t : H) (v : A.V) :
    A.eval f ho t⁻¹ (A.packet f ho hi t v) = v := by
  rw [eval_packet, inv_mul_cancel, eval_one_generator]

theorem eval_inv_packet_ne (s t : H)
    (hn : (s : H ⧸ f.range) ≠ (t : H ⧸ f.range)) (v : A.V) :
    A.eval f ho s⁻¹ (A.packet f ho hi t v) = 0 := by
  rw [eval_packet, eval_generator_of_notMem _ _ _ _ (mt QuotientGroup.eq.mpr hn)]


section Reps

variable {ι : Type} (r : ι → H)

theorem eval_ext_reps (hr : Function.Surjective (fun i => (r i : H ⧸ f.range)))
    {x y : (A.coind f ho).V}
    (h : ∀ i, A.eval f ho (r i)⁻¹ x = A.eval f ho (r i)⁻¹ y) : x = y := by
  refine A.eval_ext f ho fun t => ?_
  obtain ⟨i,hi⟩ := hr ↑(t⁻¹)
  obtain ⟨g,hg⟩ := QuotientGroup.eq.mp hi.symm
  rw [inv_inv] at hg
  rw [show t = f g * (r i)⁻¹ by rw [hg,mul_inv_cancel_right], eval_mul, eval_mul, h]

variable [Fintype ι]

theorem eval_sum_packet (hr : Function.Injective (fun i => (r i : H ⧸ f.range)))
    (v : ι → A.V) (i : ι) :
    A.eval f ho (r i)⁻¹ (∑ j, A.packet f ho hi (r j) (v j)) = v i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), eval_inv_packet]
  exact fun j _ h => eval_inv_packet_ne _ _ _ _ _ _ (hr.ne (Ne.symm h)) _

theorem sum_packet_of_reps (hr : Function.Bijective (fun i => (r i : H ⧸ f.range)))
    (x : (A.coind f ho).V) :
    ∑ i, A.packet f ho hi (r i) (A.eval f ho (r i)⁻¹ x) = x :=
  A.eval_ext_reps f ho r hr.surjective
    (eval_sum_packet A f ho hi r hr.injective (fun i => A.eval f ho (r i)⁻¹ x))

end Reps

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma bijective_out : Function.Bijective
    (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) := by
  rw [show (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) = id from funext Quotient.out_eq]
  exact Function.bijective_id

theorem sum_packet [Fintype (H ⧸ f.range)] (x : (A.coind f ho).V) :
    ∑ t : H ⧸ f.range, A.packet f ho hi t.out (A.eval f ho t.out⁻¹ x) = x :=
  sum_packet_of_reps _ _ _ _ _ (bijective_out f) _

include ho hi in
theorem atReps_surjective : Function.Surjective (A.atReps f) := by
  -- ho needed to have cosets finite
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  intro v
  exact ⟨_, funext (eval_sum_packet A f ho hi _ (bijective_out f).injective v)⟩

def coindEquiv (hi : Function.Injective f) :
    (A.coind f ho).V ≃ₗ[k] ((H ⧸ f.range) → A.V) :=
  LinearEquiv.ofBijective (A.atReps f)
    ⟨A.atReps_injective f, A.atReps_surjective f ho hi⟩


@[simp] theorem coindEquiv_apply (x : (A.coind f ho).V) (t : H ⧸ f.range) :
    A.coindEquiv f ho hi x t = A.eval f ho t.out⁻¹ x := rfl

include hi in
theorem dim_coind : (A.coind f ho).dim = f.range.index * A.dim := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  rw [dim, (A.coindEquiv f ho hi).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card]
  rfl

variable {V : Type} [AddCommGroup V] [Module k V]

theorem ext_packet {p q : (A.coind f ho).V →ₗ[k] V}
    (e : ∀ t v, p (A.packet f ho hi t v) = q (A.packet f ho hi t v)) : p = q := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  refine LinearMap.ext fun x => ?_
  rw [← sum_packet A f ho hi x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => e ..

/-- Push out of the induction, on the underlying vector spaces. -/
def fromCoind (d : H → A.V →ₗ[k] V) :
    (A.coind f ho).V →ₗ[k] V :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  ∑ t : H ⧸ f.range, d t.out ∘ₗ A.eval f ho t.out⁻¹


theorem fromCoind_packet (d : H → A.V →ₗ[k] V)
    (hd : ∀ t g v, d (t * f g) v = d t (A.ρ g v))
    (t : H) (v : A.V) :
    A.fromCoind f ho d (A.packet f ho hi t v) = d t v := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  let s : H ⧸ f.range := t
  have e : (s.out : H ⧸ f.range) = s := s.out_eq
  unfold fromCoind
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · obtain ⟨g,hg⟩ := (QuotientGroup.eq (b := t)).mp e
    rw [LinearMap.comp_apply, eval_packet, ← hg, eval_generator_apply, ← hd, hg,
      mul_inv_cancel_left]
  · intro a _ hn
    have ne : (a.out : H ⧸ f.range) ≠ (t : H ⧸ f.range) :=
      fun he => hn (a.out_eq.symm.trans he)
    rw [LinearMap.comp_apply, eval_inv_packet_ne _ _ _ _ _ _ ne, map_zero]

end Generator


section Left

def preGenerator (hi : Function.Injective f) :
    (A.coind f ho).Hom B →ₗ[k] A.Hom (B.comp f hc) where
  toFun p := (homComp _ _ f hc p).comp (A.coindUnit f ho hc hi)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext_generator {p q : (A.coind f ho).Hom B}
    (e : ∀ v, p (A.generator f ho hi v) = q (A.generator f ho hi v)) :
    p = q := by
  refine IntertwiningMap.ext (A.ext_packet f ho hi (fun t v => ?_))
  change p ((A.coind f ho).ρ t (A.generator f ho hi v)) = q ((A.coind f ho).ρ t _)
  rw [p.map_rho, q.map_rho, e]

theorem preGenerator_surjective :
    Function.Surjective (A.preGenerator B f ho hc hi) := by
  intro p
  let d (t : H) : A.V →ₗ[k] B.V := B.ρ t ∘ₗ p.toLinearMap
  let F := A.fromCoind f ho d
  have hF (t : H) (v : A.V) : F (A.packet f ho hi t v) = B.ρ t (p v) :=
    A.fromCoind_packet f ho hi d (fun t g v => by
      change B.ρ (t * f g) (p v) = B.ρ t (p (A.ρ g v))
      rw [rho_mul_apply, p.map_rho]
      rfl) t v

  have hm (h : H) : F ∘ₗ (A.coind f ho).ρ h = B.ρ h ∘ₗ F := by
    apply A.ext_packet f ho hi
    intros
    rw [LinearMap.comp_apply, rho_packet, LinearMap.comp_apply, hF, hF, rho_mul_apply]
  refine ⟨⟨F,hm⟩, DFunLike.ext _ _ fun v => ?_⟩
  change F (A.generator f ho hi v) = p v
  have e := hF 1 v
  rw [packet, LinearMap.comp_apply, map_one, map_one] at e
  exact e

/-- Left adjunction, precomposition with the natural generator. -/
def homFromCoind (hi : Function.Injective f) :
    (A.coind f ho).Hom B ≃ₗ[k] A.Hom (B.comp f hc) :=
  LinearEquiv.ofBijective (A.preGenerator B f ho hc hi)
    ⟨fun _ _ h => A.ext_generator B f ho hi (DFunLike.congr_fun h),
     A.preGenerator_surjective B f ho hc hi⟩

@[simp] theorem homFromCoind_apply (p : (A.coind f ho).Hom B) (v : A.V) :
    A.homFromCoind B f ho hc hi p v = p (A.generator f ho hi v) := rfl


@[simp] theorem homFromCoind_symm_generator (p : A.Hom (B.comp f hc)) (v : A.V) :
    (A.homFromCoind B f ho hc hi).symm p (A.generator f ho hi v) = p v :=
  DFunLike.congr_fun ((A.homFromCoind B f ho hc hi).apply_symm_apply p) v

@[simp] theorem homFromCoind_symm_packet (p : A.Hom (B.comp f hc)) (h : H) (v : A.V) :
    (A.homFromCoind B f ho hc hi).symm p (A.packet f ho hi h v) = B.ρ h (p v) := by
  rw [packet, LinearMap.comp_apply, Hom.map_rho, homFromCoind_symm_generator]

theorem homFromCoind_naturality {C : Artin k H} (g : B.Hom C) (p : (A.coind f ho).Hom B) :
    A.homFromCoind C f ho hc hi (g.comp p) =
      (B.homComp C f hc g).comp (A.homFromCoind B f ho hc hi p) := rfl

include hi in
theorem pair_coind_left : (A.coind f ho).pair B = A.pair (B.comp f hc) :=
  (A.homFromCoind B f ho hc hi).finrank_eq

end Left

end Artin

end OAI.NumberTheory.Transcendence
