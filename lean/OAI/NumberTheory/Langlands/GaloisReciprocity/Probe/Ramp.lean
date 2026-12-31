module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.LieTheory.Langlands.EndExp
import OAI.NumberTheory.Langlands.FRep.Char
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Ramps

A family of actions along one parameter, polynomial of degree
less than dimension, with constant trace and known trivial points.
Closed under tensor. Used for width bounds at tame inertia.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {k T : Type} [Field k]
  {A B C : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] {t : T → k}

def Curve (t : T → k) (n : ℕ) (f : T → A) : Prop :=
  ∃ c : Fin n → A, ∀ x, f x = ∑ i : Fin n, t x ^ (i : ℕ) • c i

namespace Curve

variable {m n : ℕ} {f : T → A} {g : T → B}

lemma monomial (a : A) {i : ℕ} (hi : i < n) :
    Curve t n (fun x => t x ^ i • a) := by
  let j : Fin n := ⟨i,hi⟩
  exact ⟨fun l => if l = j then a else 0, fun x => by simp [smul_ite, j]⟩

lemma sum {I : Type} [Fintype I] {f : I → T → A} (h : ∀ i, Curve t n (f i)) :
    Curve t n (fun x => ∑ i, f i x) := by
  choose c hc using h
  exact ⟨fun j => ∑ i, c i j, fun x => by simp only [hc, Finset.smul_sum]; rw [Finset.sum_comm]⟩


lemma mono (h : Curve t m f) (le : m ≤ n) : Curve t n f := by
  obtain ⟨c,hc⟩ := h
  rw [funext hc]
  exact sum fun i => monomial _ (i.isLt.trans_le le)

lemma map (h : Curve t n f) (L : A →ₗ[k] B) : Curve t n (fun x => L (f x)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨L ∘ c, fun x => by simp [hc]⟩

lemma map₂ (L : A →ₗ[k] B →ₗ[k] C) (h : Curve t m f) (h' : Curve t n g) :
    Curve t (m*n) (fun x => L (f x) (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  simp_rw [ha,hb,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_smul, ← pow_add]
  refine sum fun i => sum fun j => monomial _ ?_
  have h := Nat.mul_le_mul i.isLt j.isLt
  nlinarith

lemma pi {I : Type} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {v : T → ∀ i, V i} (h : ∀ i, Curve t n (fun x => v x i)) : Curve t n v := by
  choose c hc using h
  exact ⟨fun j i => c i j,fun x => funext fun i => by simpa using hc i x⟩


lemma width (h : Curve t n f) :
    Module.finrank k (Submodule.span k (Set.range f)) ≤ n := by
  classical
  obtain ⟨c,hc⟩ := h
  have h : Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have := FiniteDimensional.span_of_finite k (Set.finite_range c)
  refine (Submodule.finrank_mono h).trans ((finrank_span_le_card _).trans ?_)
  simpa using Finset.card_image_le (s := Finset.univ) (f := c)

end Curve

variable {G : Type} [Group G] {X Y : FRep k G} {p : T → G}

/-- Polynomial action along p. -/
structure Ramp (t : T → k) (p : T → G) (X : FRep k G) : Prop where
  curve : Curve t X.dim (fun x => X.ρ (p x))
  zero x : t x = 0 → X.ρ (p x) = 1
  char x : X.char (p x) = X.dim

namespace Ramp

open LieTheory.Langlands

lemma tensor (hx : Ramp t p X) (hy : Ramp t p Y) : Ramp t p (X.tensor Y) where
  curve := by
    rw [FRep.dim_tensor]
    exact Curve.map₂ (TensorProduct.mapBilinear (.id k) ..) hx.curve hy.curve
  zero x e := by
    change TensorProduct.map _ _ = _
    rw [hx.zero _ e, hy.zero _ e]
    exact TensorProduct.map_id
  char x := by simp [hx.char, hy.char]


lemma conj (hx : Ramp t p X) (g : G) : Ramp t (fun x => g * p x * g⁻¹) X where
  curve := by
    simp_rw [map_mul]
    exact hx.curve.map ((LinearMap.mulRight k _).comp (LinearMap.mulLeft k _))
  zero x e := by rw [map_mul,map_mul,hx.zero _ e,mul_one, ← map_mul]; simp
  char x := by rw [FRep.char_conj,hx.char]

lemma exp [CharZero k] {N : Module.End k X} (h : IsNilpotent N)
    (he : ∀ x, X.ρ (p x) = endExp (t x • N)) : Ramp t p X := by
  let := Module.compHom X (algebraMap ℚ k)
  have hn := LinearMap.aeval_self_charpoly N
  rw [h.charpoly_eq_X_pow_finrank,map_pow,Polynomial.aeval_X] at hn
  change N ^ X.dim = 0 at hn
  constructor
  · refine ⟨fun i => ((i.val.factorial : ℚ))⁻¹ • N^i.val, fun x => ?_⟩
    dsimp only
    rw [he,endExp_eq,IsNilpotent.exp_eq_sum (k := X.dim) (by rw [smul_pow,hn,smul_zero]),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow,smul_comm]
  · intro x e; rw [he,e,zero_smul,endExp_zero]
  · intro x
    have t := LinearMap.isNilpotent_trace_of_isNilpotent
      (h.smul (t x)).isNilpotent_exp_sub_one
    rw [FRep.char,he,endExp_eq]
    have := t.eq_zero
    rwa [map_sub,LinearMap.trace_one,sub_eq_zero] at this

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ramp
