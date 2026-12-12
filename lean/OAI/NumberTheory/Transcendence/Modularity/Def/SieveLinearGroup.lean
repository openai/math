module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GLocal
public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.PGroup

/-!
# Some elementary GL₂(𝔽ₚ) and PGL₂(𝔽ₚ) facts

For both the Kummer sieve and the interpolation argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Sieving

open Matrix MatrixGroups

attribute [local instance] factInterp

variable {p : Nat.Primes}
local notation "k" => ZMod p

open G2 ProjGenLinGroup

lemma n_pow (r : ℕ) : n k 1 ^ r = n k r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]

lemma n_all_mem {H : Subgroup (GL (Fin 2) k)} (h : n k 1 ∈ H) (x : k) : n k x ∈ H := by
  rw [← ZMod.natCast_zmod_val x, ← n_pow]
  exact H.pow_mem h _

lemma gl_induction (P : GL (Fin 2) k → Prop)
    (hn : P (n k 1)) (ha : ∀ x, P (a k x)) (hw : P (w k))
    (hm : ∀ g h, P g → P h → P (g * h)) (g) : P g := by
  let S : Submonoid (GL (Fin 2) k) := ⟨⟨{g | P g}, hm _ _⟩, by simpa using ha 1⟩
  let H : Subgroup (GL (Fin 2) k) := ⟨S, by
    rw [← Submonoid.closure_eq S, ← Subgroup.closure_toSubmonoid_of_finite]
    exact (Subgroup.closure _).inv_mem⟩
  have hd (x) : P (d k x) := by
    rw [← mul_inv_cancel_right (d k x) (w k), ← w_a]
    exact hm _ _ (hm _ _ hw (ha x)) (H.inv_mem hw)
  have hup (g) (hg : g ∈ B k) : P g := by
    obtain ⟨x,u,v,rfl⟩ := upper g hg
    exact hm _ _ (hm _ _ (n_all_mem (H := H) hn x) (ha u)) (hd v)
  by_cases hg : g ∈ B k
  · exact hup _ hg
  obtain ⟨b,hb,x,rfl⟩ := bruhat g hg
  exact hm _ _ (hm _ _ (hup _ hb) hw) (n_all_mem (H := H) hn x)

lemma pgl_induction (P : PGL(2, k) → Prop)
    (hn : P (mk (n k 1))) (ha : ∀ x, P (mk (a k x))) (hw : P (mk (w k)))
    (hm : ∀ g h, P g → P h → P (g * h)) (g) : P g :=
  induction_on g (gl_induction (fun b => P (mk b)) hn ha hw fun g h hg hh => by
    rw [map_mul]; exact hm _ _ hg hh)

lemma card_gl : Nat.card (GL (Fin 2) k) =
    p.val * ((p.val ^ 2 - 1) * (p.val - 1)) := by
  rw [card_GL_field, ZMod.card]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [mul_left_comm p.val, Nat.mul_sub p.val, sq, mul_one]

/-- A subgroup (in GL₂ or any quotient) of order divisible by p contains a
conjugate of a standard unipotent (its image). -/
lemma contains_n_aux {G : Type*} [Group G]
    (f : GL (Fin 2) k →* G) (hf : Function.Surjective f)
    (H : Subgroup G) (hd : p.val ∣ Nat.card H) :
    ∃ g, g⁻¹ * f (n k 1) * g ∈ H := by
  have hi : ¬ p.val ∣ Nat.card (G ⧸ H) := by
    intro hi
    have h : p.val * p.val ∣ Nat.card G :=
      (mul_dvd_mul hi hd).trans (dvd_of_eq H.index_mul_card)
    replace h := h.trans (Subgroup.card_dvd_of_surjective f hf)
    rw [card_gl, Nat.mul_dvd_mul_iff_left p.prop.pos, p.prop.dvd_mul,
        Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ p.prop.pos) (dvd_pow_self _ (by decide)),
        Nat.dvd_sub_iff_right p.prop.pos dvd_rfl, or_self] at h
    exact p.prop.not_dvd_one h
  have hp : IsPGroup p (Subgroup.zpowers (f (n k 1))) := by
    rintro ⟨_, i, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (_ ^ i) ^ _ = (1 : G)
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← map_pow, n_pow]
    simp
  obtain ⟨⟨g⟩,hg⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card _ hi
  refine ⟨g, ?_⟩
  rw [mul_assoc]
  exact QuotientGroup.eq.mp (hg ⟨_, Subgroup.mem_zpowers _⟩).symm

lemma contains_n (H : Subgroup (GL (Fin 2) k)) (hd : p.val ∣ Nat.card H) :
    ∃ g, g⁻¹ * n k 1 * g ∈ H :=
  contains_n_aux (.id _) Function.surjective_id H hd

end OAI.NumberTheory.Transcendence.Modularity.Def.Sieving
