module

public import OAI.NumberTheory.ShaFiniteness.Seed.Cheap

/-!
# Q-adic prescriptions on sections

Packaging for application of `section_target`.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {E : Geo} {p q : Nat.Primes} {J : ℕ} {K : Amb} {H : ℝ}
  {B : Set (Pt → ℂ)} {f t : Pt → ℂ}

/-- Near with respect to a basis (or family of sections). -/
def Near (E : Geo) (J : ℕ) (B : Set (Pt → ℂ))
    (e : Pad p) (f t : Pt → ℂ) : Prop :=
  ∀ (P) {r : ℝ}, 0 ≤ r → (∀ b ∈ B, feeS E 1 J (.fin e) b P ≤ r) →
    feeS E 1 J (.fin e) (f-t) P ≤ rad p ^ 3 * r

lemma Near.uniform {e : Pad p} (h : Near E J B e f t)
    (hb : ∀ b ∈ B, Cheap E K J H b) (P) :
    feeS E 1 J (.fin e) (f-t) P ≤ rad p ^ 3 :=
  (h P zero_le_one (fun b hx => (hb b hx).fin e P)).trans_eq (mul_one _)

/-- At e we can force G on the global section. -/
def CanForce (E : Geo) (K : Amb) (J : ℕ) (B : Set (Pt → ℂ))
    (e : Pad p) (G : (Pt → ℂ) → Prop) : Prop :=
  ∃ t ∈ Sects E 1 J, OnField E (K ⊔ padQ e) t ∧ (∀ P, feeS E 1 J (.fin e) t P ≤ 1) ∧
    ∀ f ∈ Sects E 1 J, OnField E K f → Near E J B e f t → G f

variable [NumberField K]

lemma prescribe (hJ : 0 < J) (hb : ∀ b ∈ B, Cheap E K J H b)
    (hs : Submodule.span ℂ B = Sects E 1 J)
    (S : Finset Nat.Primes) (G : ∀ p, Pad p → (Pt → ℂ) → Prop)
    (h : ∀ p ∈ S, ∀ e : Pad p, CanForce E K J B e (G p e)) :
    ∃ f, Cheap E K J
      (log J + (adelicCost K + ∑ p ∈ S, 3 * log p.val) + H) f ∧
      ∀ p ∈ S, ∀ e, IsRep K e → G p e f := by
  unfold CanForce at h
  choose! t ht htK ht' htG using h
  obtain ⟨f,hf,hcov,hnear,hout,harch⟩ :=
    section_target (D := Sects E 1 J) (act := fun g => E.auto g)
      K B hs (fun b hx => (hb b hx).cov) S (fun _ => 3) t
      (fun p hp e _ => ⟨ht p hp e,htK p hp e⟩)
  have hn (p) (hp : p ∈ S) (e : Pad p) (he : IsRep K e) :
      Near E J B e f (t p e) :=
    fun P _ hr => hnear p hp e he P (pow_nonneg (green_pos ..).le _) hr
  refine ⟨f,⟨hf,hcov,?_,?_⟩,fun p hp e he => htG p hp e f hf hcov (hn p hp e he)⟩
  · intro p e P
    by_cases hp : p ∈ S
    · obtain ⟨d,hd,g,hg,hi⟩ := toRep K e
      rw [← fee_iso hcov hg hi]
      apply (feeS_ultra _ _ _ _ _ (t p d) _).1.trans
      exact max_le (ht' p hp d _) (((hn p hp d hd).uniform hb _).trans (rad_pow ..))
    · exact hout p hp e P (pow_nonneg (green_pos ..).le _) zero_le_one
        (fun b hx => (hb b hx).fin e P)
  · intro σ P
    rw [exp_add]
    have hv := harch σ P (pow_nonneg (green_pos ..).le _) (exp_pos _).le
      (fun b hx => (hb b hx).arch σ P)
    rw [finrank_Sects _ _ _ (by simpa), one_pow, one_mul] at hv
    simpa only [Nat.cast_ofNat] using! hv

lemma prescribe_pair (hJ : 0 < J) (hb : ∀ b ∈ B, Cheap E K J H b)
    (hs : Submodule.span ℂ B = Sects E 1 J) (hne : p ≠ q)
    {G : Pad p → (Pt → ℂ) → Prop} {G' : Pad q → (Pt → ℂ) → Prop}
    (h : ∀ e, CanForce E K J B e (G e))
    (h' : ∀ d, CanForce E K J B d (G' d)) :
    ∃ f, Cheap E K J
      (log J + (adelicCost K + (3*log p.val + 3*log q.val)) + H) f ∧
      (∀ e, IsRep K e → G e f) ∧ (∀ d, IsRep K d → G' d f) := by
  let g : ∀ r, Pad r → (Pt → ℂ) → Prop := fun _ _ _ => True
  let w := Function.update (Function.update g q G') p G
  have hp : w p = G := Function.update_self ..
  have hq : w q = G' := (Function.update_of_ne hne.symm ..).trans (Function.update_self ..)
  have hh : ∀ r ∈ ({p,q} : Finset Nat.Primes), ∀ e, CanForce E K J B e (w r e) := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton,
      forall_eq, hp,hq]
    exact ⟨h,h'⟩
  simpa only [Finset.sum_pair hne, Finset.forall_mem_insert, Finset.mem_singleton,
      forall_eq, hp,hq]
    using prescribe hJ hb hs {p,q} w hh

end Seed
end OAI.NumberTheory.ShaFiniteness
