module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Filter.Cofinite

/-!
Algebraic multilinear extension from tuples of generators in a restricted product.
We use this to tensor two families of finite-place functionals.
-/

@[expose] public section

open Function Filter

namespace OAI.NumberTheory.Langlands.RS

variable {ι k G : Type*} [DecidableEq ι] [Field k] {P V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [AddCommGroup G] [Module k G]

variable (k) in
def LinearSlot (f : (∀ i, V i) → G) (i : ι) : Prop :=
  ∀ x, ∃ L : V i →ₗ[k] G, ∀ y, f (update x i y) = L y

namespace RestrictedLift

omit [DecidableEq ι] in
private lemma extend_one {i : ι} {φ : P i → V i}
    (hφ : Submodule.span k (Set.range φ) = ⊤) :
    ∃ T : (P i → G) →ₗ[k] (V i →ₗ[k] G), ∀ L, T (fun p => L (φ p)) = L := by
  let r : (V i →ₗ[k] G) →ₗ[k] (P i → G) :=
    LinearMap.pi (fun p => LinearMap.flip (LinearMap.id) (φ p))
  have he : LinearMap.ker r = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun f g h => LinearMap.ext_on hφ ?_
    rintro _ ⟨p, rfl⟩
    exact congrFun h p
  obtain ⟨T, hT⟩ := r.exists_leftInverse_of_injective he
  exact ⟨T, fun L => DFunLike.congr_fun hT L⟩

variable (φ : ∀ i, P i → V i) (hφ : ∀ i, Submodule.span k (Set.range (φ i)) = ⊤)
include hφ

private lemma extend_finset (f : (∀ i, P i) → G)
    (hf : ∀ i p, ∃ L : V i →ₗ[k] G, ∀ q, f (update p i q) = L (φ i q)) (s : Finset ι) :
    ∃ F : (∀ i, P i) → (∀ i, V i) → G,
      (∀ i ∈ s, ∀ p, LinearSlot k (F p) i) ∧
      ∀ p x q, (∀ i ∈ s, x i = φ i (q i)) → (∀ i ∉ s, p i = q i) → F p x = f q := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun p _ => f p, by simp, fun p x q _ h => ?_⟩
    exact congrArg f (funext fun i => h i (Finset.notMem_empty _))
  | @insert i s hi ih =>
    obtain ⟨F, hL, hM⟩ := ih
    obtain ⟨T, hT⟩ := extend_one (G := G) (hφ i)
    refine ⟨fun p x => T (fun q => F (update p i q) (update x i 0)) (x i), ?_, ?_⟩
    · intro j hj p x
      rcases Finset.mem_insert.mp hj with rfl|hj
      · refine ⟨T (fun q => F (update p j q) (update x j 0)), fun y => ?_⟩
        simp
      have hne : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      choose L hL' using fun q => hL j hj (update p i q) (update x i 0)
      refine ⟨(T.flip (x i)).comp (LinearMap.pi L), fun y => ?_⟩
      beta_reduce
      rw [update_of_ne hne, update_comm hne.symm]
      simp only [hL']
      rfl
    · intro p x q hx hp
      obtain ⟨L, hL'⟩ := hf i q
      have hz (a : P i) : F (update p i a) (update x i 0) = L (φ i a) := by
        rw [← hL']
        apply hM
        · intro j hj
          have hne : j ≠ i := ne_of_mem_of_not_mem hj hi
          rw [update_of_ne hne, update_of_ne hne, hx j (Finset.mem_insert_of_mem hj)]
        · intro j hj
          by_cases hne : j = i
          · subst j; simp
          · rw [update_of_ne hne, update_of_ne hne, hp j (by simp [hne, hj])]
      beta_reduce
      rw [funext hz, hT, hx i (Finset.mem_insert_self ..), ← hL', update_eq_self]

omit hφ [∀ i, AddCommGroup (V i)] in
lemma induction_finset (b : ∀ i, P i) (t : Finset ι)
    (C : (∀ i, V i) → Prop)
    (hb : ∀ p : ∀ i, P i, (∀ i ∉ t, p i = b i) → C (fun i => φ i (p i)))
    (hs : ∀ i ∈ t, ∀ x, (∀ q, C (update x i (φ i q))) → C x)
    (x) (hx : ∀ i ∉ t, x i = φ i (b i)) : C x := by
  -- Eliminate exceptional coordinates successively.
  suffices ∀ s ⊆ t, ∀ p : ∀ i, P i, (∀ i ∉ t, p i = b i) →
      ∀ y, (∀ i ∉ s, y i = φ i (p i)) → C y from
    this t le_rfl b (by simp) x hx
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ p hp y hy
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const] at hy
    exact funext hy ▸ hb p hp
  | @insert i s hi ih =>
    intro hsub p hp y hy
    obtain ⟨hit, hst⟩ := Finset.insert_subset_iff.mp hsub
    apply hs i hit
    intro q
    apply ih hst (update p i q)
    · intro j hj
      rw [update_of_ne (ne_of_mem_of_not_mem hit hj).symm, hp j hj]
    · intro j hj
      by_cases hne : j = i
      · subst j; simp
      · rw [update_of_ne hne, update_of_ne hne, hy j (by simp [hne, hj])]

lemma ext_finset (b : ∀ i, P i) (t : Finset ι)
    {f g : (∀ i, V i) → G} (hf : ∀ i ∈ t, LinearSlot k f i) (hg : ∀ i ∈ t, LinearSlot k g i)
    (he : ∀ p : ∀ i, P i, (∀ i ∉ t, p i = b i) →
      f (fun i => φ i (p i)) = g (fun i => φ i (p i)))
    (x) (hx : ∀ i ∉ t, x i = φ i (b i)) : f x = g x := by
  refine induction_finset φ b t (fun x => f x = g x) he ?_ x hx
  intro i hi y hy
  obtain ⟨L, hL⟩ := hf i hi y
  obtain ⟨M, hM⟩ := hg i hi y
  have e : L = M := by
    apply LinearMap.ext_on (hφ i)
    rintro _ ⟨q, rfl⟩
    rw [← hL, ← hM, hy]
  have e' : f (update y i (y i)) = g (update y i (y i)) := by rw [hL, hM, e]
  rwa [update_eq_self] at e'

/-- Extend from generators one finite set at a time, then patch. -/
theorem exists_extension (b : ∀ i, P i) (f : (∀ i, P i) → G)
    (hf : ∀ i p, ∃ L : V i →ₗ[k] G, ∀ q, f (update p i q) = L (φ i q)) :
    ∃ F : (∀ i, V i) → G, (∀ i, LinearSlot k F i) ∧
      (∀ p : ∀ i, P i, (∀ᶠ i in cofinite, p i = b i) → F (fun i => φ i (p i)) = f p) ∧
      ∀ x, F x ≠ 0 → ∀ᶠ i in cofinite, x i = φ i (b i) := by
  classical
  choose F hL hM using extend_finset φ hφ f hf
  have hm (s) (p : ∀ i, P i) (hp : ∀ i ∉ s, p i = b i) :
      F s b (fun i => φ i (p i)) = f p :=
    hM s b _ p (fun _ _ => rfl) (fun i hi => (hp i hi).symm)
  have he {s t : Finset ι} (hst : s ⊆ t) {x} (hx : ∀ i ∉ s, x i = φ i (b i)) :
      F s b x = F t b x :=
    ext_finset φ hφ b s (fun i hi => hL _ i hi b) (fun i hi => hL _ i (hst hi) b)
      (fun p hp => (hm s p hp).trans (hm t p (fun i hi => hp i (mt (@hst i) hi))).symm) _ hx
  let good (x : ∀ i, V i) := ∀ᶠ i in cofinite, x i = φ i (b i)
  have exc {q : ι → Prop} (h : ∀ᶠ i in cofinite, q i) :
      ∃ s : Finset ι, ∀ i ∉ s, q i := by
    exact ⟨(eventually_cofinite.mp h).toFinset, by simp⟩
  let lift x := if h : good x then F (exc h).choose b x else 0
  have hl {x s} (hx : ∀ i ∉ s, x i = φ i (b i)) :
      lift x = F s b x := by
    have hg : good x := s.eventually_cofinite_notMem.mono hx
    let t := (exc hg).choose
    simp only [lift, dite_eq_left hg]
    exact (he (Finset.subset_union_left (s₁ := t) (s₂ := s)) (exc hg).choose_spec).trans
      (he Finset.subset_union_right hx).symm
  refine ⟨lift, ?_, ?_, ?_⟩
  · intro i x
    by_cases h : good x
    · obtain ⟨s, hs⟩ := exc h
      obtain ⟨L, hL'⟩ := hL (insert i s) i (Finset.mem_insert_self ..) b x
      refine ⟨L, fun y => ?_⟩
      rw [← hL']
      apply hl
      intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      rw [update_of_ne hj.1, hs j hj.2]
    · refine ⟨0, fun y => ?_⟩
      simp only [LinearMap.zero_apply, lift]
      refine dite_eq_right (fun hy => h ?_)
      filter_upwards [hy, eventually_cofinite_ne i] with j hj hji
      rwa [update_of_ne hji] at hj
  · intro p hp
    obtain ⟨s, hs⟩ := exc hp
    exact (hl (fun i hi => congrArg (φ i) (hs i hi))).trans (hm s p hs)
  · intro x hx
    by_contra h
    exact hx (dite_eq_right h)

end RestrictedLift
end OAI.NumberTheory.Langlands.RS
