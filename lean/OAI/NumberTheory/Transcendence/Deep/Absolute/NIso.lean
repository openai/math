module

public import Mathlib.Algebra.Exact.Basic

/-!
# Additive localization

For work with coefficients which are a priori just abelian groups,
an additive formulation of localization is convenient. Here we
work with inverting a single natural number `p`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Function

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable {p : ℕ} {f : M →+ N} {g : N →+ P}

/-- The additive group becomes zero after inverting p. -/
def NNull (p : ℕ) (M : Type*) [AddCommGroup M] : Prop :=
  ∀ x : M, ∃ n : ℕ, p ^ n • x = 0

/-- Additive map which is an isomorphism after inverting p. -/
structure NIso (p : ℕ) (f : M →+ N) : Prop where
  inj (x) (hx : f x = 0) : ∃ n : ℕ, p ^ n • x = 0
  surj (y) : ∃ (n : ℕ) (x : M), f x = p ^ n • y


namespace NIso

lemma eq (h : NIso p f) {x y} (e : f x = f y) :
    ∃ n : ℕ, p ^ n • x = p ^ n • y := by
  simpa [smul_sub, sub_eq_zero] using h.inj (x - y) (by rw [map_sub, e, sub_self])

lemma of_bijective (h : Bijective f) : NIso p f where
  inj x hx := ⟨0, by simpa using h.1 (hx.trans (map_zero f).symm)⟩
  surj y := ⟨0, h.2 _⟩

lemma comp (hg : NIso p g) (hf : NIso p f) : NIso p (g.comp f) where
  inj x hx := by
    obtain ⟨m, hm⟩ := hg.inj (f x) hx
    rw [← map_nsmul] at hm
    obtain ⟨n, hn⟩ := hf.inj _ hm
    exact ⟨n+m, by rwa [pow_add, mul_smul]⟩
  surj z := by
    obtain ⟨m, y, hm⟩ := hg.surj z
    obtain ⟨n, x, hn⟩ := hf.surj y
    exact ⟨n+m, x, by rw [AddMonoidHom.comp_apply, hn, map_nsmul, hm, pow_add, mul_smul]⟩

lemma of_comp_inj
    (hg : ∀ y, g y = 0 → ∃ n : ℕ, p ^ n • y = 0)
    (h : NIso p (g.comp f)) : NIso p f where
  inj x hx := h.inj x (by rw [AddMonoidHom.comp_apply, hx, map_zero])

  surj y := by
    obtain ⟨m, x, hx⟩ := h.surj (g y)
    rw [AddMonoidHom.comp_apply] at hx
    obtain ⟨n, hn⟩ := hg (f x - p ^ m • y) (by rw [map_sub, hx, map_nsmul, sub_self])
    rw [smul_sub, sub_eq_zero] at hn
    exact ⟨n+m, p ^ n • x, by rwa [map_nsmul, pow_add, mul_smul]⟩

lemma of_comp_surj
    (hf : ∀ y, ∃ (n : ℕ) (x : M), f x = p ^ n • y)
    (h : NIso p (g.comp f)) : NIso p g where
  inj y hy := by
    obtain ⟨m, x, hx⟩ := hf y
    obtain ⟨n, hn⟩ := h.inj x (by rw [AddMonoidHom.comp_apply, hx, map_nsmul, hy, smul_zero])
    exact ⟨n+m, by rw [pow_add, mul_smul, ← hx, ← map_nsmul, hn, map_zero]⟩
  surj z := by
    obtain ⟨n, x, hx⟩ := h.surj z
    exact ⟨n, f x, hx⟩

lemma post_iff (hg : NIso p g) : NIso p (g.comp f) ↔ NIso p f :=
  ⟨of_comp_inj hg.inj, hg.comp⟩

lemma pre_iff (hf : NIso p f) : NIso p (g.comp f) ↔ NIso p g :=
  ⟨of_comp_surj hf.surj, fun hg => hg.comp hf⟩

lemma nNull_iff (h : NIso p f) : NNull p M ↔ NNull p N := by
  constructor
  · intro hn y
    obtain ⟨m, x, hx⟩ := h.surj y
    obtain ⟨n, hn⟩ := hn x
    exact ⟨n+m, by rw [pow_add, mul_smul, ← hx, ← map_nsmul, hn, map_zero]⟩
  · intro hn x
    obtain ⟨m, hm⟩ := hn (f x)
    obtain ⟨n, hn⟩ := h.inj (p ^ m • x) (by rwa [map_nsmul])
    exact ⟨n+m, by rwa [pow_add, mul_smul]⟩

end NIso

lemma NNull.of_subsingleton [Subsingleton M] : NNull p M :=
  fun _ => ⟨0, Subsingleton.elim ..⟩

lemma NNull.extension (e : Exact f g) (h : NNull p M) (k : NNull p P) : NNull p N := by
  intro y
  obtain ⟨m, hm⟩ := k (g y)
  obtain ⟨x, hx⟩ := (e (p ^ m • y)).mp (by rwa [map_nsmul])
  obtain ⟨n, hn⟩ := h x
  exact ⟨n+m, by rw [pow_add, mul_smul, ← hx, ← map_nsmul, hn, map_zero]⟩

end OAI.NumberTheory.Transcendence
