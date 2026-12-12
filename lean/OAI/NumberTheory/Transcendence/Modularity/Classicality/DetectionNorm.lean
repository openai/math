module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionBase
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Series
import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionSturm

/-!
# Norm from mixed quasimodular forms to level one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

variable {N : ℕ} [NeZero N] {k l d : ℕ} {f g : ℍ → ℂ}

section substitution

variable (a b : ℍ → ℂ) (z : ℍ → ℍ)

/-- On mixed forms of level N, replace weight variable by a,
anomaly variable by b, argument via z. -/
@[no_expose] def transform (N : ℕ) [NeZero N] (a b : ℍ → ℂ) (z : ℍ → ℍ) :
    Module.End ℂ (ℍ → ℂ) :=
  (replace_eval N a b z).choose

theorem transform_gen (hf : f ∈ pureForm N k) (i : ℕ) :
    transform N a b z (E2^i * f) = b^i * (a^k * (f ∘ z)) :=
  funext ((replace_eval N a b z).choose_spec _ i f (pure_cov hf))

theorem transform_pure (hf : f ∈ pureForm N k) :
    transform N a b z f = a^k * (f ∘ z) := by simpa using transform_gen a b z hf 0

theorem transform_one : transform N a b z 1 = 1 := by
  simpa using transform_pure a b z (pure_one (N := N))

theorem transform_mul (hf : f ∈ mixed N k) (hg : g ∈ mixed N l) :
    transform N a b z (f*g) = transform N a b z f * transform N a b z g := by
  induction hf using mixed_induction with
  | add _ _ _ _ r s => simp [add_mul, r, s]
  | gen _ _ _ _ hf =>
    induction hg using mixed_induction with
    | add _ _ _ _ r s => simp [mul_add, r, s]
    | gen _ _ _ _ hg =>
      rw [mul_mul_mul_comm, ← pow_add, transform_gen _ _ _ (pure_mul hf hg),
        transform_gen _ _ _ hf, transform_gen _ _ _ hg]
      ext w
      simp [pow_add]
      ring

end substitution

namespace MixedNorm

variable (γ δ : SL(2,ℤ))

/-- Slash all coefficients, fixing E₂. -/
def act (N : ℕ) [NeZero N] (γ : SL(2,ℤ)) :=
  transform N (fun z => (denom γ z)⁻¹) E2 (γ • ·)

theorem act_gen (hf : f ∈ pureForm N k) (i : ℕ) :
    act N γ (E2^i * f) = E2^i * (f ∣[(k:ℤ)] γ) := by
  rw [act, transform_gen _ _ _ hf]
  ext z
  simp [SL_slash_apply, mul_comm]

theorem act_mem (hf : f ∈ mixed N d) : act N γ f ∈ mixed N d := by
  induction hf using mixed_induction with
  | add _ _ _ _ r s => rw [map_add]; exact Submodule.add_mem _ r s
  | gen _ _ h _ hf =>
    rw [act_gen γ hf]
    exact mixed_gen (pure_slash hf γ) h

theorem act_fixed (h : γ ∈ Γ(N)) (hf : f ∈ mixed N d) :
    act N γ f = f := by
  induction hf using mixed_induction with
  | add _ _ _ _ r s => simp [r, s]
  | gen _ _ _ _ hf => rw [act_gen γ hf, pure_slash_eq hf h]

theorem act_comp (hf : f ∈ mixed N d) :
    act N (γ * δ) f = act N δ (act N γ f) := by
  induction hf using mixed_induction with
  | add _ _ _ _ r s => simp [r, s]
  | gen _ _ _ _ hf =>
    rw [act_gen _ hf, act_gen _ hf, act_gen _ (pure_slash hf γ), SlashAction.slash_mul]

theorem act_mul (hf : f ∈ mixed N k) (hg : g ∈ mixed N l) :
    act N γ (f*g) = act N γ f * act N γ g := transform_mul _ _ _ hf hg

theorem act_ne (hf : f ∈ mixed N d) (hne : f ≠ 0) : act N γ f ≠ 0 := by
  intro he
  apply hne
  rw [← act_fixed 1 (Γ(N).one_mem) hf, ← mul_inv_cancel γ, act_comp _ _ hf, he, map_zero]

theorem qmCoeff_act (hf : f ∈ mixed N d) (k i : ℕ) :
    qmCoeff N k i (act N γ f) = (qmCoeff N k i f) ∣[(k:ℤ)] γ := by
  induction hf using mixed_induction with
  | add _ _ _ _ r s => simp [r, s, SlashAction.add_slash]
  | gen _ _ _ _ hf =>
    rw [act_gen _ hf, (pure_cov hf).qmCoeff_eq,
      (pure_cov (pure_slash hf γ)).qmCoeff_eq]
    split
    · rename_i h; rw [h.1]
    · rw [SlashAction.zero_slash]

theorem descent (hf : f ∈ mixed N d) (h : ∀ γ, act N γ f = f) :
    f ∈ mixed 1 d := by
  rw [← qmCoeff_sum hf]
  apply Submodule.sum_mem
  intro p hp
  have m := qmCoeff_mem hf p.1 p.2
  exact mixed_gen (pure_mk (fun δ _ => by rw [← qmCoeff_act δ hf, h])
    (pure_holo m) (pure_bdd m)) (mem_indices.mp hp)

attribute [local instance] Gamma_normal

theorem act_congr (h : (γ : SL(2,ℤ) ⧸ Γ(N)) = δ) (hf : f ∈ mixed N d) :
    act N γ f = act N δ f := by
  rw [QuotientGroup.eq_iff_div_mem] at h
  rw [← div_mul_cancel γ δ, act_comp _ _ hf, act_fixed _ h hf]

theorem mixed_mul_ne (hf : f ∈ mixed N k) (hg : g ∈ mixed N l)
    (hf' : f ≠ 0) (hg' : g ≠ 0) : f*g ≠ 0 := by
  let F : widthAlgebra N := ⟨f, mixed_width hf⟩
  let G : widthAlgebra N := ⟨g, mixed_width hg⟩
  intro h
  exact mul_ne_zero (show F ≠ 0 from fun e => hf' (congrArg Subtype.val e))
    (show G ≠ 0 from fun e => hg' (congrArg Subtype.val e)) (Subtype.ext h)

theorem aux_prod (hf : f ∈ mixed N d) (hne : f ≠ 0)
    (s : Finset (SL(2,ℤ) ⧸ Γ(N))) :
    let y := ∏ q ∈ s, act N q.out f
    y ∈ mixed N (s.card * d) ∧ y ≠ 0 ∧
      ∀ γ, act N γ y = ∏ q ∈ s, act N (q.out * γ) f := by
  classical
  dsimp only
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
    exact ⟨mixed_one, one_ne_zero, fun γ => transform_one ..⟩
  | @insert q s hq ih =>
    obtain ⟨a,b,c⟩ := ih
    have a' := act_mem q.out hf
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, add_comm _ 1,
      add_mul, one_mul]
    refine ⟨mixed_mul a' a, mixed_mul_ne a' a (act_ne _ hf hne) b, fun γ => ?_⟩
    rw [Finset.prod_insert hq, act_mul _ a' a, c, ← act_comp _ _ hf]

/-- Mixed forms admit level-one multiples. -/
theorem norm_mixed (hf : f ∈ mixed N d) (hne : f ≠ 0) :
    ∃ g, Width N g ∧ f*g ≠ 0 ∧
      f*g ∈ mixed 1 (Nat.card (SL(2,ℤ) ⧸ Γ(N)) * d) := by
  classical
  let := Fintype.ofFinite (SL(2,ℤ) ⧸ Γ(N))
  let X : SL(2,ℤ) ⧸ Γ(N) := 1
  have out (q : SL(2,ℤ) ⧸ Γ(N)) : (q.out : SL(2,ℤ) ⧸ Γ(N)) = q :=
    Quotient.out_eq q
  have e := Finset.mul_prod_erase Finset.univ (fun q => act N q.out f) (Finset.mem_univ X)
  have a : act N X.out f = f := (act_congr _ 1 (out X) hf).trans
    (act_fixed _ (Γ(N).one_mem) hf)
  rw [a] at e
  refine ⟨_, mixed_width (aux_prod hf hne (Finset.univ.erase X)).1, ?_⟩
  rw [e, Nat.card_eq_fintype_card, ← Finset.card_univ]
  obtain ⟨m,n,t⟩ := aux_prod hf hne Finset.univ
  refine ⟨n, descent m (fun γ => ?_)⟩
  rw [t]
  refine Fintype.prod_equiv (Equiv.mulRight (γ : SL(2,ℤ) ⧸ Γ(N))) _ _
    (fun q => act_congr _ _ ?_ hf)
  rw [out, QuotientGroup.mk_mul, out]
  rfl

end MixedNorm

theorem mixed_sturm (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ (d : ℕ) f, f ∈ mixed N d →
      (∀ i : ℕ, i ≤ C * (d+1)^8 → Q (i/N) f = 0) → f = 0 := by
  let r := Nat.card (SL(2,ℤ) ⧸ Γ(N))
  obtain ⟨C,t⟩ := mixed_sturm_one
  refine ⟨C * (r+1)^8 * N, fun d f hf h => ?_⟩
  by_contra hne
  obtain ⟨g,hg,ne,m⟩ := MixedNorm.norm_mixed hf hne
  apply ne
  apply t (r*d) _ m
  intro i hi
  have bound : i*N ≤ C * (r+1)^8 * N * (d+1)^8 := by
    have a : r*d+1 ≤ (r+1)*(d+1) := by rw [add_mul, mul_add]; omega
    exact (Nat.mul_le_mul_right N (hi.trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a 8)))).trans (by apply le_of_eq; ring)
  rw [show (i:ℚ) = (↑(i*N : ℕ) / (N:ℚ)) from by simp [NeZero.ne N],
    (mixed_width hf).Q_mul hg]
  exact Finset.sum_eq_zero fun p hp => by
    rw [Finset.mem_antidiagonal] at hp
    rw [h p.1 (by omega), zero_mul]

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
