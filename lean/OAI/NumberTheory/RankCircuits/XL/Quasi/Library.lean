module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Spectrum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane PowerSeries CongruenceSubgroup ModularForm
open scoped MatrixGroups Manifold

variable {N : ℕ} [NeZero N] {s : ZMod N}


open Analytic

private lemma make (N : ℕ) [NeZero N] (w : ℕ)
    {s : PowerSeries ℂ} {f : ℍ → ℂ} (hs : Shows 1 s f) (m : Moderate f)
    (h : ∀ (γ : SL(2,ℤ)), γ ∈ Gamma1 N →
      ∀ τ, f (γ • τ) = (denom γ τ)^w * f τ) :
    ∃ F : ModularForm (Gamma1 N) w, ⇑F = f ∧ qExpansion 1 F = s := by
  have slash (γ : SL(2,ℤ)) (e : γ ∈ Gamma1 N) : f ∣[(w:ℤ)] γ = f := by
    ext τ
    rw [SL_slash_apply, h γ e, zpow_neg, zpow_natCast]
    have := denom_ne_zero γ τ
    field_simp
  have le : Γ(N) ≤ Gamma1 N := by intro; simp only [Gamma_mem, Gamma1_mem]; tauto
  obtain ⟨G,g⟩ := mem_hol.mp (m.hol_of_slash hs (NeZero.pos N)
    (fun γ e => slash γ (le e)))
  let F : ModularForm (Gamma1 N) w := {
    toFun := f
    slash_action_eq' := by rintro _ ⟨γ,e,rfl⟩; exact slash γ e
    holo' := hs.holomorphic one_pos
    bdd_at_cusps' := by
      intro c hc
      rw [hs.unique g]
      apply ModularFormClass.bdd_at_cusps
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
  }
  exact ⟨F, rfl, (shows_qExpansion F one_pos (by simp)).series_unique hs one_pos⟩

private def seedFunc (s : ZMod N) : ℍ → ℂ :=
  if s = 0 then 0 else (-(N:ℂ)) • gleam s 0 0

private lemma seed_covary (s : ZMod N) (γ : SL(2,ℤ)) (e : γ ∈ Gamma0 N) (τ : ℍ) :
    seedFunc s (γ • τ) = denom γ τ * seedFunc ((γ 0 0 : ZMod N)*s) τ := by
  by_cases h : s = 0
  · simp [h, seedFunc]
  rw [seedFunc, seedFunc, ite_eq_right h, ite_eq_right (top_ne γ e h), Pi.smul_apply, Pi.smul_apply,
    gleam_zero γ τ e h, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma seed_make (s : ZMod N) :
    ∃ F : ModularForm (Gamma1 N) 1, ⇑F = seedFunc s ∧ ∀ n,
      ∃ z : ℤ, 2*(coeff n (qExpansion 1 F) - if n = 0 then (s.val:ℂ) else 0) = N * (z:ℂ) := by
  by_cases h : s = 0
  · subst s
    exact ⟨0, by simp [seedFunc], fun n => ⟨0, by simp [qExpansion_zero]⟩⟩
  have v (γ : SL(2,ℤ)) (e : γ ∈ Gamma1 N) (τ : ℍ) :
      seedFunc s (γ • τ) = denom γ τ ^ 1 * seedFunc s τ := by
    obtain ⟨a,_,c⟩ := (Gamma1_mem ..).mp e
    rw [seed_covary s γ (Gamma0_mem.mpr c), a, one_mul, pow_one]
  rw [seedFunc, ite_eq_right h] at v ⊢
  obtain ⟨F,e,f⟩ := make N 1 ((shows_gleam h 0 0).smul _)
    ((moderate_gleam h 0 0).smul _) v
  exact ⟨F,e,fun n => f.symm ▸ seed_coeff s n⟩

theorem lantern : Lantern where
  form N _ r s hr hs i := by
    rw [torch_spectrum s r hr, ← Nat.cast_add_one]
    apply AddSubgroup.sum_mem (qExpansionAddHom (Γ := Gamma1 (N^2))
      one_pos (by simp) ((i+1:ℕ):ℤ)).range
    intro b _
    refine Exists.imp (fun F ⟨_,e⟩ => e) (make _ _
      (((shows_gleam hs b i).sub (shows_gleam hs 0 i)).smul (wick r b))
      (((moderate_gleam hs b i).sub (moderate_gleam hs 0 i)).smul _)
      (fun γ e τ => ?_))
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [gleam_diff γ τ e hs b i, mul_left_comm]
  seed N _ := by
    choose H f g using seed_make (N:=N)
    refine ⟨H, fun s γ e => ?_, g⟩
    rw [f, f]
    funext τ
    rw [SL_slash_apply, seed_covary s γ e, zpow_neg, zpow_one]
    have := denom_ne_zero γ τ
    field_simp

end OAI.NumberTheory.RankCircuits.XL.Quasi
