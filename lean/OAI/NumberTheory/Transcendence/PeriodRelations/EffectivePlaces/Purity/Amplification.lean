module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.ProfileTest

/-!
# Amplify the peak estimate

Vary tensor exponent and field power.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

open Filter

attribute [local instance] FrobeniusProfile.finite

variable {k : Type} [Field k]
variable (H : Coh.{u} k ℂ) [FrobeniusProfile H]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [FFAlg k]
variable {X Y : SchFT k} {d n : ℕ} {i : ℤ}

variable [IsAlgClosed k] [FixedPointThm.{u}] [Excise H] [Geometry]

lemma weak_bound [IsProjective X.π] (hx : Face X d) (hd : 2 ≤ d) :
    ∀ᶠ n in highly, ∀ i z, eAtom z ≤ pc i (view H p X n) → ‖z‖ ≤ (p^n : ℕ) := by
  have hh (b : ℕ) : ∀ᶠ n in highly, Even b →
      ∃ P Y m, IsProj b P ∧ Test (p^n) (d+d+b) m
        (view H p X n * view H p X n * P) Y := by
    rw [eventually_imp_distrib_left]
    intro hb
    have hxx := hx.prod hx
    have hp := face_plane k b
    have := hxx.sp.2
    have := (hxx.prod hp).sp.2
    filter_upwards [view_mul H p hx.sp hx.sp,view_mul H p hxx.sp hp.sp,
      plane_view H p b,
      test H p (hxx.prod hp) (by omega) (Even.add ⟨d,rfl⟩ hb)]
      with n e f g t
    obtain ⟨m,Y,t⟩ := t
    rw [f,e] at t
    exact ⟨_,Y,m,g,t⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic (d+d))).mpr (fun b _ => hh b),
    view_firm H p hx] with n t g i z hz
  exact peak_bound (qpos p n) g.symm (spectrum_nonneg _ _ _)
    (fun _ h => spectrum_zero _ _ _ (FrobeniusProfile.neg X h)) t hz

lemma boost [IsProjective X.π] (hx : Face X d) (m : ℕ) :
    ∀ᶠ n in highly, ∀ i z, eAtom z ≤ pc i (view H p X n) →
      ‖z‖ ^ 2 ^ m ≤ (p^n : ℕ) := by
  induction m generalizing X d with
  | zero =>
    have hy := face_plane k 2
    have := (hx.prod hy).sp.2
    filter_upwards [view_mul H p hx.sp hy.sp, plane_view H p 2,
      weak_bound H p (hx.prod hy) (by omega)] with n prod pl h i z hz
    rw [pow_zero,pow_one]
    apply h (i+0)
    rw [prod]
    apply le_trans _ (coeff_summand_le (spectrum_nonneg _ _ _) (spectrum_nonneg _ _ _) i 0)
    rwa [pl, ite_eq_left (by decide),mul_one]
  | succ m ih =>
    have := (hx.prod hx).sp.2
    filter_upwards [view_mul H p hx.sp hx.sp, ih (hx.prod hx)]
      with n prod h i z hz
    rw [pow_succ', pow_mul, pow_two, ← norm_mul]
    apply h (i+i)
    rw [prod,map_mul]
    exact (mul_le_mul hz hz (eAtom_nonneg _) (spectrum_nonneg _ _ _ _)).trans
      (coeff_summand_le (spectrum_nonneg _ _ _) (spectrum_nonneg _ _ _) _ _)

omit [FixedPointThm] [Geometry] in
private lemma limit_pow {z : ℂ} {q : ℕ} (h : ∀ m : ℕ, ‖z‖ ^ 2 ^ m ≤ q) :
    ‖z‖ ≤ 1 := by
  by_contra! g
  obtain ⟨m,e⟩ := pow_unbounded_of_one_lt (q : ℝ) g
  exact e.not_ge ((pow_le_pow_right₀ g.le (Nat.lt_two_pow_self.le)).trans (h m))

theorem circle [IsProjective X.π] (hx : Face X d) {f : End X}
    (hf : IsFrob p n f) (hn : 0 < n)
    {z : ℂ} (hz : eAtom z ≤ pc i (profile H (p^n) f)) : ‖z‖ = 1 := by
  have h (m : ℕ) : ‖z‖ ^ 2 ^ m ≤ (p^n : ℕ) ∧ ‖z⁻¹‖ ^ 2 ^ m ≤ (p^n : ℕ) ∧ z ≠ 0 := by
    obtain ⟨k,hk,powk,firm,b⟩ := (highly_pos.and ((hf.high_pow hn).and
      ((highly_mul hn).eventually ((view_firm H p hx).and (boost H p hx m))))).exists
    have e : eAtom (z^k) ≤ pc i (view H p X (n*k)) := by
      rw [view,pow_mul,powk,spectrum_pow H (qpos p n),← powAtoms_eAtom]
      exact powAtoms_mono k hz
    have bd {j} {a : ℂ} (ea : eAtom (a^k) ≤ pc j (view H p X (n*k))) :
        ‖a‖ ^ 2 ^ m ≤ (p^n : ℕ) := by
      have t := b _ _ ea
      rw [norm_pow,pow_right_comm,pow_mul,Nat.cast_pow] at t
      exact le_of_pow_le_pow_left₀ hk.ne' (by positivity) t
    refine ⟨bd e, bd (j:=2*d-i) (a:=z⁻¹) ?_, ?_⟩
    · rw [inv_pow,← dual_atom,← firm.symm]
      exact dual_mono e
    · rintro rfl
      have := (eAtom_le (spectrum_nonneg _ _ _ _)).mp e
      rw [zero_pow hk.ne'] at this
      exact this (firm.regular i)
  have hi := limit_pow fun m => (h m).2.1
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr (h 0).2.2)] at hi
  exact (limit_pow fun m => (h m).1).antisymm hi
