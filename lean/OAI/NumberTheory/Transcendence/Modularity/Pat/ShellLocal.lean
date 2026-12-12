module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellBoxed
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Probes
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTestProduct

/-!
# Local dimensions for the shell argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

namespace Pat
open Filter GLq

variable {p q : Primes} {s : ℤ}

def cut (p q : Primes) (s : ℤ) (e : Entry) : Submodule ℂ (e.loc q) :=
  if 2 < p.val then wSpace (e.loc q) (-pick p q s e) else (e.loc q).Fixed (I q)

lemma mem_cut {e : Entry} {v : e.loc q} :
    v ∈ cut p q s e ↔ v ∈ (e.loc q).Fixed (I q) ∧
      (2 < p.val → (e.loc q).ρ (W q) v = (-pick p q s e) • v) := by
  by_cases h : 2 < p.val <;> simp [cut, h, wSpace, add_eq_zero_iff_eq_neg]

lemma cut_le (e : Entry) : cut p q s e ≤ (e.loc q).Fixed (I q) :=
  fun _ h => (mem_cut.mp h).1

lemma clip_true (hs : s^2 = 1) (e : Entry) :
    clipMult p true (.st (q := q) s) e = Module.finrank ℂ (cut p q s e) := by
  rw [clipMult, show sign p true (.st (q := q) s) = if 2 < p.val then s else 0 from by simp [sign],
      show clip true (.st (q := q) s) = Test.triv ℂ (co_I q) from rfl]
  by_cases hp : 2 < p.val
  case neg =>
    rw [ite_eq_right hp, slot_zero, Test.eigen_empty, finrank_top, cut, ite_eq_right hp]
    exact Test.mult_triv _ _
  rw [ite_eq_left hp]
  let E := Test.trivHom (co_I q) (e.loc q)
  rw [(E.submoduleMap _).finrank_eq, ← (Submodule.submoduleOfEquivOfLe (cut_le e)).finrank_eq]
  apply congrArg (fun U : Submodule ℂ ((e.loc q).Fixed (I q)) => Module.finrank ℂ U)
  ext v
  obtain ⟨f, rfl⟩ := E.surjective v
  rw [Submodule.mem_map]
  simp only [LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  change _ ↔ (E f).val ∈ cut p q s e
  rw [Test.mem_Eigen_iff, mem_cut]
  rw [and_iff_right (E f).property, imp_iff_right hp]
  constructor
  · intro h
    have ne : s ≠ 0 := by rintro rfl; simp at hs
    exact h _ ⟨ne, rfl⟩ (0 : Fin 1)
  · rintro h _ ⟨-, rfl⟩ (i : Fin 1)
    obtain rfl : i = 0 := Subsingleton.elim ..
    exact h

lemma clip_false (e : Entry) :
    clipMult p false (.st (q := q) s) e = Module.finrank ℂ ((e.loc q).Fixed (K q)) := by
  rw [clipMult_zero _ _ (by simp [sign])]
  exact Test.mult_triv _ _

variable [Packets] [Theory] [Weighted]
variable {ρ : Res p} (hρ : ρ.Good) (hne : q ≠ p) {e : Entry} (he : e.Residual ρ) (hs : s ^ 2 = 1)
include hρ hne he hs

lemma align {χ} (hst : IsSt (e.loc q) χ) (hu : iner q χ = 1) :
    Close p (χ (πq q)) s ↔ (2 < p.val → χ (πq q) = pick p q s e) := by
  obtain ⟨hp, hp2⟩ := pick_spec hρ hne he hs
  obtain ⟨v, -, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Spherical.i_iff (e.generic q)).mpr (.inr ⟨χ, hst, hu⟩))
  have h := smul_left_injective ℂ nv
    ((Spherical.S_param (e.generic q) (.inr ⟨hst, rfl⟩) v).symm.trans (hp2 v))
  have nq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  have sq : (χ (πq q)) ^ 2 = (pick p q s e)^2 := by
    rw [← h]
    simp [centVal, ← mul_assoc, pow_two, nq]
  refine ⟨fun hx lt => Close.unique_sign lt.ne' hs hx hp sq, fun hy => ?_⟩
  rcases p.prop.two_le.eq_or_lt with eq | lt
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h <;> rw [h]
    · exact hp
    · exact hp.neg.trans ((Close.sign_neg hs).mpr eq.symm).symm
  · rw [hy lt]; exact hp

lemma nonspherical (bad : (e.loc q).Fixed (K q) = ⊥) :
    Module.finrank ℂ (cut p q s e) = (Probe.st s).mult p (e.loc q) := by
  have iff := (Probe.st_hits (q := q) (p := p) s e).symm.trans (Probe.st_hits_iff s e)
  rw [Probe.mult]
  split
  next h =>
    obtain ⟨χ, st, u, cl⟩ := iff.mp h
    have eq : cut p q s e = (e.loc q).Fixed (I q) := by
      refine le_antisymm (cut_le e) fun v hv => mem_cut.mpr ⟨hv, fun lt => ?_⟩
      rw [← (align hρ hne he hs st u).mp cl lt]
      exact Spherical.W_st (e.generic q) st u hv
    rw [eq]
    exact Spherical.i_dim_st (e.generic q) st u
  next h =>
    suffices cut p q s e = ⊥ by rw [this, finrank_bot]
    by_contra hc
    obtain ⟨χ, st, u⟩ :=
      ((Spherical.i_iff (e.generic q)).mp (ne_bot_of_le_ne_bot hc (cut_le e))).resolve_left
        (not_not.mpr bad)
    refine h (iff.mpr ⟨χ, st, u, (align hρ hne he hs st u).mpr fun lt => ?_⟩)
    obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    obtain ⟨hi, hw⟩ := mem_cut.mp hv
    exact neg_injective (smul_left_injective ℂ nv
      ((Spherical.W_st (e.generic q) st u hi).symm.trans (hw lt)))

omit hρ hne he hs

theorem ClipLaws.assemblyStep : ClipLaws where
  ae p e := by
    filter_upwards [e.f.good_cofinite] with q h
    exact Probe.sph_mult h
  st {p q _} hρ hne {e} he {s} hs := by
    dsimp only
    rw [clip_true hs, clip_false]
    by_cases h : (e.loc q).Fixed (K q) = ⊥
    · rw [h, finrank_bot, mul_zero, add_zero]
      exact nonspherical hρ hne he hs h
    · rw [Spherical.k_dim (e.generic q) h, mul_one, Probe.mult,
          ite_eq_right (fun sp => h sp.1), zero_add, cut, sphereCost]
      by_cases hp : 2 < p.val
      · rw [ite_eq_left hp, ite_eq_left hp]
        refine Spherical.w_dim_spherical (e.generic q) h _ ?_
        rw [neg_sq]
        exact (pick_spec hρ hne he hs).2
      · rw [ite_eq_right hp, ite_eq_right hp]
        exact Spherical.i_dim_spherical (e.generic q) h

omit [Theory] [Weighted] in
theorem BoxDimension.assemblyStep [ProductTheory] : BoxDimension where
  eigen _ h e s ae := Test.box_eigen_dim h s co_K e.gl_ai e.hasFactor ae

end Pat
end OAI.NumberTheory.Transcendence.Modularity
