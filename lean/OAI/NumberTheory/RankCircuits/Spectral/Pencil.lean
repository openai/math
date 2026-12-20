module

public import OAI.NumberTheory.RankCircuits.EC.RR
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Module

/-- Basepoint-free pair of sections of degree two. -/
structure Pencil (T : Theta) where
  label : Z
  den : Z → ℂ
  num : Z → ℂ
  den_sec : T.Sec 2 label den
  num_sec : T.Sec 2 label num
  cover : ∀ x, den x ≠ 0 ∨ num x ≠ 0

namespace Pencil

variable {T : Theta} (p : Pencil T)

def flip : Pencil T where
  label := -p.label
  den x := p.den (-x)
  num x := p.num (-x)
  den_sec := p.den_sec.flip
  num_sec := p.num_sec.flip
  cover x := p.cover (-x)

/-- Read ratio on a point. Only used where `den` is nonzero. -/
def val (x : Pt) := p.num x.up / p.den x.up

theorem val_pr (x : Z) : p.val (pr x) = p.num x / p.den x := by
  rw [val, p.num_sec.per.congr (pr_up (pr x)), p.den_sec.per.congr (pr_up (pr x))]
  exact mul_div_mul_left _ _ (zpow_ne_zero _ (mult_ne _ _))

theorem span : T.space 2 p.label = Submodule.span ℂ {p.den, p.num} := by
  let V := T.space 2 p.label
  let d : V := ⟨p.den, p.den_sec⟩
  let n : V := ⟨p.num, p.num_sec⟩
  let L : (ℂ × ℂ) →ₗ[ℂ] V :=
    (LinearMap.toSpanSingleton ℂ V d).coprod (LinearMap.toSpanSingleton ℂ V n)
  have dim : finrank ℂ (ℂ × ℂ) = finrank ℂ V := by
    have : (finrank ℂ V : ℤ) = 2 := T.rr _ (by decide)
    simpa using show 2 = finrank ℂ V by omega
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ h
    have e x : a * p.den x + b * p.num x = 0 :=
      congrArg (fun v : V => v.val x) h
    apply Prod.ext
    · obtain ⟨x, hx⟩ := p.num_sec.exists_zero (by decide)
      simpa [hx, (p.cover x).resolve_right (not_not.mpr hx)] using e x
    · obtain ⟨x, hx⟩ := p.den_sec.exists_zero (by decide)
      simpa [hx, (p.cover x).resolve_left (not_not.mpr hx)] using e x
  apply le_antisymm
  · intro v hv
    obtain ⟨⟨a,b⟩, e⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj ⟨v, hv⟩
    exact Submodule.mem_span_pair.mpr ⟨a, b, congrArg Subtype.val e⟩
  · exact Submodule.span_le.mpr (Set.pair_subset p.den_sec p.num_sec)

theorem mul_space {d : ℤ} {z : Z} (hd : 2 ≤ d) (hne : d = 2 → pr z ≠ pr p.label) :
    T.space 2 p.label * T.space d z = T.space (2+d) (p.label+z) := by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ ha _ hb => Theta.Sec.mul ha hb
  · intro f hf
    obtain ⟨a,b,ha,hb,e⟩ :=
      Theta.pencil_trick p.den_sec p.num_sec p.cover (by decide) hd hne hf
    rw [show f = p.den * a + p.num * b from funext e]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul p.den_sec ha)
      (Submodule.mul_mem_mul p.num_sec hb)

/-- High power, with one different label. -/
theorem pow_space (q : Pencil T) (hne : pr q.label ≠ pr p.label) (k : ℕ) :
    T.space 2 p.label ^ k * T.space 2 q.label =
      T.space (2*k + 2) (k • p.label + q.label) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, p.mul_space (by omega)]
    · rw [show 2 * (k+1 : ℕ) + 2 = (2 + (2*k + 2) : ℤ) by omega,
        succ_nsmul', add_assoc]
    · intro h
      have : k = 0 := by omega
      subst k; simpa

end Pencil

variable {T : Theta}

theorem space_zero : T.space 0 0 = 1 := by
  apply le_antisymm
  · intro f hf
    exact Submodule.mem_one.mpr ⟨f 0, funext fun x => Theta.Sec.constant hf 0 x⟩
  · intro _ h
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp h
    exact T.sec_const a

theorem Pencil.pairs (p q : Pencil T) (hne : pr q.label ≠ pr p.label) (k : ℕ) :
    (T.space 2 p.label * T.space 2 q.label) ^ k =
      T.space (4*k) (k • (p.label + q.label)) := by
  induction k with
  | zero => simp [space_zero]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      rw [Nat.zero_add, pow_one, p.mul_space le_rfl (fun _ => hne),
          Nat.cast_one, one_smul, mul_one]; rfl
    rw [pow_succ', ih, mul_assoc, q.mul_space (by omega) (by omega),
      p.mul_space (by omega) (by omega),
      show 4 * (k+1 : ℕ) = (2 + (2 + 4*k) : ℤ) by omega,
      succ_nsmul', add_assoc]

open Filter

/-- Find a section nonzero on a prescribed finite sample. -/
theorem exists_nonzero (T : Theta) {d : ℤ} (hd : 2 ≤ d) (z : Z)
    {I : Type*} [Finite I] (x : I → Z) :
    ∃ f, T.Sec d z f ∧ ∀ i, f (x i) ≠ 0 := by
  have h₁ : ∀ᶠ a in generic, ∀ i, T.psi a (x i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [generic_ne (-pr (x i))] with a ha
    rw [Ne, T.psi_eq_zero, add_comm, eq_neg_iff_add_eq_zero.symm]
    exact ha
  obtain ⟨a,ha⟩ := h₁.exists
  let k := (d-2).toNat
  let y := z - k • a
  have h₂ : ∀ᶠ b in generic, ∀ i, T.psi (y-b) (x i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [generic_ne (pr (x i) + pr y)] with b hb
    rw [Ne, T.psi_eq_zero, map_sub, ← add_sub_assoc, sub_eq_zero]
    exact Ne.symm hb
  obtain ⟨b,hb,hc⟩ := (h₁.and h₂).exists
  refine ⟨_, (((T.sec_psi a).pow k).mul ((T.sec_psi b).mul (T.sec_psi (y-b)))).adjust
    (by dsimp [k]; omega) (by dsimp [y]; abel), fun i => ?_⟩
  exact mul_ne_zero (pow_ne_zero _ (ha i)) (mul_ne_zero (hb i) (hc i))

end OAI.NumberTheory.RankCircuits.Spectral
