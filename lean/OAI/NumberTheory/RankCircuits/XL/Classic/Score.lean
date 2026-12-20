module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tone

/-! Scores, recording and unit width. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

variable {a b : ℕ → ℂ} {N : ℕ}

namespace Score
variable {f g : ℍ → ℂ}

theorem unique_form (hf : Score f a) (hg : Score g a) : f = g :=
  funext fun z => (hf z).unique (hg z)

theorem zero : Score 0 0 := by
  intro z
  simp

theorem add (hf : Score f a) (hg : Score g b) : Score (f+g) (a+b) := by
  intro z
  simp only [Pi.add_apply, add_mul]
  exact (hf z).add (hg z)

theorem sub (hf : Score f a) (hg : Score g b) : Score (f-g) (a-b) := by
  intro z
  simp only [Pi.sub_apply, sub_mul]
  exact (hf z).sub (hg z)

theorem smul (hf : Score f a) (c : ℂ) : Score (c • f) (c • a) := by
  intro z
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (hf z).mul_left c

theorem sum {ι : Type*} {f : ι → ℍ → ℂ} {a : ι → ℕ → ℂ}
    (h : ∀ i, Score (f i) (a i)) (s : Finset ι) :
    Score (∑ i ∈ s, f i) (∑ i ∈ s, a i) :=
  by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact add (h i) ih

open scoped Real

theorem shift (hf : Score f a) (b : ℚ) :
    Score (f ∣[(2:ℤ)] Umat b) (fun n => a n * Complex.exp (2*π*Complex.I*b)^n) := by
  intro z
  rw [slash_U]
  refine (hf _).congr_fun fun n => ?_
  rw [smul_U, Function.Periodic.qParam, Function.Periodic.qParam]
  simp only [Complex.ofReal_one, div_one]
  rw [mul_assoc, mul_comm (Complex.exp _ ^ n), ← mul_pow, mul_add, Complex.exp_add]

theorem gamma1 (hf : Score f a) (hi : InvAt 2 Γ(N) f) : InvAt 2 (Gamma1 N) f := by
  intro γ hγ
  let n := γ.val 0 1
  have hr : red N γ = red N (ModularGroup.T ^ n) := by
    obtain ⟨ha, hd, hc⟩ := (Gamma1_mem ..).mp hγ
    apply Subtype.ext
    ext i j
    rw [red_apply, red_apply, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hd, hc, n]
  rw [hi.congr_red hr, ← slash_qsl, qsl_T_zpow]
  have he : Complex.exp (2*π*Complex.I*n) = 1 := by
    rw [mul_comm _ (n : ℂ), Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  exact unique_form (by simpa [he] using hf.shift n) hf

end Score

namespace Tone

private def playable : Submodule ℂ Tone where
  carrier := {f | ∃ a, Score f.val a}
  zero_mem' := ⟨_, Score.zero⟩
  add_mem' := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
  smul_mem' := by rintro c _ ⟨_, hf⟩; exact ⟨_, hf.smul c⟩

variable {f : Tone}

theorem unique_notes (ha : Score f.val a) :
    (fun n => (qExpansion 1 f.val).coeff n) = a := by
  obtain ⟨N, hN, hi⟩ := f.level
  let mf := f.form (ha.gamma1 hi)
  exact funext fun n => (ModularFormClass.qExpansion_coeff_unique
    (f := mf) one_pos (one_period N) ha n).symm

theorem pitch_exists :
    ∃ p : Tone →ₗ[ℂ] (ℕ → ℂ), ∀ (f : Tone) a, Score f.val a → p f = a := by
  let p (f : Tone) (n : ℕ) := (qExpansion 1 f.val).coeff n
  have score (f : playable) : Score (val f) (p f) := by
    obtain ⟨_, h⟩ := f.property
    unfold p
    rw [unique_notes h]
    exact h
  let l : playable →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f => p f
      map_add' := fun f g => unique_notes ((score f).add (score g))
      map_smul' := fun c f => unique_notes ((score f).smul c) }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend l
  refine ⟨L, fun f a ha => ?_⟩
  have h : f ∈ playable := ⟨a, ha⟩
  exact (DFunLike.congr_fun hL ⟨f,h⟩).trans (unique_notes ha)

/-- Arbitrary linear extension of width-one coefficient reading. -/
def notes : Tone →ₗ[ℂ] (ℕ → ℂ) := pitch_exists.choose

theorem plays (ha : Score f.val a) : f.notes = a := pitch_exists.choose_spec _ _ ha

theorem score (hf : f.At (Gamma1 N)) : Score f.val f.notes := by
  have h : Score f.val (fun n => (qExpansion 1 f.val).coeff n) :=
    hasSum_qExpansion one_pos (by simpa [Period] using period_of_gamma1 hf)
      f.tuned.holo f.tuned.bdd.infty
  rw [plays h]; exact h

theorem notes_eq (hf : f.At (Gamma1 N)) (n : ℕ) :
    f.notes n = (qExpansion 1 f.val).coeff n :=
  congrFun (unique_notes (score hf)).symm n

theorem notes_zero (hf : f.At (Gamma1 N)) : f.notes 0 = lim f := by
  have hp := period_of_gamma1 hf
  unfold Period at hp
  rw [Nat.cast_one] at hp
  rw [notes_eq hf]
  exact qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_zero one_pos hp f.tuned.holo f.tuned.bdd.infty) hp

end Tone

theorem records_iff [NeZero N] :
    Records N a ↔ ∃ f : Tone, f.At (Gamma1 N) ∧ f.notes = a := by
  constructor
  · rintro ⟨g, hs⟩
    let f := Tone.ofGamma g
    exact ⟨f, hs.gamma1 (Tone.at_ofGamma g), Tone.plays hs⟩
  · rintro ⟨f, hi, rfl⟩
    exact ⟨f.form (hi.mono (gamma_le_gamma1 N)), Tone.score hi⟩

def repertoire : Submodule ℂ (ℕ → ℂ) where
  carrier := { a | ∃ f : Tone, Score f.val a }
  zero_mem' := ⟨0, Score.zero⟩
  add_mem' := by rintro _ _ ⟨f,h⟩ ⟨g,k⟩; exact ⟨f+g, h.add k⟩
  smul_mem' := by rintro c _ ⟨f,h⟩; exact ⟨c • f, h.smul c⟩

theorem mem_repertoire : a ∈ repertoire ↔ ∃ N, 0 < N ∧ Records N a := by
  constructor
  · rintro ⟨f, hs⟩
    obtain ⟨N, hN, hi⟩ := f.level
    exact ⟨N, NeZero.pos _, f.form hi, hs⟩
  · rintro ⟨N,hN,g,hs⟩
    let : NeZero N := ⟨hN.ne'⟩
    exact ⟨Tone.ofGamma g, hs⟩

theorem Atlas.weakMod_iff (A : Atlas) :
    A.WeakMod ↔ ∃ B, (fun n => (A.cut B n : ℂ)) ∈ repertoire :=
  exists_congr fun _ => mem_repertoire.symm

end OAI.NumberTheory.RankCircuits.XL.Classic
