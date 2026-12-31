module

public import OAI.NumberTheory.Langlands.Separation.PermSeed
public import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermAPI
public import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermAPI
public import OAI.NumberTheory.Langlands.Recording.Ease
import OAI.NumberTheory.Langlands.Recording.SP.Budget
import OAI.NumberTheory.Langlands.Recording.SP.Round
import OAI.NumberTheory.Langlands.Recording.SP.Voltage
import OAI.NumberTheory.Langlands.Recording.SP.Exchange
import OAI.NumberTheory.Langlands.Recording.SP.Selector
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Sparse selector correction: threading parameters
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP

open scoped BigOperators
universe u

open Score Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C]
    [LengthComplete C] {X : S → C}

open Separation Filter

omit [DecidableEq I] in
private theorem pay {d δ T : ℝ} (ht : 0 < T) (ht' : 2 * √2 ≤ T * δ)
    (budget : T / √(Fintype.card (I ⊕ I) : ℝ) * d ≤ 1) :
    2 / √(Fintype.card I : ℝ) * d ≤ δ := by
  rw [Fintype.card_sum,Nat.cast_add, ← two_mul,Real.sqrt_mul (by norm_num), ← div_div]
    at budget
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = 2 * √2 * (T / √2 / √(Fintype.card I : ℝ) * d) := by
      simp only [div_eq_mul_inv]
      field_simp
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) budget).trans ht'

private theorem pos_half (b : ℕ) : 0 < half b := by unfold half; positivity

private theorem big (B a : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ H : ℝ, 1 ≤ H ∧ B ≤ H ∧ a/H < y := by
  obtain ⟨H,h⟩ := exists_gt (max (max 1 B) (a/y))
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ hy] at h
  refine ⟨H,h.1.1.le,h.1.2.le,?_⟩
  rw [div_lt_iff₀ (zero_lt_one.trans h.1.1), mul_comm]
  exact h.2

variable [HasEase.{u}]

private theorem at_size [Nonempty I] [QLinear C]
    {b A : ℕ} (hb : 2 ≤ b) (ha : 0 < A) (hab : A ≤ b)
    (hi : Fintype.card I = half b) (hs : Fintype.card S = 2 ^ (b * half b))
    {κ δ ρ T B : ℝ} (hk : 0 < κ) (hd : 0 ≤ δ)
    (ht : 1 ≤ T) (ht' : 2 * √2 ≤ T * δ)
    (seed : PermSeedAt C κ (κ/20) A B (b * half b))
    (full : Transfer.{u} (κ/2) ((2*(16*A)+1)*δ))
    (swap : Transfer.{u} δ ρ) :
    Voltage C (I ⊕ I) S b (T⁻¹ * (2 * (√B + 1))) (T⁻¹ * ρ) := by
  have hb' : 0 < b := by omega
  have hk' : 0 < κ / 20 := by positivity
  have t : 0 < T := by positivity
  let k := half b / (16*A)
  have small : 16*A*k ≤ half b := Nat.mul_div_le ..
  have layer : k ≤ Fintype.card I := hi.symm ▸ Nat.div_le_self ..
  have large : (Fintype.card I : ℝ) ≤ 16*A*(k+1) := by
    rw [hi,mul_comm]
    exact_mod_cast le_of_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 16*A)).mp (Nat.lt_succ_self k))
  obtain ⟨p,hp⟩ := pack hb hi hs
  obtain ⟨E,he,F,hf,c,⟨x,hx,w⟩,near⟩ := palette p hi hs seed hk'.le hb' hab small
  obtain ⟨G,fs,hg,c',d⟩ := round p hf hk' (by positivity : 0 < 1 / √(b : ℝ))
  let L := T / √(Fintype.card (I ⊕ I) : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  let l := (univ : Finset (I × I)).toList
  let g U := sweep p L G U l
  have r U : (g U).InRange (-1) 1 := range_sweep p hl hg U l
  have wk (U : Finset I) (hu : U.card = k) :
      (2*(16*A)+1)*δ ≤ (g U).raWidth (edge p univ) := by
    have shift : F.nd1 (g U) ≤ 5 * (κ / 20) :=
      (nd1_le_nd2 hf.l2 (r U).l2).trans (d (near U hu) hl l)
    apply packed_width full hp (r U) hx
    have e := abs_width_sub_le_d1 hf.l2 (r U).l2 zero_le_one hx
    linarith only [(abs_le.mp e).2, shift, w]
  obtain ⟨U,w'⟩ := selector p layer hd large g (fun U => (r U).l2)
    (fun U => pay t ht' (budget hl hg p U l)) wk
  refine voltage_scale he ht (r U) (finite_sweep p U fs l) (invol_exchange p U) ?_ ?_
    (width_exchange p U swap (r U) w')
  · exact loss_exchange p U hl fun i hi j => loss_sweep p hl U G l i hi j (by simp [l])
  · apply le_trans (cost_exchange p U (r U).l2)
    rw [mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left
      ((cost_sweep p hl hg U l).trans (c'.trans (add_le_add_left c _))) (by positivity)

variable [PermSeedAPI.{u}] [HasRaCompare.{u}]

private theorem voltages (p : ClassPred.{u}) (hp : UniformWeak p) :
    ∃ B, ∃ ε > 0, ∀ᶠ b in atTop,
      ∀ (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
        p C → Voltage C (Places b) (Sectors b) b B ε := by
  obtain ⟨κ,hk,h⟩ := PermSeedAPI.from_weak p hp
  obtain ⟨A,ha,B,_,seed⟩ := h (κ/20) (by positivity)
  obtain ⟨σ,hs,full⟩ := transfer.{u} (by positivity : 0 < κ/2)
  let δ := σ / (2*(16*A)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hr,swap⟩ := transfer.{u} hd
  let T := max 1 (2 * √2 / δ)
  have ht : 1 ≤ T := le_max_left ..
  have ht' : 2 * √2 ≤ T * δ := (div_le_iff₀ hd).mp (le_max_right ..)
  have grow : Tendsto (fun b => b * half b) atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_mul_of_pos_right _ (pos_half b)) tendsto_id
  refine ⟨T⁻¹ * (2 * (√B + 1)), T⁻¹ * ρ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop A,grow.eventually seed] with b hb hab ready
  intro C _ _ _ _ pc
  have : NeZero (half b) := ⟨(pos_half b).ne'⟩
  refine at_size hb ha hab (Fintype.card_fin _) (by simp [Sectors]) hk hd.le ht ht' (ready C pc) ?_ swap
  unfold δ
  rw [mul_div_cancel₀ _ (by positivity)]
  exact full

theorem readPerm : HasReadPerm.{u} where
  get p hp := by
    obtain ⟨B,ε,he,v⟩ := voltages p hp
    obtain ⟨H,hh,hb,h⟩ := big B 3 he
    refine ⟨H,hh,?_⟩
    filter_upwards [v] with b vb
    intro C _ _ _ _ pc
    have : NeZero (half b) := ⟨(pos_half b).ne'⟩
    exact (vb C pc).readPerm (by positivity) h hb fun F hf => hf.nd2_zero_le zero_le_one

theorem dotPerm : HasDotPerm.{u} where
  get := by
    obtain ⟨B,ε,he,v⟩ := voltages.{u} _ PermSeedAPI.separating
    obtain ⟨δ,hd,T⟩ := transfer.{u} he
    obtain ⟨H,hh,hb,h⟩ := big B 1 (by positivity : 0 < δ/2)
    refine ⟨H,hh,?_⟩
    filter_upwards [eventually_gt_atTop 0,v] with b h0 vb
    intro C _ _ _ _ pc
    have : NeZero (half b) := ⟨(pos_half b).ne'⟩
    exact (vb C pc).dotPerm h0 (by rw [Fintype.card_sum,Fintype.card_fin,pow_succ,mul_two]; rfl) hd.le T h.le hb

end OAI.NumberTheory.Langlands.Recording.SP
