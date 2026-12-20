/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Field
public import OAI.NumberTheory.RankCircuits.Archive.Actor
public import OAI.NumberTheory.RankCircuits.Leaf.Platform
public import OAI.NumberTheory.RankCircuits.Archive.Frequency

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square


/-- Acting lanes with dummy EPR spectator. -/
abbrev Active (E : EC.Env) := Actor E ×ᵢ Leaf.EPR E

/-- Facade coordinate for the archimedean swap. -/
abbrev Facade (E : EC.Env) := (field E).arch

def radixCopies := hnfloor (Cloud 649999989)
def scratchCopies := hnfloor (Cloud 649999996)
@[trop_unfold] abbrev addrBits := SlackN 649999997
def addrPow : ℕˢ := 2 ^ addrBits

def extraCopies (E : EC.Env) :=
  hnceil ((addrPow : ℝˢ) / (hcard (Active E) * (hcard (Facade E) : ℝˢ)))

abbrev Radix := HFin radixCopies
abbrev Scratch := HFin scratchCopies
abbrev Extra (E : EC.Env) := HFin (extraCopies E)

/-- Packed lanes for Lane. -/
abbrev Pack (E : EC.Env) := (Facade E ×ᵢ (Extra E ×ᵢ Scratch)) ×ᵢ Radix

/-- Paving address, padded to almost a power of two. -/
abbrev Addr (E : EC.Env) := Active E ×ᵢ (Facade E ×ᵢ Extra E)

variable (E : EC.Env)

theorem card_prod (A B : Obj) :
    (hcard (A ×ᵢ B) : ℝˢ) = hcard A * (hcard B : ℝˢ) := by
  standardize; simp [Nat.card_prod]

theorem active_card :
    1 ≤ (hcard (Active E) : ℝˢ) ∧ (hcard (Active E) : ℝˢ) ≤ Cloud 680000000 := by
  rw [Active,card_prod,show (hcard (Leaf.EPR E) : ℝˢ) = 1 by standardize; simp, mul_one]
  exact actor_card E

instance arch_nonempty (k : NF) : Nonempty k.arch := by
  standardize; unfold Arch; infer_instance

theorem arch_card :
    1 ≤ (hcard (field E).arch : ℝˢ) ∧ (hcard (field E).arch : ℝˢ) ≤ Cloud 680000000 := by
  apply Ramp.card_limits_step
  unfold Ramp.info
  rw [show (hcard (field E).arch : ℝˢ) = (field E).dg by
    standardize; simp [Arch,NumberField.Embeddings.card,Nat.card_eq_fintype_card]]
  trop

instance : Testable (field E).arch := by
  rw [testable_iff_card]; trop [arch_card E]

private theorem natFloor (x : ℝˢ) (p : 0 ≤ x) :
    x-1 < hnfloor x ∧ (hnfloor x : ℝˢ) ≤ x := by
  standardize with p
  exact ⟨Nat.sub_one_lt_floor _, Nat.floor_le p⟩

@[trop_trigger hnatCast]
theorem radixCopies_bounds :
    Cloud 649999989 - 1 < radixCopies ∧ (radixCopies : ℝˢ) ≤ Cloud 649999989 :=
  natFloor _ (by trop)

@[trop_trigger hnatCast]
theorem scratchCopies_bounds :
    Cloud 649999996 - 1 < scratchCopies ∧ (scratchCopies : ℝˢ) ≤ Cloud 649999996 :=
  natFloor _ (by trop)

@[trop_trigger hnatCast]
theorem addrPow_bounds :
    Cloud 649999998 ≤ (addrPow : ℝˢ) ∧ (addrPow : ℝˢ) ≤ Cloud 649999997 := by
  have h : (addrPow : ℝˢ) = hexp ((addrBits : ℝˢ)*hlog 2) := by
    unfold addrPow
    standardize; push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have m {x y : ℝˢ} (p : x ≤ y) : hexp x ≤ hexp y := by standardize with p; gcongr
  rw [h]; constructor <;> apply m
  · trop [hlog_two]
  · rw [SlackN_cast]
    exact mul_le_of_le_one_right (by trop) hlog_two.2

theorem addrExact :
    (addrPow : ℝˢ) ≤ (hcard (Addr E) : ℝˢ) ∧
    (hcard (Addr E) : ℝˢ) ≤ addrPow + hcard (Active E)*(hcard (Facade E) : ℝˢ) := by
  rw [Addr,card_prod,card_prod (Facade E),←mul_assoc,hcard_hFin]
  have p := active_card E; have q := arch_card E; have f := addrPow_bounds
  suffices ∀ x y : ℝˢ, 0 ≤ x → 0 < y →
      x ≤ y * hnceil (x/y) ∧ y * hnceil (x/y) ≤ x+y
    from this (addrPow : ℝˢ) _ (by trop) (by trop)
  standardize
  intro x y p q
  exact ⟨(div_le_iff₀' q).mp (Nat.le_ceil _), (le_div_iff₀' q).mp (by
    rw [add_div, div_self q.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le)⟩

@[trop_trigger hnatCast] theorem extraCopies_bounds :
    0 < (extraCopies E : ℝˢ) ∧ (extraCopies E : ℝˢ) ≤ Cloud 649999996 := by
  have e := addrExact E
  rw [Addr,card_prod,card_prod (Facade E),hcard_hFin] at e
  trop [active_card E,arch_card E]

private theorem fin_ne {n : ℕˢ} (h : 0 < (n : ℝˢ)) : Nonempty (HFin n) := by
  standardize with h
  exact Fin.pos_iff_nonempty.mp (by exact_mod_cast h)

private theorem fin_test {n : ℕˢ} (h : (n : ℝˢ) ≼ₐ[horizonH] 1) :
    Testable (HFin n) := by rwa [testable_iff_card,hcard_hFin]

instance : Nonempty Radix := fin_ne (by trop)
instance : Nonempty Scratch := fin_ne (by trop)
instance : Nonempty (Extra E) := fin_ne (by trop)
instance : Testable Radix := fin_test (by trop)
instance : Testable Scratch := fin_test (by trop)
instance : Testable (Extra E) := fin_test (by trop)

set_option synthInstance.maxSize 4096 in
example : Testable (Active E ×ᵢ Pack E) := inferInstance

theorem pack_card :
    0 < (hcard (Pack E) : ℝˢ) ∧ (hcard (Pack E) : ℝˢ) ≤ Cloud 649999988 := by
  rw [Pack,card_prod,card_prod,card_prod,hcard_hFin,hcard_hFin,hcard_hFin]
  trop [arch_card E]

end OAI.NumberTheory.RankCircuits.Igneous
