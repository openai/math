module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Sep
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Squeeze

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable (j : Shift J) (m : ℕ)

def rat := P.pp * P.uu ^ (-(P.e j : ℤ))

def ratio : P.Lattice := ⨆ k : ℤ, P.rat j ^ k ◉ P.sep j m

lemma ratio_base (k : ℤ) : P.rat j ^ k ◉ P.sep j m ≤ P.ratio j m :=
  le_iSup (fun k : ℤ => P.rat j ^ k ◉ P.sep j m) k

lemma sep_ratio : P.sep j m ≤ P.ratio j m := by
  simpa [shift_one] using P.ratio_base j m 0

lemma on_ratio : P.On (P.X j ^ m) (P.ratio j m) :=
  (P.on_sep j m).mono (P.sep_ratio j m)

lemma shift_iSup {A : Type} (u : P.Fˣ) (L : A → P.Lattice) :
    u ◉ (⨆ i, L i) = ⨆ i, u ◉ L i :=
  scale_iSup (u:P.F) _

lemma ratio_rat (k : ℤ) :
    P.rat j ^ k ◉ P.ratio j m ≤ P.ratio j m := by
  rw [ratio,P.shift_iSup]
  exact iSup_le fun i => by rw [← shift_mul, ← zpow_add]; exact P.ratio_base j m _

lemma ratio_clear :
    P.pp ^ m ◉ P.ratio j m ≤ P.sep j m := by
  rw [ratio,P.shift_iSup]
  refine iSup_le fun i => ?_
  rw [← shift_mul,rat,mul_zpow,← zpow_mul, ← mul_assoc, ← zpow_natCast P.pp m,
    ← zpow_add]
  exact P.pp_uu (P.on_sep j m) (by rw [mul_add,neg_mul,add_neg_cancel_right])


lemma ratio_scale {a : P.F} (ha : a ∈ P.sep j m) :
    a ⊡ P.ratio j m ≤ P.ratio j m := by
  rw [ratio,scale_iSup]
  refine iSup_mono fun k => ?_
  rw [scale_shift]
  exact shift_mono _ (P.sep_scale _ _ ha)

lemma ratio_pad {n} (h : m ≤ n) :
    P.ratio j n ⊔ P.I (P.X j ^ m) = P.ratio j m := by
  apply le_antisymm
  · refine sup_le ?_ (P.on_ratio ..)
    unfold ratio
    exact iSup_mono fun k => shift_mono _ (le_sup_left.trans_eq (P.sep_pad j m h))
  · rw [ratio, ← P.sep_pad j m h]
    exact iSup_le fun k => by rw [shift_sup,P.I_shift]; exact sup_le_sup (P.ratio_base ..) le_rfl

lemma ratio_pp_uu {a b : ℤ} (h : 0 ≤ (P.e j : ℤ)*a + b) :
    (P.pp ^ a * P.uu ^ b) ◉ P.ratio j m ≤ P.ratio j m := by
  rw [show P.pp ^ a * P.uu ^ b = P.rat j ^ a * P.uu ^ ((P.e j:ℤ)*a + b) by
    rw [rat,mul_zpow, ← zpow_mul, mul_assoc, ← zpow_add, neg_mul, neg_add_cancel_left],shift_mul]
  refine le_trans (shift_mono _ ?_) (P.ratio_rat ..)
  rw [← Int.toNat_of_nonneg h,zpow_natCast]
  exact P.uu_le _ _


end OAI.NumberTheory.RankCircuits.WPrism
