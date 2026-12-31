module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Space
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.TwiceAPI
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Mesh scales and dyadic divisibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

namespace Regime

variable {ι : Type} [Fintype ι] (q : Regime ι)

def L := pot q.s 0.245
def eps := (pot q.s 0.27)⁻¹
lemma Lpos : 0 < q.L := pot_pos ..
lemma epos : 0 < q.eps := inv_pos.mpr (pot_pos ..)

def cellIndex : Fin q.m.trunc := ⟨⌈q.s⌉₊, by
  have h : (⌈q.s⌉₊ : ℝ) < q.m.trunc :=
    (Nat.ceil_lt_add_one q.spos.le).trans_le
      (le_trans (by growth [q.big]) q.budget.avail)
  exact_mod_cast h⟩

abbrev token : q.m.Spare := (q.cellIndex,q.cellIndex)
abbrev aux : Cell := q.m.cell q.token

/-- Mesh ratio. -/
def d := (2 : ℝ) ^ ⌈q.s⌉₊

lemma dpos : 0 < q.d := by unfold d; positivity

lemma log_d : log q.d = ⌈q.s⌉₊ * log 2 := log_pow ..

lemma dlo : q.s/3 ≤ log q.d := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  rw [q.log_d]
  nlinarith [Nat.le_ceil q.s,q.spos]

lemma dhi : log q.d ≤ q.s + 1 := by
  rw [q.log_d]
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) h).trans (Nat.ceil_lt_add_one q.spos.le).le

lemma d_grid : 1 ≤ q.eps * q.d := by
  growth unfold [eps,pot] [q.big,q.dlo,q.dpos]

def b := q.d * q.σ
def τ := q.σ / q.d
def g := q.σ₀ / q.d

lemma side : q.b ≤ q.eps * q.R := by
  growth unfold [b,eps,pot] [q.big,q.σhi,q.σpos,q.Rpos,q.Rlo,q.dpos,q.dhi]

lemma strict : q.σ₀ ≤ q.eps * q.τ := by
  growth unfold [τ,eps,pot] [q.big,q.brash,q.tiny,q.σ₀hi,q.σ₀pos,q.σlo,q.σpos,q.dpos,q.dhi]

lemma ratio : q.g ≤ q.τ * (q.b / q.R) := by
  growth unfold [g,τ,b]
    [q.big,q.brash,q.tiny,q.σ₀hi,q.σ₀pos,q.σlo,q.σpos,q.dlo,q.dpos,q.Rhi,q.Rpos]

lemma log_mesh : log (q.R/q.τ) ≤ q.L := by
  growth unfold [τ,L,pot] [q.big,q.Rhi,q.Rpos,q.σlo,q.σpos,q.dpos,q.dhi]

lemma coarse_width :
    q.W.Fine (fun i => q.R⁻¹ • (q.coarse.m i).1) ((q.τ/q.R) * (q.b/q.R)) :=
  q.W.mono (Ink.Sample.fine _ _ _ _ _ q.Rpos (by growth [q.big])) (by
    growth unfold [τ,b] [q.big,q.Rhi,q.Rpos,q.σlo,q.σpos,q.dpos])

lemma slim_width :
    q.W.Fine (fun i => q.R⁻¹ • (q.slim.m i).1) (q.g/q.R) :=
  q.W.mono (Ink.Sample.fine _ _ _ _ _ q.Rpos q.Zbig) (by
    growth unfold [g,Z]
      [q.big,q.brash,q.tiny,q.Rhi,q.Rpos,q.σ₀lo,q.σ₀pos,q.dhi,q.dpos])

private def Duo (x : ℝ) := ∃ k : ℤ, x = 2 ^ k

private lemma duo_mul {x y} (hx : Duo x) (hy : Duo y) : Duo (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, (zpow_add₀ (by norm_num) _ _).symm⟩

private lemma duo_ratio {x y} (hx : Duo x) (hy : Duo y) (h : x ≤ y) :
    ∃ j : ℕ, y = x * 2 ^ j := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hab : a ≤ b := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp h
  exact ⟨(b-a).toNat, by rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab),
    ← zpow_add₀ (by norm_num), add_sub_cancel]⟩

private lemma duo_τ : Duo q.τ := by
  rw [τ, div_eq_mul_inv]
  have hc : Duo q.σ := by
    unfold σ Ink.blur
    refine duo_mul ?_ ⟨_,rfl⟩
    unfold Ink.resolution
    split <;> exact ⟨_,rfl⟩
  exact duo_mul hc ⟨-(⌈q.s⌉₊ : ℤ), by rw [zpow_neg,zpow_natCast,d]⟩

private lemma duo_σ₀ : Duo q.σ₀ := by unfold σ₀; split <;> exact ⟨_,rfl⟩

lemma τdiv : ∃ j : ℕ, q.τ = q.σ₀ * 2 ^ j :=
  duo_ratio q.duo_σ₀ q.duo_τ (q.strict.trans
    (mul_le_of_le_one_left (div_pos q.σpos q.dpos).le
      (by growth unfold [eps,pot] [q.big])))

lemma scales : ∃ n : ℕ, q.σ = q.σ₀ * 2 ^ n := by
  obtain ⟨j,h⟩ := q.τdiv
  refine ⟨j + ⌈q.s⌉₊, ?_⟩
  rw [pow_add,← mul_assoc,← h]
  exact (div_mul_cancel₀ _ q.dpos.ne').symm

lemma slim_space {n : ℕ} (hn : q.σ = q.σ₀ * 2 ^ n) :
    ∃ P : Lab finiteKit,
      Nat.card q.N = Nat.card q.C * Nat.card P * (2 ^ n) ^ Fintype.card ι := by
  have hb : Binary (q.C × Fin ((2 ^ n) ^ Fintype.card ι)) :=
    Binary.prod (Binary.sample ..) ⟨n * Fintype.card ι, by rw [Nat.card_fin,pow_mul]⟩
  have hl : log ((2:ℝ) ^ n) ≤ q.m.lg ^ 7 := by
    have hu : log q.σ ≤ 0 := q.σhi.trans (by linarith [q.spos])
    rw [hn, log_mul q.σ₀pos.ne' (by positivity)] at hu
    linarith [q.σ₀lo]
  have hs : bits (q.C × Fin ((2 ^ n) ^ Fintype.card ι)) ≤ bits q.N := by
    apply le_trans _ q.nBitsLow
    rw [bits_prod, bits,bits, Nat.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      log_pow, ← Nat.card_eq_fintype_card]
    growth [q.big,q.brash,q.tiny,q.dim,q.cBits,hl]
  obtain ⟨P,hP⟩ := Binary.left (Binary.sample ..) hb hs
  exact ⟨P,by simpa only [Nat.card_prod,Nat.card_fin,mul_right_comm _ (_^_) (Nat.card P)]
    using hP⟩

theorem setup :
    ∃ rest P n, Twice.Setup q.L q.eps q.slim q.coarse q.aux rest P q.W
      q.R q.b q.σ q.τ q.σ₀ q.g n := by
  obtain ⟨n,hn⟩ := q.scales
  obtain ⟨j,hj⟩ := q.τdiv
  obtain ⟨P,hP⟩ := q.slim_space hn
  let depth : ℕ+ := 2 ^ ⌈q.s⌉₊
  let rest : Cell := ⟨depth * 2^n,depth⟩
  have hd : (depth.val : ℝ) = q.d := by
    change ((↑(2 ^ ⌈q.s⌉₊ : ℕ)) : ℝ) = q.d
    rw [Nat.cast_pow,Nat.cast_ofNat,d]
  have grid (x : ℝ) (hx : 0 < x) : x ≤ q.eps * (q.d * x) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hx.le q.d_grid
  have grid' (x : ℝ) (hx : 0 < x) : x / q.d ≤ q.eps * x := by
    rw [div_le_iff₀ q.dpos,mul_right_comm,mul_assoc]
    exact grid x hx
  refine ⟨rest,P,2^n,div_pos q.σ₀pos q.dpos,grid' _ q.σ₀pos,q.strict,grid' _ q.σpos,
    grid _ q.σpos,q.side,q.ratio,rfl,rfl,rfl,rfl,q.coarse_width,q.slim_width,
    congrArg (· * q.σ) hd,congrArg (q.σ / ·) hd,?_,congrArg (q.σ₀ / ·) hd,
    ⟨2^j,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hj⟩,?_,hP,?_,?_,?_,q.log_mesh⟩
  · change (↑(depth.val * 2 ^ n) : ℝ) * q.σ₀ = q.d * q.σ
    rw [Nat.cast_mul,hd,Nat.cast_pow,Nat.cast_ofNat,hn]
    ring
  · rw [τ,hn,g,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · growth unfold [L,pot] [q.big,q.dim]
  · growth unfold [L,pot] [q.big,q.compact]
  · exact q.cBits.trans (by growth unfold [L,pot] [q.big])

lemma accuracy {K : ℕ} (h : K ≤ log q.s) : Accuracy K q.L q.eps where
  two := by growth unfold [L,pot] [q.big]
  pos := q.epos
  small := by
    rw [← log_nonpos_iff (mul_nonneg q.epos.le (pow_nonneg q.Lpos.le _)),
      log_mul q.epos.ne' (pow_ne_zero _ q.Lpos.ne'), log_pow]
    growth unfold [L,eps,pot] [q.big,h]

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
