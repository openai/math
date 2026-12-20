module

public import OAI.NumberTheory.ShaFiniteness.Op.Port
import OAI.NumberTheory.RankCircuits.ScaleSeq

/-!
# Spectator sizes

The spectator is taken hyperfinite dyadic, of size super-polynomial but
sub-exponential in precision. This makes repeated provisioning of fresh dyadic
tensor factors available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Growth

@[internal] def PowTwo (m : ℕˢ) : Prop := ∃ k : ℕˢ, m = 2^k

structure SmallPort (A : Obj.{0}) (n : ℕˢ) : Prop where
  dyadic : PowTwo (hcard A)
  small : ∃ k : ℕ, hcard A ≤ n^k

structure Room (S : Obj.{0}) (n : ℕˢ) : Prop where
  dyadic : PowTwo (hcard S)
  large : ∀ k : ℕ, n^k ≤ hcard S

structure Spectator where
  S : Obj.{0}
  n : ℕˢ
  [idx : HIdx S]
  [ne : Nonempty S]
  [fits : Fits S n]
  room : Room S n

attribute [instance] Spectator.idx Spectator.ne Spectator.fits

variable {S A B : Obj.{0}} {m n : ℕˢ}

lemma Spectator.large (sp : Spectator) : 1 ≺ (sp.n : ℝˢ) := sp.fits.large

lemma PowTwo.pos (h : PowTwo m) : 0 < m := by
  standardize with h
  obtain ⟨_, rfl⟩ := h; positivity

lemma PowTwo.std {m : ℕ} (h : ∃ k : ℕ, m = 2^k) : PowTwo (std m) := by
  standardize
  exact h

lemma PowTwo.dvd (hm : PowTwo m) (hn : PowTwo n) (h : m ≤ n) : m ∣ n := by
  standardize with hm hn h
  obtain ⟨_, rfl⟩ := hm; obtain ⟨_, rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

lemma PowTwo.mul (hm : PowTwo m) (hn : PowTwo n) : PowTwo (m * n) := by
  standardize with hm hn
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
  exact ⟨a+b, (pow_add ..).symm⟩

lemma PowTwo.finite (h : PowTwo (hcard A)) : HFinite A := by
  have hh := h.pos
  standardize with hh
  exact (Nat.card_pos_iff.mp hh).2

lemma PowTwo.nonempty (h : PowTwo (hcard A)) : Nonempty A := by
  have hh := h.pos
  standardize with hh
  exact (Nat.card_pos_iff.mp hh).1

lemma PowTwo.hfin_ne (h : PowTwo m) : Nonempty (HFin m) :=
  PowTwo.nonempty (by simpa)

lemma SmallPort.prod (ha : SmallPort A n) (hb : SmallPort B n) :
    SmallPort (A ×ᵢ B) n := by
  have he : hcard (A ×ᵢ B) = hcard A * hcard B := by standardize; exact Nat.card_prod ..
  constructor <;> rw [he]
  · exact ha.dyadic.mul hb.dyadic
  obtain ⟨k,hk⟩ := ha.small
  obtain ⟨l,hl⟩ := hb.small
  refine ⟨k+l, ?_⟩
  standardize with hk hl
  rw [pow_add]
  exact Nat.mul_le_mul hk hl

lemma Room.dvd (hs : Room S n) (ha : SmallPort A n) : hcard A ∣ hcard S :=
  let ⟨k,hk⟩ := ha.small
  ha.dyadic.dvd hs.dyadic (hk.trans (hs.large k))

lemma Room.port (hs : Room S n) (ha : SmallPort A n) : Nonempty (HP S A) := by
  have h := hs.dvd ha
  have fa := ha.dyadic.finite
  have fs := hs.dyadic.finite
  standardize with h fa fs
  exact Port.exists_port h

lemma Room.fresh (hs : Room S n) (ha : SmallPort A n) (hb : SmallPort B n) (x : HP S A) :
    ∃ y : HP S B, hpOrth x y := by
  have h := hs.dvd (ha.prod hb)
  have fa := ha.dyadic.pos
  have na := ha.dyadic.nonempty
  have fb := hb.dyadic.finite
  have fs := hs.dyadic.finite
  standardize with h fa na fb fs
  obtain ⟨a⟩ := na
  let z := Port.full (x.split a)
  rw [Nat.card_prod, Nat.card_congr (x.split a), Nat.card_prod] at h
  obtain ⟨y⟩ := Port.exists_port ((Nat.mul_dvd_mul_iff_left fa).mp h)
  have he : z.sub .fst = x := by
    refine Port.ext (fun _ => rfl) ?_
    intro s b
    exact x.put_put s a b
  exact ⟨_, he ▸ (Port.fst_orth_snd.inside z).sub_right y⟩

abbrev roomy (n : ℕˢ) : Obj.{0} := HFin (2 ^ hnceil (hsqrt n))

instance (n : ℕˢ) : Nonempty (roomy n) := PowTwo.hfin_ne ⟨_, rfl⟩


open ScaleSeq in
lemma roomy_spec (hn : 1 ≺ (n : ℝˢ)) : Fits (roomy n) n ∧ Room (roomy n) n := by
  let m := hnceil (hsqrt n)
  let x := (m : ℝˢ) * hlog 2
  have hs : 0 ≤ hsqrt n ∧ hsqrt n ^ 2 = n := by
    standardize
    exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hm : hsqrt n ≤ m ∧ (m : ℝˢ) ≤ hsqrt n + 1 := by
    unfold m; standardize
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hx : 0 < x ∧ 1 ≺ x ∧ x ≺ (n : ℝˢ) ∧ (n : ℝˢ) ≼ₐ[x] 1 := by
    unfold x; trop [hlog_two]
  have he : (hcard (roomy n) : ℝˢ) = hexp x := by
    unfold x m roomy; rw [hcard_hFin]; standardize
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_cast
  refine ⟨⟨hn, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [he, show hlog (hexp x) = x by standardize; exact Real.log_exp _]
    exact hx.2.2.1
  · unfold roomy; rw [hcard_hFin]; exact ⟨_,rfl⟩
  intro k
  have hpow : (n : ℝˢ)^k ≼ₐ[x] 1 := by
    induction k with
    | zero => rw [pow_zero]; trop
    | succ k ih => rw [pow_succ]; trop
  have : (n : ℝˢ)^k ≤ hcard (roomy n) := by
    rw [he]
    have hp : 0 < hexp x := by standardize; exact Real.exp_pos _
    trop [hexp_fast x hx.1 hx.2.1]
  exact_mod_cast this

def Spectator.ofLarge (n : ℕˢ) (hn : 1 ≺ (n : ℝˢ)) : Spectator where
  S := roomy n
  n := n
  fits := (roomy_spec hn).1
  room := (roomy_spec hn).2

instance : Nonempty Spectator :=
  ⟨.ofLarge (ScaleSeq.QN 0) (ScaleSeq.Q_large 0).2⟩

end OAI.NumberTheory.ShaFiniteness
