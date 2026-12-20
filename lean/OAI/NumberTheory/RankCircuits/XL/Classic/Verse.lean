module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Ear
public import OAI.NumberTheory.RankCircuits.XL.Classic.Scale
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud
public import OAI.NumberTheory.RankCircuits.XL.Classic.Notes

/-! Seed step produces a Hecke-stable relation between classical forms and a residual scalar. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

open Music

structure Verse (p : Primes) (N r : ℕ) (t : Primes → ℤ_[p]) where
  l : Ear p
  plays : Music → ℤ_[p] → Prop
  sub {f g a b} : plays f a → plays g b → plays (f-g) (a-b)
  scale {f a} : plays f a → ∀ b, plays (tuning p b • f) (b*a)
  unit : ∃ f, plays f 1
  flag {f a} : plays f a → Flagged N f
  value {f a} : plays f a → listen l (note 1 f) = a • Divs.coin p r
  hecke : ∀ᶠ q in cofinite, ∀ f a, plays f a → plays (Hec q f) (t q * a)

variable {p : Primes} {N r : ℕ} [NeZero N] {t : Primes → ℤ_[p]}

open CongruenceSubgroup in
private theorem raw (h : Step p N r t) :
    ∃ f, Flagged N f ∧ Fresh p r t (fun n => beam p (note n f)) := by
  obtain ⟨g,h⟩ := h
  obtain ⟨x,hx,hi⟩ := Tone.ofForm
    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans (Gamma1_in_Gamma0 N)) g
  obtain ⟨f,hf,rfl⟩ := liftFlag hi
  refine ⟨f,hf,?_⟩
  change Fresh _ _ _ (fun n => beam p ((f 1).notes n))
  simp_rw [Tone.notes_eq hf.sheet.tone, hx]
  exact h

theorem Step.verse (h : Step p N r t) : Nonempty (Verse p N r t) := by
  obtain ⟨f,hf,h1,B,hB⟩ := raw h
  obtain ⟨l,hl,hl0⟩ := exists_ear p r
  have hz := hl0 _ h1
  rw [map_sub, hl, sub_eq_zero] at hz
  change listen l (note 1 f) = _ at hz
  refine ⟨{
    l := l
    plays := fun g a => Flagged N g ∧ ∀ n, 0 < n → Rough B n →
      listen l (note n g) = a • listen l (note n f)
    unit := ⟨f,hf,fun _ _ _ => (one_smul _ _).symm⟩
    flag := fun hg => hg.1
    value := fun hg => by rw [hg.2 _ Nat.one_pos (rough_one _), hz]
    sub := fun hg hg' => ⟨hg.1.sub hg'.1, fun n hn hr => by
      rw [map_sub, map_sub, hg.2 n hn hr, hg'.2 n hn hr, sub_smul]⟩
    scale := fun hg b => ⟨hg.1.smul _, fun n hn hr => by
      rw [map_smul, smul_eq_mul, listen_tuning, hg.2 n hn hr, mul_smul]⟩
    hecke := ?_ }⟩
  have hgt : ∀ᶠ q : Primes in cofinite, B < q.val := by
    exact large_iff.mpr ⟨B, fun _ h => h⟩
  filter_upwards [hgt,large_not_dvd (NeZero.ne N)] with q hq hnq g a hg
  refine ⟨hg.1.hec hnq, fun n hn hr => ?_⟩
  have recf := hl0 _ (hB q hq n hn hr)
  rw [map_sub, map_add, map_smul, sub_eq_zero] at recf
  rw [hg.1.pitch, map_add,
    hg.2 _ (Nat.mul_pos q.2.pos hn) (((rough_prime q).mpr hq).mul hr),
    mul_comm (t q), mul_smul]
  change _ = a • t q • l (beam p (note n f))
  rw [← recf, smul_add]
  congr 1
  split_ifs with hd
  · rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul,
      hg.2 _ (Nat.div_pos (Nat.le_of_dvd hn hd) q.2.pos) (hr.div hd), smul_comm q.val a]
    rfl
  · simp

end OAI.NumberTheory.RankCircuits.XL.Classic
