module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Capacity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BalanceOps

/-!
# Targeting a band — finite part

Check marginal errors one lane at a time (including on the right,
before averaging).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

variable [Tick] {L : Mill} {A : Alphabet} {r : Recipe L A}
variable {t : Side} {c : Band} {P : Finset Nat.Primes}

structure Sight (r : Recipe L A) (t : Side) (c : Band) (P : Finset Nat.Primes) : Prop where
  kit (i) : LensKit L.F (spray r.side P) ((r.band i).shape L.D r.side)
    (c.shape L.D t) ((r.band i).m * c.m) (poolErr r.side (r.band i) c)
  err (i) : 2*poolErr r.side (r.band i) c ≤ dial^4
  apart (i) : ((r.band i).shape L.D r.side).Apart (c.shape L.D t)

private lemma unscale {ι : Type} [Fintype ι] {f g : ι → ℝ} {m n v : ℝ} (pos : 0 < m*n)
    (h : |(∑ i, f i / (m*n) * g i) - v| ≤ dial^4) :
    |(∑ i, f i * g i) - m*n*v| ≤ dial^4 * m * n := by
  rw [mul_assoc (dial^4), ← div_le_iff₀ pos]
  nth_rw 2 [← abs_of_pos pos]
  rw [← abs_div,sub_div,mul_div_cancel_left₀ _ pos.ne',Finset.sum_div]
  simpa only [div_mul_eq_mul_div] using h

private lemma sum_error {f : ∀ i, (plan r).Ω i → ℝ} {n v : ℝ}
    (h : ∀ i a, |f i a - r.m*n*v| ≤ dial^4 * r.m * n) :
    |(∑ i, ((plan r).law i).expect (f i)) - r.mass*n*v| ≤ dial^4 * r.mass * n := by
  have u := row_le (r := r) (c := dial^4*r.m*n + r.m*n*v)
    (fun i a => sub_le_iff_le_add.mp (abs_le.mp (h i a)).2)
  have l := row_le (r := r) (f := fun i a => -f i a) (c := dial^4*r.m*n - r.m*n*v)
    (fun i a => by linarith [(abs_le.mp (h i a)).1])
  simp only [FinLaw.expect_neg,Finset.sum_neg_distrib] at l
  unfold Recipe.mass
  rw [abs_le]
  constructor <;> linarith

theorem aim (h : Law r) (s : Sight r t c P) (opp : r.side.flip = t)
    (hc : c.Good) (reg : (c.shape L.D t).Regular) (sp : Shot.Spray (spray r.side P) L.K)
    (small : (c.shape L.D t).otherMass ≤ dial^4 * r.mass)
    (energy : (c.shape L.D t).energy ≤ dial^4 * r.mass * c.m)
    (cheap : (plan r).budget ≤ dial^4 * r.mass * c.m) :
    (plan r).Target dial (c.shape L.D t) (spray r.side P) := by
  have mass := h.works.law.mass hc t
  have k (i) := s.kit i
  simp only [h.good.mass] at k
  refine
    { pos := mass.symm ▸ hc.mp
      side := opp.symm
      reg := reg
      short := hc.short ..
      short_cell := fun i a => (h.band (i,a.1)).short ..
      apart := fun i a => s.apart (i,a.1)
      spray := sp
      small := by rwa [c_eq]
      energy := by rwa [c_eq,mass]
      budget := by rwa [c_eq,mass]
      left := ?_
      right := ?_ }
  · intro i a B x
    rw [mass]
    apply unscale (mul_pos h.mpos hc.mp)
    exact ((k (i,a.1)).left.rk_sub x).trans (s.err _)
  · intro B x
    rw [c_eq,mass]
    apply sum_error
    intro i a
    apply unscale (mul_pos h.mpos hc.mp)
    exact ((k (i,a.1)).right.rk_sub x).trans (s.err _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
