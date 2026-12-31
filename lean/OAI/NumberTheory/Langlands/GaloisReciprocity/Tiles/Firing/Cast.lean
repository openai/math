module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Scope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Stay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets

/-!
# Casting approximate inputs in through the lenses

Metric continuity of pooled comparisons from marginal thinness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Logic.Langlands.Pulse Real
open scoped BigOperators

section

variable {S : Static} {X Y : Screen S} {ι : Type} [Fintype ι] {Z : ι → Screen S}
variable {l : ∀ i, Beam X (Z i)} {r : ∀ i, Beam Y (Z i)} {w : ι → ℝ}
variable {A : Alphabet}

lemma beam (hl : Beam.Thin l w 2) (hr : Beam.Thin r w 2)
    (x x' : X.Flag A) (y : Y.Flag A) :
    |(∑ i, w i * pairing ((l i).flag x) ((r i).flag y)) -
      ∑ i, w i * pairing ((l i).flag x') ((r i).flag y)| ≤
      2 * (dist x x' * dist y 0) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, ← Finset.sum_sub_distrib,
    show (2 * (dist x x' * dist y 0)) ^ 2 = (2 * dist x x'^2) * (2 * dist y 0^2) by ring]
  refine le_trans ?_ (mul_le_mul (hl.dist_sq_le x x') (hr.dist_sq_le y 0)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hl.nonneg i) (sq_nonneg _)) (by positivity))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hl.nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hl.nonneg i) (sq_nonneg _))
  intro i _
  rw [Beam.flag_zero, ← mul_sub, mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((abs_pairing_sub_le ..).trans (le_abs_self _))) (sq_nonneg _)).trans_eq ?_
  ring

end

variable [Scope] [Clock]

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}
variable {t : ∀ [Tick], Side} {c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}

variable {B : ∀ [Tick], Alphabet}

namespace Sightline

open Analysis.Langlands

variable (s : Sightline r t c P)
include s

lemma blur (i : ∀ [Tick], r.row) {x x' : ∀ [Tick], (r.slot i).Flag B}
    {y y' : ∀ [Tick], (L.slot t c).Flag B}
    (a : Hazy x x') (b : Hazy y y') (hx : Tame x) (hy : Tame y) :
    ink (pool P x y) = ink (pool P x' y') := by
  have n := (limited_ofNat (K := HR) 2).moderate (s := base)
  apply ink_eq.mpr
  have e := (hazy_iff.mp a).mul_moderate (tame_iff.mp hy)
  have f := (hazy_iff.mp b).mul_moderate (tame_iff.mp (a.symm.tame hx))
  refine ((n.mul_negligible e).add (n.mul_negligible f)).mono (leO_of_abs_le ?_)
  pulse [s.kit i,s.err i,s.valid] with k e v
  apply le_trans _ (le_abs_self _)
  have g : 1 + poolErr r.side (r.band i) c ≤ 2 := by
    linarith [pow_le_one₀ v.pos.le v.lt.le (n := 4)]
  have l := k.left.toThin.mono g
  have r' := k.right.toThin.mono g
  refine (abs_sub_le _ (pool P x' y) _).trans (add_le_add (beam l r' x x' y) ?_)
  have := beam r' l y y' x'
  conv at this =>
    lhs; arg 1
    lhs; arg 2; ext; rhs; rw [pairing_comm]
  conv at this =>
    lhs; arg 1; rhs; arg 2; ext; rhs; rw [pairing_comm]
  exact this

end Sightline

lemma Sightline.in_focus (s : Sightline r t c P)
    (p : ∀ [Tick], Port A B)
    {y y' : ∀ [Tick], (L.slot t c).Flag B}
    (hy : Tame y) (e : Hazy y y') :
    ink (r.send P p y) =
      ink ((plan r).lensPair (c.shape L.D t) (spray r.side P) p y') := by
  calc
    _ = ink (𝔼 i : r.cell, pool P ((r.slot i.1).run p (shave (r.x i))) y') := by
      unfold Recipe.send
      apply ink_avg_congr
      intro i
      exact s.blur i.1 ((s.close i).run p) e ((s.cheap i).tame.run p) hy
    _ = _ := by
      apply ink_congr
      pulse [s.law,s.station.good] with l g
      rw [expect_cell, Surface.Plan.lensPair, c_eq, l.works.law.mass g]
      apply Finset.sum_congr rfl
      intro i _
      rw [← FinLaw.expect_const_mul]
      apply FinLaw.expect_congr
      intro a _
      rw [pool, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Tiles.hit, Score2.pairing_eq, ← mul_assoc, l.good.mass]
      have fac (x : ℝ) :
          r.N⁻¹ * (x / (r.m*c.m)) = x / (r.mass*c.m) := by unfold Recipe.mass; ring
      rw [fac]
      rfl

lemma Success.send {d : ∀ [Tick], (plan r).Draw}
    (h : Success d) (s : Sightline r t c P) (p : ∀ [Tick], Port A B)
    {y : ∀ [Tick], (L.slot t c).Flag B} (hy : Cheap y) :
    ink (r.send P p y) ≤ dot ((L.atBand t c).flag (L.F.board.run p d.y)) y := by
  obtain ⟨f,k,a⟩ := s.hit
  have sup : Often (Surface.Plan.Support dial cap (2*cap / (r.mass*c.m))
      (L.fee t c) ((plan r).lensPair (c.shape L.D t) (spray r.side P))
      ((L.atBand t c).flag f.y)) := by
    pulse [a,s.works,s.station.good] with a w g
    rw [Surface.Plan.Draw.Hit,c_eq,w.law.mass g] at a
    exact a
  have m := s.station.preserve (A := A) s.works
  obtain ⟨v,e,b⟩ := ticket sup p (m.tame k.tame) s.den (s.free hy)
  rw [s.in_focus p hy.tame e]
  refine b.trans_eq ?_
  simp only [Mill.atBand,Beam.flag_run]
  exact ((m.hazy (k.stable h)).run p).gsubst_dot hy.tame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
