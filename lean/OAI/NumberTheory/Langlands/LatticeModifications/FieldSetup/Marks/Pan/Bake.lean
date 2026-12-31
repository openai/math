module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan
public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Boost
public import OAI.NumberTheory.Langlands.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.HarnessTrack
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.ZipPrice

/-!
# Reading a trajectory window from receipts on a pan

The banks called for on a cut do not have to be consistent with other
cuts. Their zip realizations can be used across the cut and at every level,
with losses audited uniformly. This produces a single engine receipt.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan
open Coil Digit Real Pie Engine Hasse MeterTree
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {M : Marks a}
    {p : Nat.Primes} {l : S.Scope p}


variable {P : M.Pan} {b D : ℕ}

private lemma phase_exp (u r : ℝ) (m : ℤ) (n : ℕ) (e : r = u + m * logP p) :
    phase p D m n * exp (-r) = exp (-(u + n * log (zoom p D))) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [phase]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity), log_zpow, log_exp, log_exp,
    zoom, log_pow, e, logP]
  push_cast
  ring

private lemma unfolds (u : ℝ) (m : ℤ) (n : ℕ) :
    (u + n * log (zoom p D)) + (↑(m - n*D : ℤ):ℝ) * logP p = u + m * logP p := by
  rw [zoom, log_pow, logP]
  push_cast
  ring

variable {Y : l.Plate a P.side} {depth heat margin : ℝ}

private lemma row (hl : l.Loom D) (hg : P.Good p)
    {w : P.Cut} {i z} {s : S.Call b P.k} {x : ℝ}
    (h : S.Receipt D depth z s x) (hv : Vapor (P.dial i) Y.z margin)
    (hm : margin * exp (-(P.slab w).start) ≤ depth) :
    ∃ B : s.Budget (zoom p D), B.normal = x ∧
      ∀ u m, (P.slab w).Hit p m u → ∃ y : ℕ → Fr p (S.Idx P.k),
        (∀ L, Trajectory D L m (Tape.read s) (Tape.write s B.fee) y) ∧
        ∀ n : ℕ, Like (margin * exp (-(u + n * log (zoom p D))))
          (Y.take (P.dial i) (u + m * logP p) (m - n*D) z) (y n) := by
  obtain ⟨Z, hZ, hh,r,e⟩ := h
  refine ⟨r.budget,e, ?_⟩
  intro u m hu
  have one := (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg hu.1.le)) hv.pos.le).trans hm
  obtain ⟨y, hy, ht⟩ := Scope.Plate.track hl (hg.sorted i) hv _ m
    (hZ.mono one) (Pair.Price.zip r hh)
  refine ⟨y, hy, fun n => ?_⟩
  rw [← phase_exp _ _ m n rfl, mul_left_comm]
  exact ht n

variable {X : P.Inputs p}
    {s : M.Song b} {f : M.Atom → ℝ} {cost : P.Cut → ℝ} {gap : ℝ}

structure Baked (D : ℕ) (X : P.Inputs p)
    (s : M.Song b) (f : M.Atom → ℝ) (normalLoss : ℝ)
    (gap heat margin K : ℝ) (w : P.Cut) (r : Engine.Receipt b P.pair) : Prop where
  read : r.read = P.tape s w
  price (i) : r.price i = boost b (zoom p D) * f (P.mark w i)
  normal : r.normalLoss = normalLoss
  window (L R) : Window D L ((p.val:ℚ)^S.extraExp) (P.rank w) X r
    (gap + margin) margin R (P.slab w)
  audit (run) : Audit (zoom p D) K run heat gap (P.slab w) r

local notation "q" => zoom p D

lemma bake (hl : l.Loom D) (hq : Big b q) (hg : P.Good p)
    (ht : P.Taste D X Y depth gap s f cost)
    (hv : ∀ i, Vapor (P.dial i) Y.z margin)
    {K : ℝ} (hK : 1 ≤ K) (hd : P.dim ≤ K)
    (hh : 0 ≤ heat) (hm : margin ≤ depth)
    (w : P.Cut)
    (hw : margin * exp (-(P.slab w).start) ≤ depth)
    (low : ∀ i E, (E = 1 ∨ E = 10 * exp (P.slab w).stop) →
      (E * q^P.dim * boost b q) * f (P.mark w i) ≤ heat) :
    ∃ r, Baked D X s f (cost w) gap heat margin K w r := by
  obtain ⟨z,hz,hits⟩ := ht.sample w
  choose B e rows using fun i => row hl hg (hz i) (hv i) hw

  refine ⟨⟨P.tape s w, fun i => Tape.write _ (B i).fee,
    fun i => boost b q * (B i).normal, cost w⟩, rfl, fun i => congrArg _ (e i), rfl, ?_, ?_⟩
  · intro L R u _ m hu
    choose y hy ty using fun i => rows i u m hu
    have step (n : ℕ) := hits (u + n * log q) (m - n*D) (by
      rw [Slab.Hit, unfolds]; exact hu)
    simp only [unfolds] at step
    have cold (n : ℕ) :
        exp (-u) * q⁻¹ ^ n = exp (-(u + n * log q)) := by
      rw [neg_add, exp_add, exp_neg (_ * log _), exp_nat_mul, exp_log hq.pos, inv_pow]
    unfold Sector
    rw [← zoom]
    dsimp only
    simp only [cold]
    refine ⟨y, fun i => hy i L, ?_, ?_⟩
    · intro he n _ i
      rw [(step n).1 he i]
      exact ty i n
    intro he n _
    obtain ⟨_,_,_,_, sq, a, b, c, d⟩ := (step n).2 he
    have x := exp_pos (-(u + n * log q))
    have hw := mul_le_mul_of_nonneg_right hm x.le
    have hc := mul_le_mul_of_nonneg_right (add_le_add_right hm gap) x.le
    exact ⟨_,_,_,_, sq, a.mono hc, b.mono hc,
      (ty _ n).symm.trans (c.mono hw), (ty _ n).symm.trans (d.mono hw)⟩
  · intro run
    refine ⟨fun h => ht.unary h w, ht.normal w, fun _ i v j =>
      (Nat.cast_le.mpr (P.tape_bound s w i v j)).trans hd, ?_, ?_⟩
    · intro _ i v j
      exact ⟨(B i).fee_nonneg .., hq.loss_cap (B i) (exp_pos _).le
        (by rw [e]; exact low i _ (.inr rfl)) ..⟩
    intro _ i n
    have := low i _ (.inl rfl)
    rw [← e, one_mul] at this
    exact (hq.tally_cap _ this n).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hK) hh)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan
