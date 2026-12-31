module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab.Token
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Polarity on the canvas

Two frames recover an alignment. The invoice score pairs nonnegatively
against each positive test. This forces it to pair nonnegatively against
every test; the negative test contradicts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab

open _root_.Filter Real Panel Tile ArithmeticGeometry.Langlands.Word
open scoped Topology

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}

variable (l : Lab s)

def peek (j : ℕ) (e : l.w.Edge j) :=
  (l.num.data.e j).put ((l.can j).peek (l.h j e)).point

def sub (j : ℕ) (e : l.w.Edge j) :=
  (l.num.data.e j).put ((l.can j).sub (l.g j e) (l.h j e)).point

def pref (j : ℕ) :=
  (l.num.data.e j).put ((l.num.ty j).pre Unit s.R.ι).point

theorem calm_peek : l.S.Calm l.peek := l.num.data.calm_point

theorem calm_sub : l.S.Calm l.sub := l.num.data.calm_point

theorem mild_pref : l.S.Mild l.pref := l.num.data.mild_point

variable [Session.API] {M : l.Tests}

theorem offset (hm : l.S.Clean M) :
    pairing (coneAdd (l.S.eval M l.invoice) l.num.pool.L) (l.num.pool.y M) = 0 := by
  change pairing (coneAdd _ (l.S.book l.pref)) (l.S.eval M l.peek) = 0
  rw [←l.S.spec.eval_book hm l.mild_pref,
    l.S.eval_add hm l.calm_invoice l.mild_pref.calm l.calm_sub
      (Eventually.of_forall fun j e A => (l.can j).invoice_add _ _
        (((l.S.P j).book A).onFactor (l.num.data.e j)))]
  rw [←mul_zero l.S.mass]
  refine l.S.eval_pair_eq hm l.calm_sub l.calm_peek tendsto_const_nhds
    (Eventually.of_forall fun j e A => ?_)
  rw [mul_zero]
  exact (l.can j).sub_peek _ _ (((l.S.P j).book A).onFactor (l.num.data.e j))

theorem balanced (hm : l.S.Clean M) :
    pairing (l.S.eval M l.invoice) l.num.pool.L
      + pairing (l.S.eval M l.invoice) l.num.pool.N = 0 := by
  change pairing _ (l.S.book l.pref) + pairing _ l.num.data.neg = _
  rw [Session.Register.neg,←l.S.spec.eval_book hm l.mild_pref,
    ←l.S.spec.eval_book hm l.num.data.mild_neg]
  apply tendsto_nhds_unique ((l.S.spec.pair hm l.calm_invoice l.mild_pref.calm).add
    (l.S.spec.pair hm l.calm_invoice l.num.data.mild_neg.calm))
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [←Finset.sum_add_distrib]
  exact (Finset.sum_eq_zero fun e _ => (l.can j).invoice_bal _ _
    ((l.S.localBook M j e).onFactor (l.num.data.e j))).symm

def debt (M : l.Tests) (j : ℕ) (e : l.w.Edge j) :=
  pairing (l.S.localBook M j e (l.invoice j e)) (l.S.localBook M j e (l.peek j e))

abbrev bill (j : ℕ) (e : l.w.Edge j) :=
  s.bill (l.can j).num (l.can j).cyc (l.g j e) (l.h j e)

omit [Session.API] in
theorem mass_cost (hm : l.S.Clean M)
    {a : ℕ → ℝ} {b} (h : Tendsto a U.f (𝓝 b)) :
    Tendsto (fun j => ∑ e, l.weight M j e * a j) U.f (𝓝 b) := by
  simp_rw [←Finset.sum_mul]
  simpa only [l.mass,one_mul] using hm.blocks.mul h

theorem cost (hm : l.S.Clean M) :
    Tendsto (fun j => ∑ e, l.debt M j e)
      U.f (𝓝 (pairing (l.S.eval M l.invoice) (l.num.pool.y M))) :=
  l.S.spec.pair hm l.calm_invoice l.calm_peek

variable [BookAPI] (sp : SparsePadding.{0}) {C : ℝ} (cross : Cross.{0} C)
include sp cross

omit [Session.API] in
theorem estimate (j : ℕ) (e : l.w.Edge j) :
    |l.debt M j e + l.weight M j e * (l.p j).T⁻¹ * l.bill j e|
      ≤ C * (l.weight M j e * (l.p j).T⁻¹) * (l.can j).noise := by
  rw [←l.rate]
  let B := (l.S.localBook M j e).onFactor (l.num.data.e j)
  have r : l.weight M j e * (l.S.P j).rate = B.rate := (book_rate _ _).symm
  rw [r]
  exact (l.can j).charge _ _ B cross ((l.sparse sp j _).onFactor _)

theorem cheap (hm : l.S.Clean M) (w : l.Wins M s.P) :
    0 ≤ pairing (l.S.eval M l.invoice) (l.num.pool.y M) := by
  rw [← neg_zero]
  refine le_of_tendsto_of_tendsto (l.mass_cost hm (l.margin_small C).neg) (l.cost hm)
    (Eventually.of_forall fun j => Finset.sum_le_sum fun e _ => ?_)
  have h := (abs_le.mp (l.estimate (M:=M) sp cross j e)).1
  have hw : 0 ≤ l.weight M j e := (len _).nonneg _
  rcases hw.eq_or_lt with h0|hp
  · simpa [←h0] using h
  · have hb : l.bill j e ≤ s.C := (l.can j).cheap (w j e hp)
    have := l.tLarge j
    dsimp only [margin,Pi.neg_apply]
    linear_combination h + (l.weight M j e * (l.p j).T⁻¹) * hb

theorem dear (hm : l.S.Clean M) (w : l.Wins M (fun v => ¬ s.P v)) :
    pairing (l.S.eval M l.invoice) (l.num.pool.y M) < 0 := by
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto (l.cost hm)
    (l.mass_cost hm ((l.margin_small C).sub_const 1))
    (Eventually.of_forall fun j => Finset.sum_le_sum fun e _ => ?_)) (by norm_num)
  have h := (abs_le.mp (l.estimate (M:=M) sp cross j e)).2
  have hw : 0 ≤ l.weight M j e := (len _).nonneg _
  rcases hw.eq_or_lt with h0|hp
  · simpa [←h0] using h
  · have hb : (l.p j).T - s.C ≤ l.bill j e := (l.can j).dear (w j e hp)
    have := l.tLarge j
    dsimp only [margin]
    linear_combination h + (l.weight M j e * (l.p j).T⁻¹) * hb
      - (l.weight M j e) * (inv_mul_cancel₀ (show (l.p j).T ≠ 0 by positivity))

include l in
theorem false [Session.FrameAPI] [Session.Moves] : False := by
  obtain ⟨M,hm,wm⟩ := l.dark
  obtain ⟨ms,fr,w⟩ := l.bright
  obtain ⟨z,same⟩ := l.station sp
  refine (l.dear sp cross hm.clean wm).not_ge (l.num.ok.test fr hm
    (l.balanced hm.clean).ge (fun i => ?_) (l.offset hm.clean).ge)
  rw [pairing_comm,←same M hm,same _ (fr.option i)]
  exact l.cheap sp cross (fr.option i).clean (w i)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab
