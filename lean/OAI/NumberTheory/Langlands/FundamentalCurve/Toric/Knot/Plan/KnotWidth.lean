module

import OAI.NumberTheory.Langlands.PlacesBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearMat

/-!
# Picker matrices at scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open OC Filter

structure Plan (l : Lens) where
  g : Kit l.n
  w : ℕ

namespace Plan

variable {l : Lens} (p : Plan l)

def y := p.g.d*l.f + (l.n.factorial : ℝ)*p.w

lemma depth (l : Lens) : 0 < l.f :=
  mul_pos (by have := l.big; positivity) l.pos

lemma long : l.h ≤ p.y := by
  have hn := l.big
  have hf : l.h ≤ l.f := le_mul_of_one_le_left l.pos.le (by exact_mod_cast (show 1 ≤ l.n by omega))
  have hd : (1:ℝ) ≤ p.g.d := by
    exact_mod_cast ((show 1 ≤ l.n by omega).trans p.g.ge)
  exact hf.trans ((le_mul_of_one_le_left (depth l).le hd).trans (le_add_of_nonneg_right (by positivity)))

variable (s : Scale)

lemma fits : ∀ᶠ i in s.U,
    Fit p.g (wid s i p.y) (wid s i l.f) (wid s i p.w)
      (wid s i (p.w-l.f)) (wid s i l.h) := by
  have hf := (depth l).le
  have hw := Nat.cast_nonneg (α := ℝ) p.w
  filter_upwards [wid_mul_nat s l.pos.le l.n, wid_mul_nat s hf p.g.d,
    wid_mul_nat s hw l.n.factorial,
    wid_add s (mul_nonneg (Nat.cast_nonneg p.g.d) hf)
      (mul_nonneg (Nat.cast_nonneg l.n.factorial) hw),
    wid_sub s p.w hf] with i size fee fac add chop
  exact ⟨size, by rw [y,add,fee,fac], chop⟩


variable {F E : LField}

def passM (F : LField) : Mat (line s p.y) (line s p.w) F :=
  fun i => pass l.n _ (wid s i l.f) _

def chopM (F : LField) : Mat (line s p.w) (line s (p.w-l.f)) F :=
  linM s p.w (p.w-l.f) (1,1) l.f

def sendM (F : LField) (a : l.Row) : Mat (plane s p.y l.f) (plane s (p.w-l.f) l.f) F :=
  fun i => send p.g _ _ _ (wid s i l.h) a

lemma pass_map (σ : F →+* E) : (p.passM s F).map σ = p.passM s E :=
  funext fun _ => map_pass σ

lemma send_map (σ : F →+* E) (a) : (p.sendM s F a).map σ = p.sendM s E a :=
  funext fun _ => map_send p.g a σ

lemma pass_rank :
    ∀ᶠ i in s.U, (p.passM s F i).rank = Fintype.card ((line s p.w).basis i) := by
  filter_upwards [p.fits s] with i hi
  exact selector_rank (slot l.n (wid s i l.f) ∘ Fin.val) Fin.val
    ((slot_inj ..).comp Fin.val_injective)
    (fun j => ⟨⟨_,hi.slot_lt j⟩,rfl⟩)

lemma pass_paid : Paid (p.passM s F) 0 := by
  refine paid_one rfl (fun v i y x => ?_)
  rw [passM, pass, Matrix.of_apply]
  split <;> simp

lemma chop_fair : FairCost (p.chopM s F) := fair_lin _


private lemma cap (z : ℤ) {u : ℕ} (h : z.natAbs ≤ 2^u) :
    ‖z‖ ≤ Real.exp u := by
  have hz : ‖z‖ = (z.natAbs : ℝ) := by simp [Int.norm_eq_abs]
  rw [hz, ← mul_one (u:ℝ), Real.exp_nat_mul]
  refine le_trans (Nat.cast_le.mpr h) ?_
  push_cast
  gcongr
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

lemma send_fair (a : l.Row) : FairCost (p.sendM s F a) := by
  have fin (v : FinPlace F) i y x : v.toPlace.abv (p.sendM s F a i y x) ≤ 1 :=
    (v.isNonarchimedean.apply_intCast_le_one (by simp) (by simp) (by simp))
  refine ⟨archFee (p.g.d*l.f), rfl, archFee_finite _,
    Place.eventually_iff_finite.mpr (.of_forall fin), ?_⟩
  rintro (v|v) t ht
  · change 0 < t at ht
    exact .of_forall fun i y x => (fin v i y x).trans (Real.one_le_exp (by positivity))
  · have lim := (wid_tends s (depth l).le).const_mul (p.g.d:ℝ)
    filter_upwards [p.fits s, lim.eventually (gt_mem_nhds ht)] with i fit hi y x
    rw [sendM, send, Matrix.of_apply, Place.abv_infinite, v.map_intCast]
    refine (cap _ (fit.strand_bound ..)).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_mul, ← div_le_iff₀ (Nat.cast_pos.mpr (s.K_pos i)), mul_div_assoc]
    exact le_of_lt hi


open ArithmeticIntersections.Toric (DyadRoot)

variable {z : DyadRoot}

lemma unit_power (hz : DyadRoot.Over z F) {j : ℕ} (hj : DyadRoot.Over (z^j) F) :
    unitAt F (z^j) = unitAt F z ^ j :=
  F.emb.injective (by simp [unitAt, hz.emb_eval', hj.emb_eval'])

lemma cycle (hz : DyadRoot.Over z F) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ i in s.U, unitAt F z ^ wid s i b = 1 := by
  obtain ⟨m,hm⟩ := DyadRoot.exists_mem_grid z
  let d : ℕ := 2^m
  have hd : (0:ℝ) < d := by unfold d; positivity
  filter_upwards [wid_mul_nat s (div_nonneg hb hd.le) d] with i eq
  rw [mul_div_cancel₀ _ hd.ne'] at eq
  apply F.emb.injective
  rw [map_pow, unitAt, hz.emb_eval', map_one, eq, pow_mul, show
    DyadRoot.eval z ^ d = 1 from DyadRoot.mem_grid_iff.mp hm, one_pow]

end Plan
end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
