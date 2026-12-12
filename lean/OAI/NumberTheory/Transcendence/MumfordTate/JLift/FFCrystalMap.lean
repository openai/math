module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFEval
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Mapping out of the PD envelope

* Construction from a bound on ξ.
* Topological generation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

local notation "C" => BT p O ⊤
local notation "V" => AC p O


open IsUltrametricDist (norm_add_le_max)
open PadicComplex

/-- AC generated topologically, additively, by the divided powers. -/
lemma unit_induction (e : Cyclo p O) (P : C → Prop) (closed : IsClosed {x | P x})
    (term : ∀ i a, P (BT.of ⊤ a * BT.inc (PD.γ ⊤ ⊤ e i)))
    (add : ∀ x y, P x → P y → P (x+y)) (x : C) (hx : ‖x‖ ≤ 1) : P x := by
  apply closed.closure_subset
  obtain ⟨a,rfl⟩ := (BT.unit_ball _).mp hx
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p:=p))
  let d := PD.seq ⊤ ⊤ e
  obtain ⟨b,hb,h⟩ := d.mem_near.mp ((PD.model ⊤ ⊤ e).near_zero a n)
  refine ⟨BT.inc b, ?_, by rw [dist_eq_norm, ← map_sub]; exact ((BT.norm_dvd _ _).mpr h).trans_lt hn⟩
  refine d.band_induction (P:=fun b _ => P (BT.inc b)) (by simpa using term 0 0) ?_ ?_ hb
  · intro i _ _ a
    rw [PD.term,map_mul,BT.inc_of]
    exact term i a
  · intro x y _ _ hx hy
    rw [map_add]; exact add _ _ hx hy

lemma bt_fac (e : Cyclo p O) (i : ℕ) :
    BT.inc (PD.γ ⊤ ⊤ e i) =
      (i.factorial : ℚ_[p])⁻¹ • BT.of ⊤ (Ainf.ξ e ^ i) := by
  rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero),Algebra.smul_def,map_natCast,
    ← BT.inc_of, ← map_natCast BT.inc,← map_mul,PD.γ_fac,map_pow (PD.of ..)]

lemma bt_induction (P : C → Prop) (closed : IsClosed {x | P x})
    (of : ∀ a, P (BT.of ⊤ a))
    (smul : ∀ (c : ℚ_[p]) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) (x : C) : P x := by
  obtain ⟨c,a,rfl,_⟩ := BT.norm_exists x
  refine smul _ _ (unit_induction (eps p) P closed ?_ add _ (BT.norm_inc_le a))
  intro i b
  rw [bt_fac,mul_smul_comm,← map_mul]
  exact smul _ _ (of _)

lemma bt_ext {Y : Type*} [NormedCommRing Y] [Algebra ℚ_[p] Y]
    (f g : C →ₐ[ℚ_[p]] Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f (BT.of ⊤ a) = g (BT.of ⊤ a)) (x) : f x = g x :=
  bt_induction _ (isClosed_eq hf hg) h
    (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy]) x

/-! ## Lifting -/

variable (Y : Type*) [NormedCommRing Y] [NormOneClass Y] [IsUltrametricDist Y]

private def unitBall : Subring Y where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0:Y)‖ ≤ 1 by simp
  one_mem' := show ‖(1:Y)‖ ≤ 1 by simp
  add_mem' := fun hx hy => (norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' := fun hx => (norm_neg _).trans_le hx
  mul_mem' := fun hx hy => (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

variable {Y} [NormedAlgebra ℚ_[p] Y] [CompleteSpace Y]

-- As for PA.whole_int.
private lemma whole : Whole (p : unitBall Y) := by
  have cl : IsClosed (unitBall Y : Set Y) := isClosed_le continuous_norm continuous_const
  have := cl.completeSpace_coe
  have pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p:=p))
  have dvd (n : ℕ) (x : unitBall Y) :
      (p : unitBall Y)^n ∣ x ↔ ‖x‖ ≤ ‖(p : ℚ_[p])‖^n := by
    have f (a : unitBall Y) :
        ((p^n * a : unitBall Y) : Y) = ((p : ℚ_[p])^n) • (a : Y) := by
      rw [Algebra.smul_def,map_pow,map_natCast]; rfl
    change _ ↔ ‖(x:Y)‖ ≤ _
    constructor
    · rintro ⟨a,rfl⟩
      rw [f,norm_smul,norm_pow]; exact mul_le_of_le_one_right (by positivity) a.prop
    · intro hx
      have b : ‖((p : ℚ_[p])^n)⁻¹ • (x : Y)‖ ≤ 1 := by
        rw [norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity),mul_one]; exact hx
      exact ⟨⟨_,b⟩,Subtype.ext ((f _).trans (smul_inv_smul₀ (pow_ne_zero _ pn) _)).symm⟩
  constructor
  · exact fun {x} hx => norm_le_zero_iff.mp (ge_of_tendsto' t (fun n => (dvd n x).mp (hx n)))
  · intro a ha
    have d n m (h : n ≤ m) : ‖a m - a n‖ ≤ ‖(p : ℚ_[p])‖^n :=
      (dvd ..).mp (PA.chain a ha h)
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
      (show CauchySeq a from cauchySeq_of_le_tendsto_0' _ (fun n m h => by rw [dist_comm,dist_eq_norm]; exact d n m h) t)
    exact ⟨x,fun n => (dvd ..).mpr (le_of_tendsto
      (hx.sub_const (a n)).norm ((eventually_ge_atTop n).mono (d n)))⟩

private lemma ac_lift (f : B →+* Y) (hf : ∀ a, ‖f a‖ ≤ 1)
    (e : Cyclo p O) (he : ‖f (Ainf.ξ e)‖ ≤ expRadius p) :
    ∃ g : V →+* Y, (∀ x, ‖g x‖ ≤ 1) ∧ ∀ a, g (PD.of ⊤ ⊤ a) = f a := by
  let t := f (Ainf.ξ e)
  let c (i : ℕ) := (i.factorial : ℚ_[p])⁻¹
  have hb i : ‖c i • t^i‖ ≤ 1 := by
    unfold c
    have ne : (i.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ne),mul_one]
    exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) he _).trans
      ((pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le (Nat.sub_le i 1)).trans
        (LogTheory.le_norm_factorial p _ i)))
  have cm i j : c i * c j = (i+j).choose i * c (i+j) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at h
    have h' : ((i+j).factorial : ℚ_[p]) = (i+j).choose i * i.factorial * j.factorial := by
      exact_mod_cast h.symm
    have ne (k : ℕ) : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    unfold c
    field_simp [ne]
    rw [h']; ring
  let d : DivSeq (Ainf.ξ e) (unitBall Y) := {
    base := f.codRestrict _ hf
    g := fun i => ⟨_, hb i⟩
    zero := Subtype.ext (show c 0 • t^0 = 1 by simp [c])
    one := Subtype.ext (show c 1 • t^1 = t by simp [c])
    mul := fun i j => Subtype.ext (show (c i • t^i) * (c j • t^j) =
        (i+j).choose i * (c (i+j) • t^(i+j)) by
      rw [smul_mul_smul_comm,cm,← pow_add,mul_smul,Algebra.smul_def,map_natCast]) }
  obtain ⟨g,hg⟩ := (PD.model ⊤ ⊤ e).exists_lift
    (show d.Target p ⊤ ⊤ from ⟨whole,by simp,by simp⟩)
  exact ⟨(unitBall Y).subtype.comp g, fun x => (g x).prop,
    fun a => congrArg Subtype.val (hg.base a)⟩

lemma bt_lift (f : B →+* Y) (hf : ∀ a, ‖f a‖ ≤ 1)
    (e : Cyclo p O) (he : ‖f (Ainf.ξ e)‖ ≤ expRadius p) :
    ∃ g : C →ₐ[ℚ_[p]] Y, Continuous g ∧ (∀ x, ‖g x‖ ≤ ‖x‖) ∧ ∀ a, g (BT.of ⊤ a) = f a := by
  obtain ⟨j,hj,h⟩ := ac_lift f hf e he
  have hp : IsUnit (j p) := by rw [map_natCast]; exact PA.qp_unit p _
  let g := BT.inversion.lift j hp
  have hg x : g (BT.inc x) = j x := BT.inversion.lift_of ..
  have hc : Continuous g := by
    apply continuous_of_continuousAt_zero g
    refine Metric.continuousAt_iff.mpr (fun ε hε => ?_)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p:=p))
    have ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero
    refine ⟨_,pow_pos (norm_pos_iff.mpr ne) n, fun {x} hx => ?_⟩
    rw [dist_zero_right, ← norm_pow] at hx
    obtain ⟨a,rfl⟩ := (BT.norm_ball ..).mp hx.le
    rw [map_zero,dist_zero_right,Algebra.smul_def,map_pow,map_natCast,map_mul,map_pow,map_natCast,
      hg, ← map_natCast (algebraMap ℚ_[p] Y), ← map_pow, ← Algebra.smul_def,norm_smul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hj a)).trans_lt hn
  let G : C →ₐ[ℚ_[p]] Y := { g with commutes' := qp_comm p g hc }
  refine ⟨G,hc,BT.contraction G.toLinearMap (fun a => ?_), fun a => ?_⟩
  · change ‖g _‖ ≤ _; rw [hg]; exact hj a
  · change g _ = _; rw [← BT.inc_of,hg,h]

end OAI.NumberTheory.Transcendence.FF.Construction
