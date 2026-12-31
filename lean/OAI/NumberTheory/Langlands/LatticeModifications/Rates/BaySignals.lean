module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws

/-!
# Signal score cuts on rectangles
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open EN

variable {G : Geo K} {L M : Lab K}
  {ι : Type} [inst : Fintype ι]

lemma Echo.ext_point {x y : Echo G L} (h : ∀ t, x.point t = y.point t) : x = y := by
  have e : x.variance = y.variance := by rw [x.variance_eq,y.variance_eq,h]
  cases x; cases y; congr; exact funext h

namespace Bays

abbrev signal (L : ι → Lab K) (x : ∀ i, Echo G (L i)) : Echo G (pack L) :=
  RayBeam.pi (.pack L) x

lemma signal_energy (L : ι → Lab K) (x : ∀ i, Echo G (L i)) (m : Micro) :
    (signal L x).energy m = ∑ i, (x i).energy m :=
  Finset.mul_sum ..

lemma signal_peel [DecidableEq ι] (L : ι → Lab K) (x : ∀ i, Echo G (L i)) (i : ι) :
    signal L x =
      ((x i).tens (signal (wing L i) fun j => x j)).push (hatch L i).symm := by
  refine Echo.ext_point fun t => ?_
  exact (push_eq_iff ..).mp ((pivot L i).tens fun j => (x j).point t)

end Bays

variable [BT.AptAPI.{0}] (v : Vocalist A p C)

def tailCut (x : Echo v.geo L) (a : ℝ) : v.vox.cuts L := (v.vox.score x).ge a

namespace tailCut

variable {v} (hv : v.Valid)

include hv

lemma push (g : Gate L M) (x : Echo v.geo L) (a : ℝ) :
    tailCut v (x.push g) a = v.rep.fiber.sub.act g (tailCut v x a) :=
  hv.vocal.score_push ..

lemma tens (x : Echo v.geo L) (y : Echo v.geo M) (a b : ℝ) :
    v.rep.fiber.sub.mul (tailCut v x a) (tailCut v y b) ≤
      tailCut v (x.tens y) (a+b) := by
  change _ ≤ (v.vocal.score _).ge _
  rw [KitRep.sub_mul,hv.vocal.score_tens]
  exact (v.rep.fiber.tensIso L M).sub.monotone (FG.tensor_le_ge ..)

lemma rk_tail (x : Echo v.geo L) (a : ℝ) :
    rk (tailCut v x a) = (ProbabilityTheory.gaussianReal 0
      x.variance.toNNReal).real (Set.Ici a) := by
  rw [← x.speed,← hv.vocal.law,Score.law_real_Ici]; rfl

lemma flat (x : Echo v.geo L) (hx : x.variance = 0) : tailCut v x 0 = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [rk_tail hv,hx,Sb.rk_top, show MeasureTheory.Measure.real _ _ = (1 : ℝ) by simp [MeasureTheory.Measure.real]]
  exact (hv.vocal.length _).le

lemma zero (L : Lab K) : tailCut v (0 : Echo v.geo L) 0 = ⊤ := flat hv _ rfl

lemma tens_left (x : Echo v.geo L) (M : Lab K) (a : ℝ) :
    tailCut v (x.tens (0 : Echo v.geo M)) a = (standard v L M).box (tailCut v x a) ⊤ := by
  refine Eq.symm (eq_of_le_of_rk_ge ?_ ?_)
  · rw [standard_box,← zero hv]
    simpa only [add_zero] using tens hv x (0 : Echo v.geo M) a 0
  rw [Sash.rk_box,Sb.rk_top]
  change _ ≤ _ * len (FG C) (v.rep.fiber.wire M)
  rw [hv.vocal.length,mul_one,rk_tail hv,rk_tail hv,
    show (x.tens (0 : Echo v.geo M)).variance = x.variance from add_zero _]

lemma tens_right (L : Lab K) (x : Echo v.geo M) (a : ℝ) :
    tailCut v ((0 : Echo v.geo L).tens x) a = (standard v L M).box ⊤ (tailCut v x a) := by
  refine Eq.symm (eq_of_le_of_rk_ge ?_ ?_)
  · rw [standard_box,← zero hv]
    simpa only [zero_add] using tens hv (0 : Echo v.geo L) x 0 a
  rw [Sash.rk_box,Sb.rk_top]
  change _ ≤ len (FG C) (v.rep.fiber.wire L) * _
  rw [hv.vocal.length,one_mul,rk_tail hv,rk_tail hv,
    show ((0 : Echo v.geo L).tens x).variance = x.variance from zero_add _]

lemma signal_le (L : ι → Lab K) (x : ∀ i, Echo v.geo (L i)) (a : ι → ℝ) :
    mat v.rep L (fun i => tailCut v (x i) (a i)) ≤ tailCut v (signal L x) (∑ i, a i) := by
  classical
  induction ι, inst using pivot_induction with
  | empty =>
    rw [Fintype.sum_empty,flat hv _ (Fintype.sum_empty _)]
    exact le_top
  | pivot ι i ih =>
    rw [mat_peel _ _ _ i,box,signal_peel _ _ i,push hv,Fintype.sum_eq_add_sum_subtype_ne a i]
    rw [KitRep.sub_act,KitRep.sub_act]
    apply OrderIso.monotone
    refine le_trans ?_ (tens hv _ _ _ _)
    rw [KitRep.sub_mul, KitRep.sub_mul]
    exact OrderIso.monotone _ (Sb.tensor_mono le_rfl
      (ih (wing L i) (fun j => x j) (fun j => a j)))

end tailCut

namespace Bays

open Classical

/-- Single active bank. -/
def only (L : ι → Lab K) (i : ι) (x : Echo G (L i)) : ∀ i, Echo G (L i) :=
  Function.update 0 i x

lemma only_self (L : ι → Lab K) (i : ι) (x : Echo G (L i)) : only L i x i = x :=
  Function.update_self ..

lemma only_ne (L : ι → Lab K) {i j} (x : Echo G (L i)) (h : j ≠ i) :
    only L i x j = 0 := Function.update_of_ne h _ _

lemma signal_zero (L : ι → Lab K) : signal (G := G) L 0 = 0 :=
  Echo.ext_point fun _ => tensPi_zero ..

lemma tail_only (hv : v.Valid) (L : ι → Lab K) (i : ι) (x : Echo v.geo (L i)) (c : ℝ) :
    tailCut v (signal L (only L i x)) c = cyl v.rep L i (tailCut v x c) := by
  rw [signal_peel _ _ i, only_self,
    show (fun j : PivotTail i => only L i x j) = 0 from funext fun j => only_ne _ _ j.prop,
    signal_zero,tailCut.push hv,tailCut.tens_left hv,cyl_head,box,standard_box]

lemma energy_only (L : ι → Lab K) (i : ι) (x : Echo G (L i)) (m : Micro) :
    (signal L (only L i x)).energy m = x.energy m := by
  rw [signal_energy,Fintype.sum_eq_add_sum_subtype_ne _ i, only_self]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun j _ => ?_)
  rw [only_ne _ _ j.prop]; exact mul_zero _

end Bays

variable {v}

lemma Bond.mat (hv : v.Valid) (L : ι → Lab K) {x : ∀ i, Echo v.geo (L i)}
    {s : PartsCut v.rep L} {a : ι → ℝ}
    (h : ∀ i, Bond v m (x i) (a i) (s i)) :
    Bond v m (signal L x) (∑ i, a i) (Bays.mat v.rep L s) := by
  rw [Bond,signal_energy,Finset.sum_div,← Finset.sum_add_distrib]
  exact (v.rep.fiber.mono _ h).trans (tailCut.signal_le hv ..)

lemma Bond.push (hv : v.Valid) {x : Echo v.geo L} {a : ℝ} {s : v.vox.cuts L}
    (g : Gate L M) (h : Bond v m x a s) :
    Bond v m (x.push g) a (v.rep.fiber.sub.act g s) := by
  change _ ≤ tailCut v (x.push g) _
  rw [tailCut.push hv,KitRep.sub_act, KitRep.sub_act]
  exact OrderIso.monotone _ h

namespace Vault

variable (r : Vault A h m B) (v : Vocalist A p C)

abbrev pool (x : r.w.Songs h p) : Echo v.geo r.work := signal _ (r.echo v x)

def value := ∑ i, tag B (r.energy v i)

lemma quota_value : quota m (r.value v) = r.weight v := by
  unfold quota value
  rw [Finset.mul_sum, Real.exp_sum]
  rfl

variable {r v}

lemma Valid.bond (h : r.Valid v) {x} (hx : r.Test v x) :
    Bond v m (r.pool v x) (r.value v) (r.cache v x) :=
  Bond.mat h.singer _ (fun i => slip_bond B (h.tunes hx i))

lemma Valid.energy (h : r.Valid v) {x} (hx : r.Test v x) :
    (r.pool v x).energy m ≤ B^4 := by
  rw [pool, signal_energy]
  refine (Finset.sum_le_sum fun i _ => (h.tunes hx i).le.trans (h.size i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul, Finset.card_univ,Fintype.card_option]
  push_cast
  have hb : 4 ≤ B := by linarith [h.cash.lo]
  have : (Fintype.card r.g.Color : ℝ)+1 ≤ B^2 := by nlinarith [h.count]
  rw [show (4:ℕ) = 2+2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
