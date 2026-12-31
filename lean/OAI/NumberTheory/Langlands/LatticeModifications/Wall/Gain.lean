module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieWeight
import Mathlib.Tactic.Module

/-!
# Chunk prices on walls / III. Earning on a coupon

Paper 4, pressure saturation. Energy credits for reservation tips
and also the cruder (factor `dim + 1`) one-step guarantee.

We give the worksheet estimate directly for crops and in physical units,
to also cover localized uses with gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop
open AG
variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {c : M.Crop}
variable {L H : EPicR M.special.gd} {d e : VDivR M.param}
variable {t r u : ℝ}

/-- Energy lower bound using just the right endpoint's charge. -/
lemma Honest.delta_right (hc : c.Honest)
    (a : L - M.cl d ∈ M.special.gd.weak)
    (b : L - M.cl e ∈ M.special.gd.weak)
    (pay : ∀ i, 0 ≤ t * (c.row i).eval (e-d))
    (s : Finset c.ι)
    (hit : ∀ i ∈ s, r ≤ t * (c.row i).eval (e-d)) :
    r * ∑ i ∈ s, c.load (L - M.cl e) i ≤
      c.delta t L d e * (c.dim + 1 : ℝ) := by
  rw [delta,div_mul_cancel₀ _ (by positivity)]
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  · rw [Nat.sub_self,List.replicate_zero,List.nil_append,Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_nonneg (pay i) (hc.load_nonneg (mild_of_weak b _))))
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hit i hi)
      (hc.load_nonneg (mild_of_weak b _))
  · intro k _
    refine Finset.sum_nonneg fun i _ => mul_nonneg (pay i) (hc.positive ?_ i)
    intro x hx
    rcases List.mem_append.mp hx with h|h <;> rw [(List.mem_replicate.mp h).2]
    · exact a
    · exact b

lemma Honest.delta_nn (hc : c.Honest)
    (a : L - M.cl d ∈ M.special.gd.weak)
    (b : L - M.cl e ∈ M.special.gd.weak)
    (pay : ∀ i, 0 ≤ t * (c.row i).eval (e-d)) :
    0 ≤ c.delta t L d e := by
  have h := hc.delta_right a b pay ∅ (r := 0) (by simp)
  rw [zero_mul] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

/-- Energy lower bound through a reference charge.
Domination is only tested on selected rows at their centers. -/
lemma Detailed.delta_dom (hc : c.Detailed)
    (a : L - M.cl d ∈ M.special.gd.weak)
    (b : L - M.cl e ∈ M.special.gd.weak)
    (pay : ∀ i, 0 ≤ t * (c.row i).eval (e-d))
    (s : Finset c.ι)
    (hit : ∀ i ∈ s, r ≤ t * (c.row i).eval (e-d))
    (weak : H ∈ M.special.gd.weak) (un : 0 ≤ u)
    (dom : ∀ i ∈ s, ∀ x, Space.ptMap M.spIncl x = (c.row i).center →
      L - M.cl d - u • H ∈ M.special.gd.weakAt x ∧
      L - M.cl e - u • H ∈ M.special.gd.weakAt x) :
    r * u^c.dim * ∑ i ∈ s, c.load H i ≤ c.delta t L d e := by
  rw [delta,le_div_iff₀ (by positivity), mul_comm _ ((c.dim:ℝ)+1)]
  have con (x : ℝ) : ((c.dim:ℝ)+1) * x = ∑ _k ∈ Finset.range (c.dim+1), x := by simp
  rw [con]
  refine Finset.sum_le_sum fun k hk => ?_
  let xs := List.replicate (c.dim-k) (L - M.cl d) ++ List.replicate k (L - M.cl e)
  have cases0 (B) (h : B ∈ xs) : B = L - M.cl d ∨ B = L - M.cl e :=
    (List.mem_append.mp h).imp (fun m => (List.mem_replicate.mp m).2)
      (fun m => (List.mem_replicate.mp m).2)
  have xsW : ∀ B ∈ xs, B ∈ M.special.gd.weak := by
    intro B h; rcases cases0 B h with rfl|rfl <;> assumption
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_nonneg (pay i) (hc.toHonest.positive xsW i)))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  apply mul_le_mul (hit i hi) _ (mul_nonneg (pow_nonneg un _) (hc.toHonest.load_nonneg
    (mild_of_weak weak _))) (pay i)
  refine hc.massLower (mild_of_weak weak _) un (fun _ m => mild_of_weak (xsW _ m) _) ?_ ?_
  · intro B h x e'
    rcases cases0 B h with rfl|rfl
    · exact (dom i hi x e').1
    · exact (dom i hi x e').2
  · simpa only [xs,List.length_append,List.length_replicate] using
      (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon
open Insertion AG Farm Filter

variable {Z J C : Type*} [Fintype J] [Fintype C] [Nonempty C]
variable {R : Roster} {S : Shape R}
variable {F : Forge Z J C}

/-- Claimed charge in energy units; detail needed only on the crop
used. The small parameter for tips need not be rational. -/
structure Book (q : F.Coupon) (D : Till S Z) (L : J → D.Horizon) (M : D.Horizon)
    (i : D.Stage) : Prop where
  gain (c : (D.farm i).Crop) (hc : c.Detailed)
    (s : Finset c.ι) (hs : ∀ r ∈ s, q.Eligible (D.look i (c.row r)))
    {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ 1 - δ - δ^2) :
    t * D.money * (δ * q.κ * (1 - δ - δ^2)^c.dim * ∑ r ∈ s, c.load (F.weight D L i) r) ≤
      c.delta t (M i) (D.fee i (q.tip.lower δ)) (D.fee i (q.tip.upper δ))
  simple (c : (D.farm i).Crop) (hc : c.Detailed)
    (s : Finset c.ι) (hs : ∀ r ∈ s, q.Eligible (D.look i (c.row r)))
    {t : ℝ} (ht : 0 ≤ t) :
    t * D.money * q.κ * ∑ r ∈ s, c.load (F.weight D L i) r ≤
      c.delta t (M i) (D.fee i q.tip.shallow) (D.fee i q.apex) * (c.dim + 1 : ℝ)

variable {q : F.Coupon} {D : Till S Z} {L : J → D.Horizon} {τ : ℝ}
variable {M : D.Horizon}

lemma Good.lower_upper (g : q.Good D L M) (a : F.Good D L τ) (h : D.Good)
    {δ} (cash : Till.Cash δ) (lo : 0 ≤ δ) (hi : 0 ≤ 1 - δ - δ^2) :
    D.Gold M (q.tip.lower δ) ∧ D.Gold M (q.tip.upper δ) := by
  have sq : Till.Cash (δ^2) := by rw [sq]; exact cash.mul cash
  have base := (g.apex.smul ((Till.Cash.one.sub cash).sub sq) hi).add
    ((g.deep a h).smul sq (sq_nonneg _))
  have e : M = (1 - δ - δ^2) • M + δ^2 • M + δ • M := by
    rw [← add_smul,sub_add_cancel,← add_smul,sub_add_cancel,one_smul]
  rw [e]
  exact ⟨base.add ((g.shallow a h).smul cash lo), base.add (g.apex.smul cash lo)⟩

private lemma residual {i : D.Stage}
    (ap : M i - D.fc i q.apex ∈ (D.farm i).special.gd.weak)
    (dp : M i - D.fc i q.tip.deep ∈ (D.farm i).special.gd.weak)
    {x} (xp : M i - D.fc i x ∈ (D.farm i).special.gd.weak)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : 0 ≤ 1 - δ - δ^2) :
    let u := 1 - δ - δ^2
    let f := u • q.apex + δ^2 • q.tip.deep + δ • x
    M i - D.fc i f ∈ (D.farm i).special.gd.weak ∧
    M i - D.fc i f - u • (M i - D.fc i q.apex) ∈ (D.farm i).special.gd.weak := by
  intro u f
  have e : M i - D.fc i f =
      u • (M i - D.fc i q.apex) +
        (δ^2 • (M i - D.fc i q.tip.deep) + δ • (M i - D.fc i x)) := by
    unfold f
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    unfold u
    module
  rw [e,add_sub_cancel_left]
  have rest := add_mem (PointedCone.smul_mem _ (sq_nonneg δ) dp)
    (PointedCone.smul_mem _ lo xp)
  exact ⟨add_mem (PointedCone.smul_mem _ hi ap) rest,rest⟩

lemma Good.book (g : q.Good D L M) (a : F.Good D L τ) (h : D.Good) :
    ∀ᶠ i in D.filter, q.Book D L M i := by
  have sh := g.shallow a h
  filter_upwards [g.toBudget.claim a h,g.apex.global h,sh.global h,(g.deep a h).global h,
      g.apex.paid.fee h, sh.paid.fee h] with i claim ap sp dp ae se
  let A := M i - D.fc i q.apex
  let diff := D.fee i q.apex - D.fee i q.tip.shallow
  have nonneg (y : D.Arc i) : 0 ≤ y.eval diff := by
    unfold diff
    rw [map_sub, ae.2 y,se.2 y, ← mul_sub]
    exact mul_nonneg h.money_pos.le (sub_nonneg.mpr (q.offer_le _ _))
  have hit (y : D.Arc i) (hy : q.Eligible (D.look i y)) : D.money * q.κ ≤ y.eval diff := by
    unfold diff
    rw [map_sub,ae.2 y,se.2 y,← mul_sub]
    exact mul_le_mul_of_nonneg_left hy.hit h.money_pos.le
  constructor
  · intro c hc s hs t ht δ lo hi
    obtain ⟨b,b'⟩ := residual ap dp sp lo hi
    obtain ⟨p,p'⟩ := residual ap dp ap lo hi
    let hiT := q.tip.upper δ
    let loT := q.tip.lower δ
    have e (r) :
        (c.row r).eval (D.fee i hiT - D.fee i loT) = δ * (c.row r).eval diff := by
      unfold hiT loT
      rw [← map_sub,Tip.difference,map_smul,map_smul,map_sub]; rfl
    have energy :=
      hc.delta_dom (L := M i) (d := D.fee i loT) (e := D.fee i hiT) (t := t)
        (r := t * (δ * (D.money * q.κ))) b p
        (fun r => mul_nonneg ht (by rw [e]; exact mul_nonneg lo (nonneg _))) s
        (fun r hr => mul_le_mul_of_nonneg_left
          (by rw [e]; exact mul_le_mul_of_nonneg_left (hit _ (hs r hr)) lo) ht)
        ap hi fun _ _ x _ =>
          ⟨GD.mem_weak_iff.mp b' x,GD.mem_weak_iff.mp p' x⟩
    refine le_trans ?_ energy
    calc
      _ ≤ t * D.money * (δ * q.κ * (1 - δ - δ^2)^c.dim * ∑ r ∈ s, c.load A r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r hr => claim c hc r (hs r hr))
          (mul_nonneg (mul_nonneg lo g.nonneg) (pow_nonneg hi _)))
          (mul_nonneg ht h.money_pos.le)
      _ = _ := by unfold A; ring
  · intro c hc s hs t ht
    refine le_trans ?_ (hc.toHonest.delta_right (L := M i) (r := t * (D.money * q.κ)) sp ap
      (fun r => mul_nonneg ht (nonneg _)) s
      (fun r hr => mul_le_mul_of_nonneg_left (hit _ (hs r hr)) ht))
    rw [mul_assoc t D.money q.κ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => claim c hc r (hs r hr))
      (mul_nonneg ht (mul_nonneg h.money_pos.le g.nonneg))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon
