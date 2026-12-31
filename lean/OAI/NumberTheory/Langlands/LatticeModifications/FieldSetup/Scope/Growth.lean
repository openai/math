module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Range
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.AdelicHeight

/-! # Archimedean period growth in a thick tier -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Matrix Digit Coil Fr Filter Period
open scoped Matrix.Norms.Operator

attribute [local instance] degreeAPI

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

lemma finite_degree (n : ℕ) :
    ∃ D : Finset ℤ, ∀ {a s} (X : l.Plate a s), X.Thick n → X.degree ∈ D := by
  let c := deg (GeneralLinearGroup.scalar (Fin S.n) ((pTag p).z ^ n))
  let C := ∑ i, (fun _ : S.Emb => c) (S.idxEmb i)
  refine ⟨Finset.Icc (-C) C, ?_⟩
  rintro _ _ X ⟨t,ht,h⟩
  rw [Finset.mem_Icc, ← abs_le,Plate.degree, vertexDeg]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  obtain ⟨a,b⟩ := Plate.clear_iff.mp h (S.idxEmb i)
  rw [abs_le]
  constructor
  · have hh := a.deg_le ht
    rw [deg_mul,deg_one] at hh
    exact neg_le_iff_add_nonneg'.mpr hh
  · simpa only [mul_one] using b.deg_le ht

lemma tower_split (n : ℕ) (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {a s} (X : l.Plate a s), X.Thick n → detNorm X.h = 1 →
      ∀ {u}, ‖u‖ ≤ B → ∀ v,
        MGL.height (MGL.split S.n F (.ofAdd (X.adjust (S.dial u v)))) ≤ r := by
  obtain ⟨D,hD⟩ := l.finite_degree n
  let f := fun (i : D × (S.Leg → Step S.n S.Emb)) (d : S.Dial) =>
    MGL.height (MGL.split S.n F (.ofAdd (logP p * (i.1.val : ℝ) + d.bias i.2)))
  have := S.finite_steps
  have hadd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
  filter_upwards [S.eventually_tower f (fun _ _ => continuous_height.comp
    (continuous_split.comp (hadd.comp (continuous_const.add (S.continuous_bias ..))))) B]
    with r h a s X hx hd u hu v
  rw [Plate.adjust,logDet_eq_one.mpr hd,toAdd_one, neg_zero,zero_add]
  exact h (⟨_, hD X hx⟩,a.step) v u hu


section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] public def bid (x : GL ι ℝ) := max ‖x.val‖ ‖(x⁻¹).val‖

lemma continuous_bid : Continuous (bid (ι := ι)) :=
  Units.continuous_val.norm.max ((Units.continuous_val.comp continuous_inv).norm)

public lemma bid_nonneg (x : GL ι ℝ) : 0 ≤ bid x := by unfold bid; positivity

public lemma bid_inv (x : GL ι ℝ) : bid x⁻¹ = bid x := by simp [bid,max_comm]

public lemma bid_mul (x y : GL ι ℝ) : bid (x*y) ≤ bid x * bid y := by
  refine max_le ((norm_mul_le ..).trans
    (mul_le_mul (le_max_left ..) (le_max_left ..) (norm_nonneg _) (bid_nonneg _))) ?_
  rw [_root_.mul_inv_rev,mul_comm (bid x)]
  exact (norm_mul_le ..).trans
    (mul_le_mul (le_max_right ..) (le_max_right ..) (norm_nonneg _) (bid_nonneg _))

end

def froth (b) (d : S.Dial) :=
  bid (swell (S.Idx b) (.ofAdd (b.elim d.mainScale d.auxR)))

lemma continuous_froth (b v) : Continuous fun x => froth b (S.dial x v) :=
  continuous_bid.comp (continuous_swell.comp (S.continuous_scale ..))

variable [HaveRep]

public lemma bid_rep (S : FieldSetup F) :
    ∃ C ≥ (1 : ℝ), ∀ g, bid (S.infinityW g) ≤ C * MGL.height g := by
  obtain ⟨C,-,h⟩ := S.rep.bound
  refine ⟨max 1 C,le_max_left ..,fun g => le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (MGL.height_pos _).le)⟩
  refine max_le (h g) ?_
  rw [← map_inv,← MGL.height_inv]
  exact h g⁻¹

public lemma bid_growth (n) (B : ℝ) :
    ∃ C > (0 : ℝ), ∀ {a s} (X : l.Plate a s), X.Thick n → detNorm X.h = 1 →
      ∀ {u}, ‖u‖ ≤ B → ∀ v b,
        bid (X.traj (S.dial u v) b).Λ.real ≤ C * MGL.height X.h := by
  obtain ⟨r,hr,hg,hf⟩ := ((eventually_ge_atTop 1).and ((l.tower_split n B).and
    (S.eventually_tower froth continuous_froth B))).exists
  obtain ⟨C,hC,h⟩ := bid_rep S
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r * (C * r), by positivity, ?_⟩
  intro a s X hx hd u hu v b
  rw [mul_assoc,mul_assoc]
  let d := S.dial u v
  specialize hf b v u hu
  cases b with
  | some i =>
    change bid (Plate.auxΛ d i).real ≤ _
    rw [Plate.aux_real,bid_inv]
    exact hf.trans (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hr
        (one_le_height _))))
  | none =>
    change bid (X.mainΛ d).real ≤ _
    rw [X.main_real,bid_inv]
    refine (bid_mul ..).trans (mul_le_mul hf ((h _).trans ?_) (bid_nonneg _) (by positivity))
    refine mul_le_mul_of_nonneg_left ((height_mul_le ..).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (hg X hx hd hu v) (MGL.height_pos _).le

public lemma seed_thick (n) (B : ℝ) {K} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ {a s} (X : l.Plate a s), X.Thick n → detNorm X.h = 1 →
      finite X.h ∈ K → ∀ {u}, ‖u‖ ≤ B → ∀ v b,
        (X.period (S.dial u v) b 0).Thick (C * MGL.height X.h) := by
  obtain ⟨C,hC,h⟩ := l.bid_growth n B
  obtain ⟨D,hD,hh⟩ := l.reserve hK
  refine ⟨C*D,by positivity, ?_⟩
  intro _ _ X hx hd hk _ hu v b
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h X hx hd hu v b)
  rw [mul_right_comm C]
  exact hh X hk _ b h₁ h₂

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
