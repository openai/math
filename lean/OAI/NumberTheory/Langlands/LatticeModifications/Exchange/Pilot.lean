module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Watermark
import Mathlib.RingTheory.WittVector.InitTail

/-!
# Pilot vector in the model solution

For a center chart, construct an integral vector representing the desired
transported flag in `α`-residue. Choose a pivot at a special prime, and prepare
a pruned vector in the same residue whose pivot element allows controlled inversion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Langlands

open Langlands.AG
open _root_.WittVector (constantCoeff teichmuller)
open Gauge (matrix)
open Step

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R}
variable {g : Gauge n E (WittVector p R)} {u v : R} {B : Subring (WittVector p R)}

local notation "W" => WittVector p R
local notation "c₀" => constantCoeff
local notation "τ" => teichmuller p

def spill (w : W) := (expand w).choose

lemma pour (w : W) : w = τ (c₀ w) + p * spill w := (expand w).choose_spec

lemma c_spill (w : W) : c₀ (spill w) = w.digit 1 := by
  have e : (p * spill w).digit 1 = c₀ (spill w) :=
    (p_digit_succ _ 0).trans (WittVector.digit_zero_eq _)
  rw [← e]
  apply (powMulEquiv R (p^1)).injective
  rw [powMulEquiv_apply, powMulEquiv_apply, WittVector.digit_pow, WittVector.digit_pow]
  symm
  conv_lhs => rw [pour w]
  rw [WittVector.coeff_add_of_disjoint]
  · simp
  · rintro (_|n)
    · right; rw [← WittVector.digit_zero_eq, p_digit_zero]
    · left; simp

def skim (T : Tile p R) (w : W) := τ (c₀ w) + τ T.t * (T.ea * spill w)

lemma c_skim (T : Tile p R) (w : W) : T.t ∣ c₀ (skim T w) - c₀ w := by
  rw [skim, map_add, c_teich, add_sub_cancel_left, map_mul, c_teich]
  exact dvd_mul_right ..

variable (x y g) in
def Codes (u : R) (X : Fin n → R) : Prop :=
  ∀ i, x.blockPred y.factor y.down i → c₀ (probe y g i) = u * X i

variable (x y g T) in
def pilot (v : R) (X : Fin n → R) (i : Fin n) : W :=
  if x.blockPred y.factor y.down i then
    τ (X i) + τ v * T.ea * spill (probe y g i)
  else τ v * (T.ea - T.eg) * probe y g i

variable (x y T g) in
def Ready (u v : R) : Prop :=
  ∃ X, Codes x y g u X ∧ ∃ j,
    IsUnit (c₀ (pilot x y T g v X j)) ∧ IsUnit (c₀ (skim T (pilot x y T g v X j)))

variable {X : Fin n → R}

lemma c_pilot (ru : IsRegular u) (h : Codes x y g u X) (i) (z)
    (hz : x.blockPred y.factor y.down i → c₀ (probe y g i) = u*z) :
    c₀ (pilot x y T g v X i) =
      if x.blockPred y.factor y.down i then z + v * c₀ T.ea * (probe y g i).digit 1
      else v * c₀ (T.ea - T.eg) * c₀ (probe y g i) := by
  rw [pilot]
  split
  · rename_i hi
    rw [map_add, map_mul, map_mul, c_teich, c_teich, c_spill,
      ru.left ((h i hi).symm.trans (hz hi))]
  · rw [map_mul, map_mul, c_teich]

omit [ZeroCast R p] [PerfectRing R p] in
lemma Chart.codes (chart : Chart x y T g u v) : ∃ X, Codes x y g u X := by
  have k (i) : ∃ z, x.blockPred y.factor y.down i → c₀ (probe y g i) = u*z := by
    by_cases hi : x.blockPred y.factor y.down i
    · simp only [hi, true_implies]
      rw [← dvd_def, ← Ideal.mem_span_singleton, ← chart.span]
      exact Ideal.subset_span (Or.inr ⟨i, hi, probe_map ..⟩)
    · exact ⟨0, fun h => (hi h).elim⟩
  choose X h using k
  exact ⟨X, h⟩

lemma pilot_point (good : T.Good) (chart : Chart x y T g u v)
    (h : Codes x y g u X) {I : Ideal R} (prime : I.IsPrime) (ht : T.t ∈ I) :
    ∃ j, c₀ (pilot x y T g v X j) ∉ I := by
  by_contra! none
  have ru : IsRegular u := left_reg (chart.mul ▸ good.reg_t)
  rw [chart.mul] at ht
  by_cases hv : v ∈ I
  · have le : Ideal.span {u} ≤ Ideal.span {u} * I := by
      apply le_trans (le_of_eq chart.span.symm)
      apply Ideal.span_le.mpr
      rintro _ (rfl | ⟨i, hi, rfl⟩)
      · exact Ideal.mem_span_singleton_mul.mpr ⟨_, hv, chart.mul.symm⟩
      · refine Ideal.mem_span_singleton_mul.mpr ⟨X i, ?_, by rw [probe_map, h i hi]⟩
        change x.blockPred _ _ _ at hi
        specialize none i
        rw [c_pilot ru h _ _ (h i), ite_eq_left hi] at none
        exact (I.add_mem_iff_left (I.mul_mem_right _ (I.mul_mem_right _ hv))).mp none
    obtain ⟨z, hz, ez⟩ := Ideal.mem_span_singleton_mul.mp (le (Ideal.subset_span rfl))
    exact prime.one_notMem (ru.left (ez.trans (mul_one _).symm) ▸ hz)

  · have hu := (prime.mem_or_mem ht).resolve_right hv
    apply prime.ne_top; apply top_unique
    rw [← probe_spans y (Gauge.map c₀ g)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change probe y _ i ∈ I
    rw [probe_map]
    by_cases hi : x.blockPred y.factor y.down i
    · rw [h i hi]; exact I.mul_mem_right _ hu
    specialize none i
    rw [c_pilot ru h _ _ (h i), ite_eq_right hi] at none
    refine (prime.mem_or_mem none).resolve_left (fun hr => prime.ne_top ?_)
    exact I.eq_top_of_isUnit_mem ((prime.mem_or_mem hr).resolve_left hv) (good.unit.map _)

section
variable {S : Type} [CommRing S] [ZeroCast S p] [PerfectRing S p] (f : R →+* S)

omit [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p] in
lemma c_map (w : W) : c₀ (WittVector.map f w) = f (c₀ w) := rfl

lemma spill_map (w : W) : spill (WittVector.map f w) = WittVector.map f (spill w) := by
  have a := congrArg (WittVector.map f) (pour w)
  rw [map_add, WittVector.map_teichmuller, map_mul, map_natCast, ← c_map] at a
  exact p_reg.left (add_left_cancel ((pour _).symm.trans a))

lemma skim_map (w : W) :
    skim (T.map f) (WittVector.map f w) = WittVector.map f (skim T w) := by
  simp only [skim, Tile.map, c_map, spill_map, map_add, map_mul, WittVector.map_teichmuller]

lemma pilot_map (i) :
    pilot x y (T.map f) (Gauge.map (WittVector.map f) g) (f v) (f ∘ X) i =
    WittVector.map f (pilot x y T g v X i) := by
  simp only [pilot, Tile.map, probe_map, spill_map, Function.comp_apply]
  split <;> simp only [map_add, map_mul, map_sub, WittVector.map_teichmuller]

end

lemma local_ready (good : T.Good) (chart : Chart x y T g u v)
    {I : Ideal R} (prime : I.IsPrime) (ht : T.t ∈ I) :
    ∃ a ∉ I, ∀ {S : Type} [CommRing S] [ZeroCast S p] [PerfectRing S p]
      (f : R →+* S), IsUnit (f a) →
      Ready x y (T.map f) (Gauge.map (WittVector.map f) g) (f u) (f v) := by
  obtain ⟨X, h⟩ := chart.codes
  obtain ⟨j, hj⟩ := pilot_point good chart h prime ht
  let w := pilot x y T g v X j
  have hw : c₀ (skim T w) ∉ I := by
    intro hw
    apply hj
    simpa only [sub_sub_cancel] using I.sub_mem hw (I.mem_of_dvd (c_skim T w) ht)
  refine ⟨_, prime.mul_notMem hj hw, ?_⟩
  intro S _ _ _ f hf
  refine ⟨f ∘ X, ?_, j, ?_⟩
  · intro i hi
    rw [probe_map, c_map, h i hi, map_mul]; rfl
  · rw [pilot_map, skim_map, c_map, c_map]
    rw [map_mul] at hf
    exact ⟨isUnit_of_mul_isUnit_left hf, isUnit_of_mul_isUnit_right hf⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
