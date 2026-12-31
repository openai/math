module

public import OAI.NumberTheory.Langlands.PolygonStatement
public import OAI.NumberTheory.Langlands.WDPurity

import OAI.NumberTheory.Langlands.PolygonGrades
import OAI.NumberTheory.Langlands.WD.Grade
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Spectral
import OAI.NumberTheory.Langlands.WeilRepresentationWeights
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Contact cuts in the pure case

Complex exponents then exactly read off the monodromy filtration (without
any polygon hypothesis).
-/

open OAI.NumberTheory.Langlands.Extensions

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset

variable {R : Type*} [LinearOrder R] [Zero R]
variable {s : Multiset R} {k i : ℕ}

public lemma HasBreak.stat_mem_last (h : s.HasBreak k) (hi : i < s.card) :
    s.orderStat i ∈ s.lastN (s.card - k) ↔ k ≤ i := by
  constructor
  · intro hm
    by_contra! lt
    exact lt_irrefl _ (h.lt (mem_tabulate.mpr ⟨i, by omega, rfl⟩) hm)
  intro le
  exact mem_tabulate.mpr ⟨i-k, by omega, congrArg _ (by omega)⟩

public lemma HasBreak.mem_last_iff (h : s.HasBreak k) (hk : k < s.card)
    {x} (hx : x ∈ s) :
    x ∈ s.lastN (s.card - k) ↔ s.orderStat k ≤ x := by
  obtain ⟨i, hi, rfl⟩ := mem_iff_orderStat.mp hx
  rw [h.stat_mem_last hi]
  exact ⟨fun le ↦ orderStat_mono le hi, fun le ↦ by
    by_contra! lt
    exact ((orderStat_mono (show i ≤ k - 1 by omega) (by omega)).trans_lt
      (h (by omega) hk)).not_ge le⟩


public lemma exists_tail (s : Multiset R) (a : R) :
    ∃ k ≤ s.card, s.HasBreak k ∧ ∀ x ∈ s, x ∈ s.lastN (s.card - k) ↔ a ≤ x := by
  classical
  have ex : ∃ k, k < s.card → a ≤ s.orderStat k :=
    ⟨s.card, fun h ↦ ((lt_irrefl _) h).elim⟩
  let k := Nat.find ex
  have le : k ≤ s.card := Nat.find_min' ex (fun h ↦ ((lt_irrefl _) h).elim)
  have iff (i) (hi : i < s.card) : k ≤ i ↔ a ≤ s.orderStat i :=
    ⟨fun l ↦ (Nat.find_spec ex (l.trans_lt hi)).trans (orderStat_mono l hi),
      fun h ↦ Nat.find_min' ex (fun _ ↦ h)⟩
  have hb : s.HasBreak k := by
    intro hp hk
    have lt : s.orderStat (k - 1) < a :=
      lt_of_not_ge (by rw [← iff _ (by omega)]; omega)
    exact lt.trans_le (Nat.find_spec ex hk)
  refine ⟨k, le, hb, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_iff_orderStat.mp hx
  exact (hb.stat_mem_last hi).trans (iff i hi)

end OAI.NumberTheory.Langlands.Extensions.Multiset


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Analysis.Langlands
open Multiset WeilDegree

variable [LocalWDData]
  {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  {X : FRep (QpBar p) (AbsGal F)}
  {v : FinPlace F} {g : LocalWeil v.Comp} (i : QpBar p →+* ℂ)
  (hg : deg g = 1) {w : ℝ}
  (hp : (X.wd v).Pure w)

include hg hp

local notation "D" => X.wd v
local notation "f" => complexExp v.q i
local notation "L" => X.wdExponents v g i

private lemma exp_of_mem {j x} (h : (j,x) ∈ (D).gradedRoots g) :
    f x = (w - j)/2 := by
  have hx := (D).mem_gradedRoots g j x |>.mp h
  have hn := (hp j).hasNorm ((D).openKer_gr j) hx
  have eq : q (LocalWeil v.Comp) = v.q := v.resCard_comp
  rw [eq, hg, Int.cast_one, one_mul] at hn
  change HasAllNorm _ _ at hn
  exact complexExp_of_norm_eq (by exact_mod_cast v.one_lt_q) (hn.map i).norm

public lemma exponents_pure :
    L = (D).grades.map (fun j : ℤ ↦ (w - j)/2) := by
  rw [FRep.wdExponents, ← (D).roots_map g, ← (D).grade_map g, map_map, map_map]
  exact map_congr rfl fun _ ht ↦ exp_of_mem i hg hp ht


private lemma fil_cut (j : ℤ) :
    cut ((D).r.ρ g) (fun x ↦ (w - j)/2 ≤ f x) = (D).fil j := by
  let S := (D).filSub j
  let u := (D).r.subtype S
  have e : LinearMap.range u.toLinearMap = (D).fil j :=
    S.toSubmodule.range_subtype
  rw [← e]
  refine (range_eq_cut (((D).r.sub S).ρ g) _ _ u.toLinearMap
    (u.comm g) ((D).r.subtype_injective S) ?_).symm
  change ((D).r.sub ((D).filSub j)).roots g = ((D).r.roots g).filter _
  rw [← (D).gradedRootsCDF g, ← (D).roots_map g, filter_map]
  congr 1
  refine filter_congr (fun ⟨n,x⟩ h ↦ ?_)
  change n ≤ j ↔ (w - j)/2 ≤ f x
  rw [exp_of_mem i hg hp h, div_le_div_iff_of_pos_right (by norm_num),
    sub_le_sub_iff_left, Int.cast_le]

private lemma upper_fil (j : ℤ) (k : ℕ)
    (h : ∀ l ∈ L, l ∈ (L).lastN (X.dim - k) ↔ (w - j)/2 ≤ l) :
    X.wdUpper v g i k = (D).fil j := by
  rw [← fil_cut i hg hp]
  exact cut_congr _ fun x hx ↦ h _ (mem_map_of_mem _ hx)


public lemma pure_fil (hc : (L).card = X.dim) (k : ℕ) (hb : (L).HasBreak k) :
    ∃ j : ℤ, X.wdUpper v g i k = (D).fil j ∧
      (k < X.dim → (j : ℝ) = w - 2 * (L).orderStat k) := by
  by_cases hk : k < (L).card
  · have hm := orderStat_mem hk
    nth_rw 1 [exponents_pure i hg hp] at hm
    obtain ⟨j, _, ej⟩ := mem_map.mp hm
    refine ⟨j, upper_fil i hg hp j k (fun l hl ↦ ?_), fun _ ↦ by linarith⟩
    rw [ej, ← hc]
    exact hb.mem_last_iff hk hl
  · refine ⟨-((D).r.dim : ℤ), ?_, fun _ ↦ by omega⟩
    rw [(D).fil_low le_rfl, FRep.wdUpper, show X.dim - k = 0 by omega, lastN_zero]
    simp

public lemma pure_fil_cover [PeriodRings] (hc : (L).card = X.dim)
    (he : L = X.meanHT) (j : ℤ) :
    ∃ k : X.contacts v g i, X.wdUpper v g i k = (D).fil j := by
  obtain ⟨k, hk, hb, h⟩ := exists_tail L ((w - j)/2)
  rw [hc] at h hk
  exact ⟨⟨k, hk, hb, by rw [he]⟩, upper_fil i hg hp j k h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

