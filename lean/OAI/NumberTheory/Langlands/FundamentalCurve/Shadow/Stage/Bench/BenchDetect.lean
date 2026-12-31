module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench.Feather.BenchPacks
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Detector

/-!
# Clocks from fresh masks and gates
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms Filter Topology

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}
open scoped Classical

namespace Bench

open Pairing.Detector
variable {B : Stage d} {X : Type} {t : B.Bench X}
  {m : Mask B.Chart} {i : P.I}

private theorem tight (h : t.Feather m i) : Tight m := by
  intro e he a ha
  refine t.sep _ fun x => ?_
  have lim : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine ge_of_tendsto lim (Eventually.of_forall (fun n => ?_))
  rw [← ha n]
  exact (t.rank_mul ..).trans ((h.rank ..).trans (he.2 _))

variable [Nonempty X]

theorem Feather.detector (h : t.Feather m i)
    {a b u v : B.Chart} (huv : a*u+b*v = 1)
    {I} (hi : i ∉ I) (ha : a ∈ B.word I) (hu : u ∈ B.word I) (hv : v ∈ B.word I)
    (haf : t.Affordable (fun x => t.height x a + t.height x u + t.height x v))
    {e} (he : Thin e) :
    ∃ w ∈ B.word (insert i I), ∃ z, (∀ n, z n ∈ B.word (insert i I)) ∧ Detects m a b e w z := by
  have ht x : Height (fun y => y ∈ B.word I) (t.height x) :=
    ⟨one_mem _, mul_mem, add_mem, t.height_one x,
      fun _ => t.nonneg .., fun _ _ => t.mul .., fun _ _ => t.add ..⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hc (j : ℕ) : (1:ℝ) ≤ j+1 := by simp
  refine solve (P := fun y => y ∈ B.word (insert i I)) (tight h) he huv ?_ (fun n => ?_)
  · refine h.mix hi haf _ (shell_disjoint he) _ _ ((ht x₀).geo_mem ha hu hv) hc
      (fun j x => ?_) (shell_sum he)
    rw [mul_comm]
    exact (ht x).f_geo ha hu hv j
  · refine h.mix hi haf _ (shell_disjoint he) _ _ ((ht x₀).beam_mem ha hu n) hc
      (fun j x => ?_) (shell_sum he)
    rw [mul_comm]
    exact ((ht x).f_beam ha hu n j).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (t.nonneg ..)) (zero_le_one.trans (hc _)))

/-- Prepare gates: any sufficiently fresh mask can be used. -/
theorem seed (t : B.Bench X)
    (haf : ∀ a u v, t.Affordable (fun x => t.height x a + t.height x u + t.height x v))
    (g : ℕ → B.Chart) (hcop : ∀ p q, p ≠ q → ∃ u v, g p*u+g q*v = 1) :
    ∃ D : Set P.I, D.Countable ∧ ∀ i ∉ D, ∀ m, t.Feather m i →
      ∃ C : B.ClockSeed, C.clock.r = g ∧ C.clock.mask = m ∧ C.row = i := by
  choose I hI using fun p => (g p).cover
  choose u v huv using hcop
  choose J hJ using fun p q h => (u p q h).cover
  choose K hK using fun p q h => (v p q h).cover
  let L p q h := I p ∪ (J p q h ∪ K p q h)
  let D : Set P.I := (⋃ p, (I p : Set P.I)) ∪ ⋃ p, ⋃ q, ⋃ h, (L p q h : Set P.I)
  have hd : D.Countable :=
    (Set.countable_iUnion (fun _ => (I _).countable_toSet)).union
      (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Finset.countable_toSet _)
  refine ⟨D, hd, fun i hi m hm => ?_⟩
  have det p q (h : p ≠ q) e (he : Thin e) :
      ∃ w ∈ B.word (insert i (L p q h)), ∃ z, (∀ n, z n ∈ B.word (insert i (L p q h))) ∧
        Detects m (g p) (g q) e w z := by
    refine hm.detector (huv p q h) ?_ (B.word_mono Finset.subset_union_left (hI p))
      (B.word_mono (Finset.subset_union_left.trans Finset.subset_union_right) (hJ p q h))
      (B.word_mono (Finset.subset_union_right.trans Finset.subset_union_right) (hK p q h))
      (haf ..) he
    exact fun h' => hi (.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q,
      Set.mem_iUnion.mpr ⟨h,h'⟩⟩⟩))
  refine ⟨⟨⟨m,g,?_⟩,i,?_,fun p q h => ⟨_, det p q h⟩⟩,rfl,rfl,rfl⟩
  · intro p q h e he
    obtain ⟨w,_,z,_,hz⟩ := det p q h e he
    exact ⟨w,z,hz⟩
  · exact fun p => ⟨_,fun h => hi (.inl (Set.mem_iUnion.mpr ⟨p,h⟩)), hI p⟩

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
