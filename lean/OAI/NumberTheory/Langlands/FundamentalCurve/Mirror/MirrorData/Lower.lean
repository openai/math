module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Tiles
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.StripBound.Strips

/-!
# The geometric lower strip estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


variable {ι : Type} [Fintype ι]
  {s : ι → ℝ≥0}

/-- Column value predicate (unscaled). -/
def Bar (x y : V) (I : V → ℕ → Instrument T L K) (B H : ℕ)
    (r : ι → ℤ) (F : ι → L) (d : Draw T s) (W : Finset T) (p : ℕ) (v : ℝ) : Prop :=
  Column (I x d.n) (I y d.n) (width B d.n) (width H d.n)
    (copies s d.n r) d.pos (copies s d.n F) W p v

section
variable [AddCommGroup V] [Infinite T] [Random.API]
  {M : MirrorData L V} {I : V → ℕ → Instrument T L K} {U : Filter (Draw T s)}

namespace Realizes

variable (h : M.Realizes I)

include h

private theorem scaled (x : V) :
    ∀ᶠ n in atTop, M.Sized (tiles n) x (I x n) := by
  simpa [tiles] using h.sized x


variable (hM : M.Basic) (hu : Sampling s U) (x y : V) (r : ι → ℤ)

include hM hu

private theorem facing :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ H : ℕ in atTop, ∀ᶠ d in U, ∃ S,
      M.Facing x y (tiles d.n) (width B d.n) (width H d.n) (fun z => I z d.n)
        (copies s d.n r) d.pos S := by
  obtain ⟨Q,polar,C,systems⟩ := h.systems x y
  have large : ∀ᶠ B : ℕ in atTop, slant s r + C ≤ (B : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have high : ∀ᶠ H : ℕ in atTop, ∀ i, M.High (y + r i • x) H :=
    eventually_all.mpr (fun i => tendsto_natCast_atTop_atTop.eventually (hM.high _))
  have sizing : ∀ᶠ n in atTop, ∀ i, M.Sized (tiles n) (y + r i • x)
      (I (y + r i • x) n) := eventually_all.mpr fun _ => h.scaled _
  filter_upwards [large] with B hB
  filter_upwards [large, high] with H hH hi
  filter_upwards [on_draw hu systems, on_draw hu sizing, untangled r hu h.roots]
    with d sys prob free
  have ok := admissible s d.n r hB hH
  obtain ⟨S, hs⟩ := sys _ ok.1 ok.2
  refine ⟨S, ?_, fun j => prob j.1, ?_, h.roots, free⟩
  · rw [target_top _ _ _ _ _ _ Q polar, NNReal.coe_natCast, cast_tiles]
    exact hs
  · intro j
    refine ⟨H,hi j.1,?_⟩
    rw [NNReal.coe_natCast, cast_width, cast_width]
    exact le_add_of_nonneg_left (by positivity)

end Realizes

/-- Statement about geometry only; allows arbitrary finite checks. -/
def Tide (x y : V) (I : V → ℕ → Instrument T L K) (U : Filter (Draw T s)) (B H : ℕ)
    (r : ι → ℤ) (F : ι → L) (g : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ d in U, ∀ W : Finset T,
    ∃ v : Fin (2 * B * tiles d.n) → ℝ,
      (∀ i, Bar x y I B H r F d W i.val (v i)) ∧
      (tiles d.n : ℝ)^2 * (g - δ) ≤ ∑ i, v i

/-- The geometric lower estimate. -/
theorem Realizes.tide [Division] (h : M.Realizes I) (hM : M.Basic) (hu : Sampling s U)
    (x y : V) (r : ι → ℤ) (F : ι → L) (fin : ∀ i, M.d (y + r i • x) (F i) ≠ ⊥) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ H : ℕ in atTop,
      Tide x y I U B H r F (M.area x y B H s r F) := by
  obtain ⟨c,hc⟩ := (hM.low x).exists
  have large : ∀ᶠ B : ℕ in atTop, c + load s + 1 ≤ (B : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h.facing hM hu x y r, large] with B hB hb
  filter_upwards [hB] with H hH
  intro δ hδ
  have pos := tiles_tendsto.eventually (eventually_ge_atTop 1)
  have goal := rounded s r M x y F B H hδ
  filter_upwards [hH, on_draw hu (h.scaled x), on_draw hu (h.scaled y),
    hu.injective, on_draw hu pos, on_draw hu goal] with d face hx hy inj hn hg W
  obtain ⟨S,hs⟩ := face
  obtain ⟨v,col,up⟩ := hs.strip hx hy.toLive inj (F := copies s d.n F)
    (fun j => fin j.1) hc (p := 2 * B * tiles d.n)
    (by rw [NNReal.coe_natCast]; exact enough_slots _ hb hn) W
  rw [NNReal.coe_natCast] at up
  exact ⟨v,col,hg.trans up⟩

end

variable {x y : V} {I : V → ℕ → Instrument T L K} {U : Filter (Draw T s)}
  {B H : ℕ} {r : ι → ℤ} {F : ι → L}

omit [Ranked L] [CutOK L]
theorem Bar.restrict {d : Draw T s} {W W' : Finset T} {p : ℕ} {v : ℝ}
    (h : Bar x y I B H r F d W p v) (sub : W' ⊆ W) :
    Bar x y I B H r F d W' p v := by
  obtain ⟨k,Y,e,hk,hv,he,hz⟩ := h
  exact ⟨k,Y,e,hk,hv, fun i => ⟨mt (@sub _) (he i).1, (he i).2⟩,
    fun z h => hz z (sub h)⟩

/-- Desired upper estimate for columns, checking one strike at a time. -/
def Ceiling (x y : V) (I : V → ℕ → Instrument T L K) (U : Filter (Draw T s)) (B H : ℕ)
    (r : ι → ℤ) (F : ι → L) (A : ℝ → ℝ) : Prop :=
  ∀ (t δ : ℝ), 0 < δ → ∀ᶠ d in U, ∃ W : Finset T, ∀ (p : ℕ) (v : ℝ),
    tiles d.n * (t + δ + B) ≤ (p : ℝ) → Bar x y I B H r F d W p v →
      v ≤ tiles d.n * (A t + δ)

theorem Tide.stripBound {g : ℝ} {A : ℝ → ℝ}
    (lo : Tide x y I U B H r F g) (hi : Ceiling x y I U B H r F A)
    (hu : Sampling s U) :
    StripBound A B g := by
  classical
  intro S δ hδ
  have bounds := eventually_all.mpr (fun t : S => hi t δ hδ)
  have pos := on_draw hu (tiles_tendsto.eventually (eventually_gt_atTop 0))
  have fine := on_draw hu ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    tiles_tendsto |>.eventually (ge_mem_nhds hδ))
  have : U.NeBot := by
    refine ⟨fun h => ?_⟩
    have := hu.map.symm
    rw [h,map_bot] at this
    exact NeBot.ne inferInstance this
  obtain ⟨d,bt,hd,hn,hfine⟩ := (bounds.and ((lo δ hδ).and (pos.and fine))).exists
  choose W hw using bt
  obtain ⟨v,hv,area⟩ := hd (Finset.univ.biUnion W)
  refine ⟨_, fun i => v i/(tiles d.n : ℝ), by exact_mod_cast hn, hfine, ?_, ?_⟩
  · rw [← Finset.sum_div, le_div_iff₀ hn]
    linarith only [area]
  · intro i t ht hit
    rw [div_le_iff₀ hn, mul_comm]
    refine hw ⟨t,ht⟩ i.val (v i) ?_
      ((hv i).restrict (Finset.subset_biUnion_of_mem W (Finset.mem_univ _)))
    rw [mul_comm]
    exact (le_div_iff₀ hn).mp (le_sub_iff_add_le.mp hit)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
