module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Growth
import OAI.MeasureTheory.Langlands.MeasurePatch

/-!
# A finite chart alignment certificate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {γ : ReturnGerm B.P}

variable (I : Set G) (f : Finset (Probe B D)) (ε : ℝ)

def Bad (p : Pair D γ) : Prop :=
  ∀ k : G, ∃ q ∈ f, ε ≤ cost p q k

private def balance (p : Pair D γ) (E : Set G) : ℝ :=
  ε * mass p s I E - ∑ q ∈ f, potential p s I q E

include s

theorem neighborhood {ε} (he : 0 < ε) (k : G) :
    ∃ U ∈ 𝓝 k, ∀ q ∈ f, Tight q U k ε := by
  have : ∀ᶠ u in 𝓝 k, ∀ q ∈ f, dist (q.face u) (q.face k) ≤ ε :=
    (eventually_all_finset f).mpr (fun q _ => near s.cover q.A q.Y k he)
  exact ⟨_,this,fun q h _ g => g q h⟩

variable [SpCylAPI] [GermExactAPI]

private theorem cap {δ} (hd : 0 < δ) :
    ∃ N : ℝ, ∀ (p : Pair D γ), Bad f ε p →
      balance s I f ε p univ - balance s I f ε p ∅ ≤
        p.b * δ + p.d * N := by
  let r (E F : Set G) :=
    ∃ N : ℝ, ∀ (p : Pair D γ), Bad f ε p →
      balance s I f ε p F - balance s I f ε p E ≤
        p.b * ((vol F - vol E) * δ) + p.d * N
  suffices h : r ∅ univ by simpa [r,vol] using h
  apply MeasurePatch.chain_compact r
  · intro E F G _ _ _ _ _ h g
    obtain ⟨N,h⟩ := h
    obtain ⟨M,g⟩ := g
    exact ⟨N+M,fun p b => by linarith [h p b, g p b]⟩
  · exact fun E _ => ⟨0,fun _ _ => by simp⟩
  intro k
  obtain ⟨U,u,t⟩ := neighborhood s f hd k
  refine ⟨U,u,?_⟩
  intro E F e m h d
  obtain ⟨N,hN⟩ := (f.finite_toSet.image (fun q => (B.R.ofN q.A).rank)).bddAbove
  refine ⟨N,fun p b => ?_⟩
  obtain ⟨q,hq,c⟩ := b k
  have mn : mass p s I E ≤ mass p s I F :=
    rk_mono (inf_le_inf_left _ (nested p s e m h))
  have cv := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr mn)
  have w := grow p s I q e m h k (fun _ g => t q hq _ (d g))
  have v : vol (F \ E) = vol F - vol E := by
    have eq := vol_union (E := E) (m.diff e) (by grind)
    rw [show E ∪ F \ E = F by grind] at eq
    rw [eq]; ring
  rw [v] at w
  have mono := Finset.single_le_sum (f := fun q => potential p s I q F - potential p s I q E)
    (fun q _ => sub_nonneg.mpr (pot_mono p s I q e m h)) hq
  rw [Finset.sum_sub_distrib] at mono
  have n : (B.R.ofN q.A).rank ≤ N := hN ⟨q,hq,rfl⟩
  unfold balance
  linarith [mul_le_mul_of_nonneg_left n p.pos.le]

/-- Given a finite list of cuts: if the charts agree approximately on their
correlations in a wide window, there is one fiber displacement aligning all
listed cuts in the narrow window. -/
theorem align {ε} (he : 0 < ε) :
    ∃ η > 0, ∀ (p : Pair D γ), p.d ≤ p.b * η →
      (∀ q ∈ f, fee p s q ≤ p.b * η) →
      ∃ k, ∀ q ∈ f, cost p q k < ε := by
  obtain ⟨δ,hd,hδ⟩ : ∃ δ > (0:ℝ), 4 * (f.card:ℝ) * δ ≤ ε := by
    refine ⟨ε / (4 * f.card + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨U,u,t⟩ := neighborhood s f hd 1
  obtain ⟨I,i,o,m⟩ := mem_nhds_iff.mp u
  have v : 0 < vol I := by
    exact ENNReal.toReal_pos (o.measure_pos _ ⟨_,m⟩).ne' (MeasureTheory.measure_ne_top _ _)
  have a : 0 < ε * vol I / 4 := by positivity
  obtain ⟨N,hN⟩ := cap (γ := γ) s I f ε a
  obtain ⟨η,hp,hs,hn⟩ : ∃ η > 0, η ≤ vol I * δ ∧ η * |N| < ε * vol I / 4 := by
    have c : Continuous (fun y => y * |N|) := by fun_prop
    have w : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    have h : ∀ᶠ η in 𝓝 (0:ℝ), η ≤ vol I * δ ∧ η * |N| < ε * vol I / 4 :=
      (ge_mem_nhds (mul_pos v hd)).and
        (c.continuousAt.eventually (gt_mem_nhds (by simpa using a)))
    exact (w.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨η,hp,?_⟩
  intro p narrow agree
  by_contra! bad
  have h := hN p bad
  rw [balance, balance, mass_zero, mass_all _ _ _ o.measurableSet] at h
  have z : 0 ≤ ∑ q ∈ f, potential p s I q ∅ :=
    Finset.sum_nonneg (fun _ _ => gap_nonneg ..)
  have l : (∑ q ∈ f, potential p s I q univ) ≤ ε * p.b * vol I / 2 := by
    have per q (hq : q ∈ f) : potential p s I q univ ≤ 2 * (p.b * (vol I * δ)) := by
      rw [two_mul]
      exact (total p s o.measurableSet q (fun _ g => t q hq _ (i g))).trans
        (add_le_add le_rfl ((agree q hq).trans (mul_le_mul_of_nonneg_left hs p.wide.le)))
    refine (Finset.sum_le_sum per).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hδ (mul_pos p.wide v).le]
  have g : p.d * N < p.b * (ε * vol I / 4) :=
    calc _ ≤ p.b * η * |N| := (mul_le_mul_of_nonneg_left (le_abs_self N) p.pos.le).trans
          (mul_le_mul_of_nonneg_right narrow (abs_nonneg _))
      _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hn p.wide
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
