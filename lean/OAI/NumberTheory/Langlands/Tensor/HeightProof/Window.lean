module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Lower
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic

/-! A fixed-size boundary and open window, from a finite net.
Realizations over this window automatically contain coarse copies. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


open _root_.Filter Topology

variable {B X K : Type} [Field K] {R : Comparisons K}

/-- A nonempty relatively open on the spectrum, containing a
price which respects R. -/
structure Window (R : Comparisons K) where
  B : Type
  [fintype : Fintype B]
  [inh : Nonempty B]
  w : ℝ
  pos : 0 < w
  U : Set (spectrum B K w)
  op : IsOpen U
  center : ∃ p ∈ U, p.1.Respects R

attribute [instance] Window.fintype Window.inh

/-- Membership as a price. -/
@[expose]
def Window.Has (W : Window R) (p : Price W.B K) : Prop :=
  ∃ b ∈ W.U, p = b.1

section Spectrum

variable [Fintype B] [Nonempty B] {w : ℝ}

theorem spectrum_mem {p : Price B K} (hp : p.Law .trivial) :
    p ∈ spectrum B K (p.width .trivial univ) := by
  exact ⟨hp, by simpa using hp.two⟩

theorem spectrum_width {p : Price B K} (hp : p ∈ spectrum B K w) :
    p.width .trivial univ = w := by
  apply mul_right_cancel₀ ln_pos.ne'
  exact WithBot.coe_eq_coe.mp ((spectrum_mem hp.1).2.symm.trans hp.2)

theorem spectrum_gap {p : Price B K} (hp : p ∈ spectrum B K w) (x y) :
    p.gap .trivial x y ≤ w :=
  (hp.1.width_mono rfl (subset_univ _)).trans (spectrum_width hp).le

/-- Near a price, control all placements of finitely many tests. -/
private theorem placements (b : spectrum B K w)
    (tests : Finset (Test X K)) :
    ∀ᶠ p in 𝓝 b,
      (∀ x y, |p.1.gap .trivial x y - b.1.gap .trivial x y| ≤ 1) ∧
      ∀ t ∈ tests, ∀ v : X → B, value (p.1.along v) t ≤ value (b.1.along v) t + 1 := by
  have lim : Tendsto _ (𝓝 b) (𝓝 b.1) := continuous_subtype_val.continuousAt
  apply Eventually.and
  · rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    have h := Price.tendsto_gap lim b.2.1.toWeakLaw x y
    exact (h.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono
      fun _ hz => (Metric.mem_ball.mp hz).le
  · apply (eventually_all_finite tests.finite_toSet).mpr
    intro t _
    obtain ⟨s,C,_,foot⟩ := exists_foot t
    let fill (v : s → B) (x : X) : B := if h : x ∈ s then v ⟨x,h⟩ else Classical.ofNonempty
    have h : ∀ᶠ p in 𝓝 b, ∀ v, value (p.1.along (fill v)) t ≤
        value (b.1.along (fill v)) t + 1 := by
      rw [eventually_all]
      intro v
      simp_rw [← value_relabel]
      exact (tendsto_value lim b.2.1 (fun p => p.2.1) _).eventually
        (ge_mem_nhds (lt_add_one _))
    filter_upwards [h] with p hp v
    have eq : ∀ x ∈ s, v x = fill (v ∘ Subtype.val) x := by
      intro x hx
      simp [fill,hx]
    rw [foot.congr p.2.1 eq, foot.congr b.2.1 eq]
    exact hp _

end Spectrum

variable [NormedAddCommGroup X] [Nontrivial X] [ProperSpace X]

private theorem net (S : ℝ) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (ι : B → X) (q : X → B),
      (∃ x y, ι x ≠ ι y) ∧ ∀ x, ‖x‖ ≤ S → dist x (ι (q x)) ≤ 1 := by
  obtain ⟨t,_,fin,sub⟩ := (isCompact_closedBall (0 : X) S).finite_cover_balls zero_lt_one
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  let s := insert x (insert y t)
  let x' : s := ⟨x, by simp [s]⟩
  have claim (z : X) : ∃ b : s, ‖z‖ ≤ S → dist z b.1 ≤ 1 := by
    by_cases hz : ‖z‖ ≤ S
    · obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp (sub (a := z) (by simpa using hz))
      exact ⟨⟨b, by simp [s,hb]⟩,fun _ => (Metric.mem_ball.mp h).le⟩
    · exact ⟨x', fun h => (hz h).elim⟩
  choose q h using claim
  exact ⟨s, ((fin.insert y).insert x).fintype, ⟨x'⟩, Subtype.val, q,
    ⟨x', ⟨y, by simp [s]⟩, ne⟩, h⟩

theorem window {H : Price X K} (hh : H.MetricLaw .trivial)
    (respects : H.Respects R) (S : ℝ) (tests : Finset (Test X K)) :
    ∃ (W : Window R) (q : X → W.B),
      ∀ {Y : Type} [MetricSpace Y] {p : Price Y K}, p.MetricLaw .trivial →
        ∀ {e : W.B → Y}, W.Has (p.along e) → Coarse H p (e ∘ q) S 0 tests := by
  obtain ⟨B,_,_,ι,q,pair,near⟩ := net (X := X) S
  let w := (H.along ι).width .trivial univ
  let b : spectrum B K w := ⟨_, spectrum_mem (hh.toLaw.along ι)⟩
  have gap x y : b.1.gap .trivial x y = dist (ι x) (ι y) :=
    (Price.along_gap ..).trans (hh.gap_eq ..)
  have pos : 0 < w := by
    obtain ⟨x,y,h⟩ := pair
    apply lt_of_lt_of_le _ (spectrum_gap b.2 x y)
    rw [gap]; exact dist_pos.mpr h
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (placements b tests)
  refine ⟨⟨B,w,pos,U,op,⟨b,mem,respects.along ι⟩⟩, q, ?_⟩
  change ∀ {Y : Type} [MetricSpace Y] {p : Price Y K}, p.MetricLaw .trivial →
    ∀ {e : B → Y}, (∃ b' ∈ U, p.along e = b'.1) → Coarse H p (e ∘ q) S 0 tests
  rintro Y _ p law e ⟨b',mem,eq⟩
  obtain ⟨gaps,tests⟩ := sub mem
  rw [← eq] at gaps tests
  constructor
  · intro x y hx hy
    have h := gaps (q x) (q y)
    rw [Price.along_gap,law.gap_eq,gap,abs_le] at h
    have xx := near x hx
    have yy := near y hy
    simp only [Function.comp_apply,abs_le]
    constructor
    · linarith only [xx,yy,h.1,dist_triangle4 x (ι (q x)) (ι (q y)) y, dist_comm y (ι (q y))]
    · linarith only [xx,yy,h.2,dist_triangle4 (ι (q x)) x y (ι (q y)), dist_comm x (ι (q x))]
  · intro T D C ht foot v hv
    have h := tests T ht (q ∘ v)
    rw [show b.1 = H.along ι from rfl, Price.along_along, Price.along_along] at h
    apply h.trans
    have k := foot hh.toLaw v (ι ∘ q ∘ v) zero_le_one (fun x hx => (hh.gap_eq ..).trans_le
      (near _ (hv x hx)))
    linarith only [k]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
