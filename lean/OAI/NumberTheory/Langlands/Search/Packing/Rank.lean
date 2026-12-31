module

public import OAI.NumberTheory.Langlands.Search.Packing.Core
public import OAI.NumberTheory.Langlands.RankedGrid
import OAI.NumberTheory.Langlands.RankedGrade

/-!
# Packing by rank grading

For each leaf we can use a measured grid jointly realizing its queries and one
additional observable, e.g. a common test score or a leaf-specific spike witness.
The grids can differ from leaf to leaf. We use the packing lemma with rank budgets
to estimate the directed gap of a spike pool to a test cut. See `pack_gap`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Packing
open MeasureTheory

variable {ι Q S : Type} [CompleteLattice S] [Ranked S] {p : Finset Q}

@[expose] public section

/-- Path-query vector with one extra observable. -/
abbrev JointView (p : Finset Q) := Option p → ℝ

def obs (x : JointView p) : View p := fun i => x (some i)

@[fun_prop] lemma obs_measurable : Measurable (obs (p := p)) := by
  unfold obs; fun_prop

/-- The query threshold cuts are realized in the joint grid. -/
def Captures (c : Q → ℝ → S) (G : Grid (JointView p) S) : Prop :=
  ∀ i : p, ∀ r : ℝ, G.cut {x | r ≤ x (some i)} = c i r

/-- Joint mass of a leaf event and the failure of an extra test. -/
def below (G : Grid (JointView p) S) (event : Set (View p)) (extra : Set (JointView p)) :
    ℝ :=
  G.law.real ((obs ⁻¹' event) \ extra)

end

/-! The grade interval attached to a transcript. -/

private structure Span (S : Type) [PartialOrder S] where
  lo : S
  hi : S
  le : lo ≤ hi

private def high (s : Span S) (x : S) : Span S :=
  ⟨s.lo, grCut s.lo s.hi x, le_grCut⟩

private def low (s : Span S) (x : S) : Span S :=
  ⟨grCut s.lo s.hi x, s.hi, grCut_le s.le⟩

private def cost (s : Span S) (x y : S) : ℝ :=
  gap (grCut s.lo s.hi x) (grCut s.lo s.hi y)

private def span (c : Q → ℝ → S) : Log Q → Span S
  | [] => ⟨⊥, ⊤, bot_le⟩
  | (q, r, true) :: t => high (span c t) (c q r)
  | (q, r, false) :: t => low (span c t) (c q r)

private lemma cost_split (c : Q → ℝ → S) (x y : S) (t : Log Q) (q r) :
    cost (span c ((q, r, true) :: t)) x y +
      cost (span c ((q, r, false) :: t)) x y ≤ cost (span c t) x y := by
  rw [span, span]
  exact gap_grCut_add le_grCut (grCut_le (span c t).le) _ _

variable [CutOK S] {c : Q → ℝ → S} {G : Grid (JointView p) S}

open Set

private lemma span_rep (hg : Captures c G) {t} (ht : Allowed p t) :
    ∃ A B : Set (JointView p),
      UpperEvent A ∧ UpperEvent B ∧
      G.cut A = (span c t).lo ∧ G.cut B = (span c t).hi ∧
      obs ⁻¹' (cell p t) = B \ A := by
  induction t with
  | nil =>
    exact ⟨∅, univ, .empty, .univ, G.cut_empty, G.cut_univ, by simp⟩
  | cons e t ih =>
    rcases e with ⟨q, r, flag⟩
    obtain ⟨hq, ht'⟩ := allowed_cons.mp ht
    obtain ⟨A, B, ha, hb, ca, cb, cell_eq⟩ := ih ht'
    let i : p := ⟨q, hq⟩
    let E : Set (JointView p) := {x | r ≤ x (some i)}
    have he : UpperEvent E :=
      ⟨measurableSet_le measurable_const (measurable_pi_apply _),
        fun _ _ h hx => le_trans hx (h _)⟩
    have ce : G.cut E = c q r := hg i r
    have ee : obs ⁻¹' {x | r ≤ get x q} = E := by
      ext x
      change r ≤ get (obs x) q ↔ _
      rw [get_eq _ hq]
      rfl
    have cm : G.cut ((E ∩ B) ∪ A) =
        grCut (span c t).lo (span c t).hi (c q r) := by
      rw [G.cut_union (he.inter hb) ha, G.cut_inter he hb, ca, cb, ce]
      rfl
    cases flag
    · rw [span]
      refine ⟨_, _, (he.inter hb).union ha, hb, cm, cb, ?_⟩
      rw [cell_low, preimage_inter, cell_eq, preimage_compl, ee]
      ext
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_union]
      tauto
    · rw [span]
      refine ⟨_, _, ha, (he.inter hb).union ha, ca, cm, ?_⟩
      rw [cell_high, preimage_inter, cell_eq, ee]
      exact Set.ext fun x => by simp only [mem_inter_iff, mem_sdiff, mem_union]; tauto

/-- Gap to the top of the grade. -/
private lemma below_cell (hg : Captures c G) {t} (ht : Allowed p t)
    {E} (he : UpperEvent E) :
    below G (cell p t) E = gap (span c t).hi
      (grCut (span c t).lo (span c t).hi (G.cut E)) := by
  obtain ⟨A, B, ha, hb, ca, cb, ce⟩ := span_rep hg ht
  rw [below, ce, grCut, ← ca, ← cb, ← G.cut_inter he hb,
    ← G.cut_union (he.inter hb) ha, G.gap_cut hb ((he.inter hb).union ha)]
  congr 1
  exact Set.ext fun x => by simp only [mem_sdiff, mem_inter_iff, mem_union]; tauto

private def belowLaw (G : Grid (JointView p) S) (E : Set (JointView p)) :=
  (G.law.restrict Eᶜ).map obs

omit [CutOK S] in
private lemma belowLaw_real {E} {a} (ha : MeasurableSet a) :
    (belowLaw G E).real a = below G a E := by
  rw [belowLaw, map_measureReal_apply obs_measurable ha,
    measureReal_restrict_apply (ha.preimage obs_measurable)]
  rfl

/-- Packing lower bound for the gap of `P` to `Y`.

The test grid realizes `Y` on its extra event; the witness grid realizes a
subcut of `P` on its extra event. Each leaf contributes its mass where the
test event fails, minus its mass where the witness event fails. No comparison
between the two laws is required here.
-/
public lemma pack_gap {L : Leaves ι Q} (sep : L.Separated) (A : Finset ι)
    (P Y : S) (c : Q → ℝ → S)
    (test wit : ∀ i, Grid (JointView (L.path i)) S)
    (F D : ∀ i, Set (JointView (L.path i)))
    (hf : ∀ i, UpperEvent (F i)) (hd : ∀ i, UpperEvent (D i))
    (ct : ∀ i, Captures c (test i)) (cw : ∀ i, Captures c (wit i))
    (test_cut : ∀ i, (test i).cut (F i) = Y)
    (wit_cut : ∀ i, (wit i).cut (D i) ≤ P) :
    ∑ i ∈ A, (below (test i) (L.event i) (F i) -
      below (wit i) (L.event i) (D i)) ≤ gap P Y := by
  let μ (i) := belowLaw (test i) (F i)
  let ν (i) := belowLaw (wit i) (D i)
  have : ∀ i, IsFiniteMeasure (μ i) := by intro; unfold μ belowLaw; infer_instance
  have : ∀ i, IsFiniteMeasure (ν i) := by intro; unfold ν belowLaw; infer_instance
  let B : Budget L A μ ν (gap P Y) :=
    { val := fun _ t => cost (span c t) P Y
      nn := gap_nonneg ..
      root := fun _ => by simp [cost, span]
      nonneg := fun _ _ => gap_nonneg ..
      consistent := fun _ _ _ _ => rfl
      split := fun _ => cost_split c P Y
      bound := by
        intro i t ht
        unfold μ ν
        rw [belowLaw_real (measurable_cell _), belowLaw_real (measurable_cell _),
          below_cell (ct i) ht (hf i), below_cell (cw i) ht (hd i), test_cut,
          sub_le_iff_le_add', cost]
        exact (gap_triangle ..).trans
          (add_le_add (gap_anti_right (grCut_mono le_rfl le_rfl (wit_cut i)) _) le_rfl) }
  refine le_trans ?_ (B.sum_le sep)
  exact (Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·)
    (belowLaw_real (L.meas i)).symm (belowLaw_real (L.meas i)).symm).le

end OAI.NumberTheory.Langlands.Search.Packing
