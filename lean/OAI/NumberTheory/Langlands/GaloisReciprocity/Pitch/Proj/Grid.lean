module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Time grids for the sampling stage of pulse projection

Trim the old activating slot on a high panel; also split the panel
into equal-horizontal-mass time cells to select for the new activation.
Both operations share the pixel mesh budget.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open ArithmeticIntersections

variable {K : Sky} {b : Box} {cut : Finset ℝ}
  {ι : Type} [Fintype ι]

/-- High-panel slot on some of the time cells. -/
structure Block (b : Box) (cut : Finset ℝ) (X : Shape K) : Prop where
  side : X.side = .high
  sub (z) : X.thick z = 0 ∨ X.thick z = b.profile z
  cell {z w : K.Z} : Together cut z.1.toAdd w.1.toAdd → X.thick z = X.thick w

namespace Block

variable {X : Shape K}

lemma thick_eq (h : Block b cut X) {z} (hz : X.thick z ≠ 0) : X.thick z = b.age := by
  have e := (h.sub z).resolve_left hz
  rw [e, Box.profile_apply] at hz ⊢
  split
  · rfl
  · rename_i hn
    exact (hz (ite_eq_right hn)).elim

lemma piece (h : Block b cut X) (C : Pixel K) : C.Piece b cut X where
  inside z := by
    rcases h.sub z with hz|hz
    · rw [hz]; exact b.profile.nonneg_apply _
    · exact hz.le
  same _ _ _ := h.cell

lemma mask (h : Block b cut X) : X.Mask (box K .high b) :=
  Eventually.of_forall fun z h' => (h.sub z).resolve_left h'

lemma short (h : Block b cut X) : X.Short :=
  (box_short _ _ _).mask h.mask

lemma refine (h : Block b cut X) {cut'} (hle : cut ⊆ cut') : Block b cut' X where
  side := h.side
  sub := h.sub
  cell hc := h.cell (hc.weaken hle)

lemma join (X : ι → Shape K) (h : ∀ i, Block b cut (X i))
    (ha : Pairwise fun i j => ∀ z, (X i).thick z = 0 ∨ (X j).thick z = 0) :
    Block b cut (Side.high.join X) where
  side := rfl
  sub z := by
    simp only [Side.join, Profile.sum_apply]
    by_cases hex : ∃ i, (X i).thick z ≠ 0
    · obtain ⟨i, hi⟩ := hex
      rw [Fintype.sum_eq_single i (fun j hj => (ha hj z).resolve_right hi)]
      exact (h i).sub z
    · push Not at hex
      simp [hex]
  cell hc := by
    simp only [Side.join, Profile.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => (h i).cell hc)

end Block

/-- Subdivision into time blocks of equal high mass. -/
structure Grid (b : Box) (cut : Finset ℝ) (cell : ι → Shape K) : Prop where
  block (i) : Block b cut (cell i)
  disjoint : Pairwise (fun i j => ∀ z, (cell i).thick z = 0 ∨ (cell j).thick z = 0)
  cover (z) : b.profile z = ∑ i, (cell i).thick z
  mass (i) : (cell i).mass = b.moment / Fintype.card ι

namespace Grid

variable {cell : ι → Shape K}

lemma partition (h : Grid b cut cell) : (box K .high b).Partition cell where
  side i := (h.block i).side
  mask i := (h.block i).mask
  ae := Eventually.of_forall h.cover

lemma apart (h : Grid b cut cell) : Pairwise (fun i j => (cell i).Apart (cell j)) :=
  fun _ _ hij => Eventually.of_forall (h.disjoint hij)

lemma exists_grid (K) (b) (ι) [Fintype ι] [Nonempty ι] :
    ∃ (cut : Finset ℝ) (cell : ι → Shape K), cut.card ≤ Fintype.card ι + 1 ∧ Grid b cut cell := by
  let n := Fintype.card ι
  let q := b.band.moment / n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := div_pos b.band.moment_pos hn
  let f (k : ℕ) := Real.log (b.band.lower + k * q)
  have hpos (k : ℕ) : 0 < b.band.lower + k * q :=
    add_pos_of_pos_of_nonneg b.band.lower_pos (by positivity)
  have hexp (k) : Real.exp (f k) = b.band.lower + k * q := Real.exp_log (hpos k)
  have hm : StrictMono f := by
    intro i j hij
    rw [← Real.exp_lt_exp, hexp, hexp]
    gcongr
  have hlo : f 0 = b.band.lo := by simp [f, FBand.lower]
  have hhi : f n = b.band.hi := by
    apply Real.exp_injective
    rw [hexp, show (n : ℝ) * q = b.band.moment from mul_div_cancel₀ _ hn.ne']
    rw [FBand.moment, add_sub_cancel]
    rfl
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have l (i) : b.band.lo ≤ f (e i) := hlo ▸ hm.monotone (Nat.zero_le _)
  have u (i) : f ((e i).val + 1) ≤ b.band.hi := hhi ▸ hm.monotone (e i).isLt

  let a (i) : Arc :=
    ⟨f (e i), f ((e i).val + 1), hm (Nat.lt_succ_self _),
      (sub_le_sub (u i) (l i)).trans b.band.short⟩
  let X (i) := box K .high (b.withBand (a i))
  let cut := (Finset.range (n+1)).image f
  have sub (i x) (hx : x ∈ (a i).region) : x ∈ b.band.region :=
    ⟨(l i).trans_lt hx.1, hx.2.trans (u i)⟩
  have dis : Pairwise fun i j => ∀ z, (X i).thick z = 0 ∨ (X j).thick z = 0 := by
    intro i j hij z
    by_contra! h
    have hi := (mem_box ..).mp h.1
    have hj := (mem_box ..).mp h.2
    have hne : (e i).val ≠ (e j).val := fun eq => hij (e.injective (Fin.ext eq))
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact (hj.1.trans_le (hi.2.trans (hm.monotone h'))).false
    · exact (hi.1.trans_le (hj.2.trans (hm.monotone h'))).false
  refine ⟨cut, X, Finset.card_image_le.trans (Finset.card_range _).le,
    ⟨?_, dis, ?_, ?_⟩⟩
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · intro z
      by_cases hz : z.1.toAdd ∈ (a i).region
      · right
        simp [X, box_thick, Box.profile_apply, hz, sub i _ hz]
      · left
        simp [X, box_thick, Box.profile_apply, hz]

    · intro z w h
      have c (k : ℕ) (hk : k ≤ n) : f k ∈ cut :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      have m : z.1.toAdd ∈ (a i).region ↔ w.1.toAdd ∈ (a i).region :=
        and_congr (by simpa only [not_le] using not_congr (h _ (c _ (e i).isLt.le)))
          (h _ (c _ (e i).isLt))
      rw [box_thick, Box.profile_apply, Box.profile_apply]
      classical
      exact if_congr m rfl rfl
  · intro z
    by_cases hx : z.1.toAdd ∈ b.band.region
    · have p (k : ℕ) (hk : k ≤ n) (hz : z.1.toAdd ≤ f k) : ∃ i, z.1.toAdd ∈ (a i).region := by
        induction k with
        | zero => exact (not_le.mpr hx.1 (hlo ▸ hz)).elim
        | succ k ih =>
          by_cases hc : z.1.toAdd ≤ f k
          · exact ih (Nat.le_of_succ_le hk) hc
          obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
          use i
          simpa [a, FBand.region, hi] using And.intro (lt_of_not_ge hc) hz
      obtain ⟨i, hi⟩ := p n le_rfl (by rw [hhi]; exact hx.2)
      have hi' : (X i).thick z ≠ 0 := (mem_box ..).mpr hi
      rw [Fintype.sum_eq_single i (fun j hj => (dis hj z).resolve_right hi')]
      simp [X, box_thick, Box.profile_apply, hx, hi]
    · have zero (i) : (X i).thick z = 0 := by
        by_contra h
        exact hx (sub i _ ((mem_box ..).mp h))
      simp [zero, Box.profile_apply, hx]
  · intro i
    rw [box_high_mass, Box.moment, Box.moment, mul_div_assoc]
    congr 1
    change Real.exp (f ((e i).val + 1)) - Real.exp (f (e i)) = q
    rw [hexp, hexp, Nat.cast_add, Nat.cast_one]
    ring

end Grid

/-- Cut the high panel into a retained block (`false`) disjoint from A, and
a deleted block (`true`) contained in A. -/
structure Trim (b : Box) (cut : Finset ℝ) (A : Shape K) (child : Bool → Shape K) : Prop where
  partition : (box K .high b).Partition child
  block (i) : Block b cut (child i)
  apart : A.Apart (child false)
  deleted : (child true).Mask A

private lemma whole (K) (hb : b.band.lo ∈ cut) (he : b.band.hi ∈ cut) :
    Block b cut (box K .high b) where
  side := rfl
  sub _ := Or.inr rfl
  cell {z w} h := by
    classical
    rw [box_thick, Box.profile_apply, Box.profile_apply]
    apply if_congr _ rfl rfl
    exact and_congr (by simpa only [not_le] using not_congr (h _ hb)) (h _ he)

lemma Block.trim {b₀ : Box} {A : Shape K} (h : Block b₀ cut A)
    (hage : b.age = b₀.age) :
    ∃ child, Trim b (insert b.band.lo (insert b.band.hi cut)) A child := by
  let T := insert b.band.lo (insert b.band.hi cut)
  let X := box K .high b
  have ha : Block b₀ T A := h.refine (by intro x hx; simp [T, hx])
  have hx : Block b T X := whole _ (by simp [T]) (by simp [T])
  let E := {z | A.thick z = 0}
  have he : MeasurableSet E := measurableSet_eq_fun A.thick.measurable measurable_const
  let c : Bool → Shape K
    | false => ⟨.high, X.thick.restrict he⟩
    | true => ⟨.high, X.thick.restrict he.compl⟩

  have block (i) : Block b T (c i) := by
    refine ⟨by cases i <;> rfl, ?_, ?_⟩
    · intro z
      cases i <;> by_cases hz : z ∈ E <;> simp [c, hz, X, box_thick]
    · intro z w hw
      cases i <;> simp [c, Set.indicator, E, ha.cell hw, hx.cell hw]
  refine ⟨c, ⟨⟨fun i => (block i).side, fun i => (block i).mask, ?_⟩, block, ?_, ?_⟩⟩
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ E <;> simp [c, hz, X]
  · exact Eventually.of_forall fun z => by by_cases hz : A.thick z = 0 <;> simp [c, E, hz]
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : A.thick z = 0
    · simp [c, E, hz]
    · intro h'
      rw [ha.thick_eq hz, (block true).thick_eq h', hage]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
