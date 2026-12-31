module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split.WildLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split.Imprint
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split.Bend
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWild
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWedge

/-!
# Sharp binary split in a room

Proof of the law. Use:

* the patch overlap bound (keeping the exact exponential integral on
  its RHS)
* common bend for a child at enlarged order
* the raised area identity (hence spanning and sharpness) and covering
  by translation

The patch proof has helpers already tailored to stacks; accessing those
privately, not adding to patch API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split

open Packet Chamber Real

section

open Skin hiding area

variable {G X L : Type} [Lattice X] [Ranked X] [BT X] {o : X}
    [CompleteLattice L] [Ranked L] {R : Imprint G L o}
    {P : PhaseData G} {B w h c : ℝ} {U V W : Stack G}

private lemma loss [Finite G] (v : P.Valid) (stock : Stocked P) (k : R.skin.Good P B)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hU : U.Valid P P.L) (fit : U.total w ≤ B)
    (s : U.Split P c V W) :
    area o (R.rect (V.band.profile w) h ⊓ R.rect (W.band.profile w) h) ≤
      V.total w * W.total w * c * (exp U.r - exp U.l) := by
  have hb := U.total_nonneg hw
  have hV := s.valid_left hU
  obtain ⟨u, hu, e, e'⟩ := fractions s hw
  obtain ⟨m, he, hs⟩ := split_pair v le_rfl stock hU s hb
  rw [← piece hV hb e, ← piece (s.valid_right hU) hb e', ← R.skin_area]
  refine (k.overlap v.L_pos m fit he hs hu hh).trans_eq ?_
  rw [sheet, total_cost hV (V.ord_nonneg hb), hV.total_ord, s.left.r, s.left.l, ← e, ← e']
  ring

private def gauge (R : Imprint G L o) (w : ℝ) (U : Stack G) (c : ℝ) :=
  R.bend (U.band.profile w) (U.total w * c) 0

private lemma common (v : P.Valid) (k : R.skin.Good P B)
    (hw : 0 ≤ w) (hU : U.Valid P P.L) (fit : U.total w ≤ B)
    (s : U.Sub V) (hV : V.Valid P P.L) (hb : Bound P U c) :
    gauge R w U c = R.bend (sheet V (U.total w)) (U.total w * c) 0 := by
  have m := basic (j := 0) v le_rfl hU hV (by simpa using s.shift hU) (U.total_nonneg hw)
  have m' : P.Cluster U.l 0 (U.total w) c (sheet U (U.total w)) (sheet V (U.total w)) := by
    refine ⟨m.left, m.right, m.equal, hb.1, ?_⟩
    intro _ g i hg hi _
    rcases eq_or_ne g i with e | e
    · exact .inl ⟨rfl, e⟩
    · exact .inr (hb.2 g (labels hg) i (s.labels (labels hi)) e)
  rw [gauge, ← own hU w]
  have H := k.cluster m' fit
  simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one] at H
  exact H

variable [Finite G] [CutOK L] [RankCC X]

private lemma smaller (g : R.Good P B) (k : R.skin.Good P B)
    (hw : 0 ≤ w) (hU : U.Valid P P.L) (fit : U.total w ≤ B) (hb : Bound P U c)
    (s : U.Sub V) (ne : V.labels.Nonempty) :
    (∀ {t h : ℝ}, 0 ≤ t → t + U.total w * c * exp U.r ≤ h →
      area o (R.rect (V.band.profile w) h ⊓ shift (gauge R w U c) t) =
        V.total w * ((U.total w - V.total w / 2) * c * (exp U.r - exp U.l) +
          t * (U.r - U.l))) ∧
    (∀ {d}, c ≤ d → gauge R w U c ≤
      shift (gauge R w V d) ((U.total w - V.total w) * c * exp U.r)) := by
  have hV := hU.sub s ne
  have hn := U.total_nonneg hw
  have hy := V.ord_nonneg hn
  have hf := fits (veil le_rfl hV hn) fit
  have hs : (sheet V (U.total w)).support ≤ Band.Ico U.l U.r := by
    rw [← s.l, ← s.r]
    exact V.support _
  have hp := mul_nonneg hn hb.1
  have hm : V.total w ≤ U.total w := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card s.labels)) hw
  obtain ⟨u, hu, e⟩ := portion (V.total_nonneg hw) hm
  rw [common g.valid k hw hU fit s hV hb]
  constructor
  · intro t h ht hh
    rw [← piece hV hn e, inter_raise g hf hU.lt.le hs hp hu ht hh,
      sheet, total_cost hV hy, total_mass hV hy, hV.total_ord,
      s.l, s.r, ← e]
    ring
  · intro d hd
    have cp : u * (U.total w * c) ≤ V.total w * d := by
      rw [← mul_assoc, e]
      exact mul_le_mul_of_nonneg_left hd (V.total_nonneg hw)
    have cost : (U.total w - V.total w) * c = (1 - u) * (U.total w * c) := by rw [← e]; ring
    rw [gauge, ← piece hV hn e, cost]
    exact cover g hf hU.lt.le hs hp hu cp

private lemma law (stock : Stocked P) (g : R.Good P B) (k : R.skin.Good P B)
    (hw : 0 ≤ w) (hh : 0 ≤ h) :
    Law P B w h o (fun U => R.rect (U.band.profile w) h) (gauge R w) := by
  have mono {U V : Stack G} (hU : U.Valid P P.L) (fit : U.total w ≤ B)
      (s : U.Sub V) :=
    g.rect_le (fits (total_veil hU hw) fit) (Band.profile_mono s.band_le le_rfl) h
  refine {
    floor := fun U => ?_
    size := ?_
    mono := mono
    loss := loss g.valid stock k hw hh
    span := ?_
    pay := ?_
  }
  · exact (shift_zero o).symm.trans_le (R.prism.le_strip ..)
  · intro U hU fit
    rw [area, Imprint.rect, R.prism.rk_strip hh, shift_zero,
      g.size (fits (total_veil hU hw) fit), total_mass hU hw]
    ring
  · intro U V W c t hU fit s hb ht hh'
    apply spanning (mono hU fit s.left) (mono hU fit s.right)
      (loss g.valid stock k hw hh hU fit s)
    rw [(smaller g k hw hU fit hb s.left s.left_nonempty).1 ht hh',
      (smaller g k hw hU fit hb s.right s.right_nonempty).1 ht hh',
      (smaller g k hw hU fit hb ⟨rfl, rfl, subset_rfl⟩ hU.labels).1 ht hh',
      s.total]
    ring
  · intro U V c d hU fit s ne hb hd
    exact (smaller g k hw hU fit hb s ne).2 hd

end

private lemma stocked {K : GField} (v : FinPlace K) : Skin.Stocked v.phaseData := by
  intro g h ne he r
  obtain ⟨i, rfl⟩ := v.row_surjective r
  let d := g⁻¹ * i
  have hd : g * d = i := mul_inv_cancel_left _ _
  refine ⟨g * d, h * d, congrArg v.row hd, ?_, fun _ e => ne (mul_right_cancel e), ?_⟩
  · rw [pow_zero, Equiv.Perm.one_apply]
    exact ((v.row_mul_right _ _ d).mpr he.symm).trans (congrArg v.row hd)
  · change v.contact (g * d * (h * d)⁻¹) = v.contact (g * h⁻¹)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

open Thick Fold

theorem chart {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} {L : Panel.Law Ω} {C : Chart A} {ν : Digits} {v : FinPlace P}
    {B w h : ℝ}
    (hg : A.Good L) (hc : C.Law) (hn : FitsCut D ν)
    (hD : B * logPrime r.anchor ≤ D)
    (hcost : B * ((r.phase v).L / (r.phase v).e) ≤ rest D ν)
    (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∃ z, Law (r.phase v) B w h 0 (fun U =>
      (C.prism ν v).strip 0 h (C.mark ν (U.band.profile w))) z := by
  obtain ⟨g, k⟩ := imprint_good hg hc hn hD hcost
  exact ⟨_, law (stocked _) g k hw hh⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split
