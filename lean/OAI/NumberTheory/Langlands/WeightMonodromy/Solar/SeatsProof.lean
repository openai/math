module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seats
import OAI.NumberTheory.Langlands.Tensor.Sheet.ForkOps
public import OAI.NumberTheory.Langlands.Tensor.ForkAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI

/-!
# Two-by-two switch inequality via row and column forks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

namespace Soft

open Real

def e (w : ℝ) (f : EReal) := EReal.exp (f / w)

lemma real (w x : ℝ) : ENNReal.ofReal (exp (x / w)) = e w x := by
  rw [← EReal.exp_coe, EReal.coe_div]; rfl

lemma mono {w : ℝ} (hw : 0 < w) : Monotone (e w) := by
  intro x y h
  apply EReal.exp_le_exp_iff.mpr
  change x * (↑(w⁻¹):EReal) ≤ y * ↑(w⁻¹)
  gcongr

lemma widen {w u : ℝ} (hu : 0 < u) (hw : u ≤ w) {x y : EReal} (h : x ≤ y)
    {c : ENNReal} (hc : 1 ≤ c) (hub : e u y ≤ c) : e w x ≤ c := by
  apply (mono (hu.trans_le hw) h).trans
  rcases le_total y 0 with hy|hy
  · exact le_trans (mono (hu.trans_le hw) hy) (by simpa [e])
  · apply le_trans _ hub
    apply EReal.exp_le_exp_iff.mpr
    change y * (↑(w⁻¹):EReal) ≤ y * ↑(u⁻¹)
    gcongr

lemma shift {w : ℝ} (hw : 0 < w) {x y z : EReal}
    (h : e w x ≤ e w y + e w z) (d : EReal) :
    e w (x+d) ≤ e w (y+d) + e w (z+d) := by
  simp only [e, EReal.add_div_of_nonneg_right (show 0 ≤ (w:EReal) from by positivity),
    EReal.exp_add, ← add_mul]
  exact mul_le_mul_left h _

lemma switch {w u p : ℝ} (hp : 0 < p) (hu : p ≤ u) (hw : u ≤ w)
    {f00 f11 f f01 n n0 n1 n00 n01 n10 n11 m : EReal}
    (far : e w f00 + e w f11 ≤ e w f + e w f01)
    (move : f ≤ n + m)
    (near : e u n ≤ e u n0 + e u n1)
    (col₀ : e p n0 ≤ e p n00 + e p n10)
    (col₁ : e u n1 ≤ e u n01 + e u n11)
    {δ a x b c d : ℝ} (hδ : 0 ≤ δ)
    (hf00 : ↑(-δ) ≤ f00) (hf01 : f01 ≤ a) (hf11 : ↑x ≤ f11)
    (hn00 : n00 + m ≤ δ) (hn10 : n10 + m ≤ b) (hn01 : n01 + m ≤ c)
    (hn11 : n11 + m ≤ d) :
    exp (-δ / w) + exp (x / w) ≤ exp (δ / p) + exp (b / p)
      + exp (c / u) + exp (d / u) + exp (a / w) := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [real]
  have up := hp.trans_le hu
  have wp := up.trans_le hw
  apply (add_le_add (mono wp hf00) (mono wp hf11)).trans
  apply far.trans
  refine add_le_add ?_ (mono wp hf01)
  have one : 1 ≤ e p δ + e p b := by
    apply le_add_right
    rw [← real, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_exp (by positivity))
  rw [add_assoc (_ + _)]
  apply widen up hw move (le_add_right one)

  exact (shift up near m).trans (add_le_add
    (widen hp hu le_rfl one
      ((shift hp col₀ m).trans (add_le_add (mono hp hn00) (mono hp hn10))))
    ((shift up col₁ m).trans (add_le_add (mono up hn01) (mono up hn11))))

end Soft

open Bose Tensor Thread Real
open scoped Classical

namespace Hall

variable {H : Hall} {K : Type} [Field K]
variable [ConnectAPI] [ForkAPI] [WidthAPI] {p : Price Space K} {τ}

lemma point (hp : p.MetricLaw τ) (hs : τ.side = 0) (fits : H.Fits)
    {δ a b c c' x : ℝ} (hδ : 0 ≤ δ) (h : H.Seats p δ a b c c' x) :
    exp (-δ / H.far) + exp (x / H.far) ≤
      exp (δ / H.cheap) + exp (b / H.cheap) + exp (c / H.near) +
        exp (c' / H.near) + exp (a / H.far) := by
  obtain @⟨I, _, _, l, l', r, r', hl, hl', hr, hr', f, ha, hx, n, hb, hc, hc'⟩ := h
  rw [Rev.zero] at f ha hx

  let φ : Space → Space := (pt (-H.d) 0 + ·)
  let L := Sheet.fork H.L l l'
  let R := Sheet.fork H.R r r'
  have ne : (H.pull H.R).Nonempty := H.neR.image _
  have Ls : L.support ⊆ H.L := Sheet.support_fork H.neL hl hl'
  have rB' : (r.place φ).support ⊆ H.pull H.B := by
    rw [Sheet.support_place]
    exact Finset.image_subset_image hr
  have rR := hr.trans H.sub
  have rR' : (r.place φ).support ⊆ H.pull H.R :=
    rB'.trans (Finset.image_subset_image H.sub)
  have r'R' : (r'.place φ).support ⊆ H.pull H.R := by
    rw [Sheet.support_place]
    exact Finset.image_subset_image hr'
  have move := Rev.move (ConnectAPI.connectLaw hp hs) L R H.nonneg
  have e : R.place φ = Sheet.fork (H.pull H.R) (r.place φ) (r'.place φ) :=
    Sheet.place_fork H.neR rR hr' φ
  rw [Rev.zero, rev, connect, e] at move
  have F := hp.toLaw.fork hs
  have width (s : Finset Space) := (hp.toLaw.width_eq hs hp.gap_eq s).symm
  have pn := fits.pos.trans_le fits.small
  have far := F.switch H.neL H.neR hl hl' rR hr' (width _) (pn.trans_le fits.large) dotProduct
  have near := F.right ne (Finset.subset_union_right (s₁ := H.L))
    (Ls.trans Finset.subset_union_left) rR' r'R' (width _) pn dotProduct

  have col₀ := F.left H.neL (v := H.L ∪ H.pull H.B) Finset.subset_union_left hl hl'
    (rB'.trans Finset.subset_union_right) (width _) fits.pos dotProduct
  have col₁ := F.left H.neL (v := H.L ∪ H.pull H.R) Finset.subset_union_left hl hl'
    (r'R'.trans Finset.subset_union_right) (width _) pn dotProduct
  exact Soft.switch fits.pos fits.small fits.large far move near col₀ col₁ hδ f ha hx n hb hc hc'

end Hall

theorem seats [ConnectAPI] [ForkAPI] [WidthAPI] [SheetAPI] :
    SeatsAPI where
  switch hp hs fits := Hall.switch_of_pointwise hp.toLaw (Hall.point hp hs fits)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
