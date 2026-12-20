module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Part

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Dynamo Tally

variable {G : Scale} {A : Arena G} {V : A.Obj} {S : Set V.Aut}
  {L M : Loss V} {X : V.Pt} {c d : G.R}

/-- Global bound at `X` on the descending slope of a loss. -/
structure Slope (L : Loss V) (X : V.Pt) (c : G.R) : Prop where
  nonneg : 0 ≤ c
  bound (Y : V.Pt) : L X - L Y ≤ c * X.d Y

lemma Slope.mono (h : L.Slope X c) (e : c ≤ d) : L.Slope X d :=
  ⟨h.nonneg.trans e, fun Y => (h.bound Y).trans (by cash)⟩

lemma Slope.add (h : L.Slope X c) (k : M.Slope X d) : (L+M).Slope X (c+d) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun Y => ?_⟩
  rw [add_apply, add_apply]; cash [h.bound Y, k.bound Y]

lemma Slope.smul (h : L.Slope X c) (hd : 0 ≤ d) : (d • L).Slope X (d*c) := by
  refine ⟨mul_nonneg hd h.nonneg, fun Y => ?_⟩
  rw [smul_apply, smul_apply]; cash [h.bound Y]

lemma Slope.div (h : (d • L).Slope X c) (hd : 0 < d) : L.Slope X (c/d) := by
  refine ⟨div_nonneg h.nonneg hd.le, fun Y => ?_⟩
  have k := h.bound Y
  rw [smul_apply, smul_apply] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]; cash

variable [A.BoxCompact]

lemma prox_slope (L : Loss V) (w) (Z) :
    L.Slope (L.prox w Z) (w.E (fun p => (L.prox w Z).d (Z p))) := by
  let X := L.prox w Z
  constructor
  · focus_sum; exact fun _ => Pt.d_nonneg ..
  · intro Y
    refine le_trans (show L X - L Y ≤ fid w Z Y - fid w Z X - X.d Y ^ 2/2 by
      cash [L.gap w Z Y]) ?_
    unfold fid
    focus_sum; intro p; cash [Y.d_triangle X (Z p), Y.d_comm X]

lemma slope_of_pulses (nn : 0 ≤ c)
    (h : ∀ (t : G.R), 0 < t → t < 1 →
      let P := (t • L).prox .unary (fun _ => X)
      L X - L P ≤ c * X.d P) :
    L.Slope X c := by
  refine ⟨nn, fun Y => le_by_small (c^2) (fun t p q => ?_)⟩
  let P := (t • L).prox .unary (fun _ => X)
  have delta : L X - L P ≤ c * X.d P := h t p q
  have gap (Z) : t * L P + X.d P ^ 2 / 2 + P.d Z ^ 2 / 2 ≤ t * L Z + X.d Z ^ 2 / 2 := by
    rw [X.d_comm P, X.d_comm Z]
    simpa only [fid_diag, smul_apply, max_eq_left p.le] using
      (t • L).gap .unary (fun _ => X) Z
  have d : X.d P ≤ t*c := by
    have := gap X
    rw [P.d_comm X,Pt.d_self] at this
    cash -zeta
  have a : t * (L P - L Y) ≤ X.d P * X.d Y := by
    cash -zeta [gap Y, X.d_triangle P Y]
  have b : L P - L Y ≤ c * X.d Y := by cash -zeta
  cash -zeta

lemma Part.slope (h : Part S L M) (comm : ∀ i ∈ S, ∀ j ∈ S, Commute i j)
    (hm : M.Slope X c) : L.Slope X c := by
  obtain ⟨R,r,rfl⟩ := h.split
  apply slope_of_pulses hm.nonneg
  intro t _ _ P
  have k : R P ≤ R X := by
    simpa only [Weights.E_const] using
      r.cross (h.small.smul t) comm .unary (fun _ => X)
  have b := hm.bound P
  rw [add_apply, add_apply] at b
  cash

end OAI.NumberTheory.RankCircuits.Arena.Loss
