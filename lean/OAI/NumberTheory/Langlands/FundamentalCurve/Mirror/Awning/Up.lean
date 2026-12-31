module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Awning

/-! Width allocation. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n} {l : Λ}

namespace Awning

variable {p : n → ℤ} {d : ℤ}

lemma Up.neg (h : Up T p d) : Up T (-p) d := by simpa [Up,deg,mulVec_neg] using h

lemma Up.mono (h : Up T p d) {e} (he : d ≤ e) : Up T p e :=
  ⟨h.1.trans_le he,fun l => (h.2 l).trans_le (by gcongr)⟩

lemma Up.zero (hd : 0 < d) : Up T 0 d := by simp [Up,deg,hd]

lemma Up.wide (h : Up T p d) (l) : Marker.wide T l p (d+deg (T l) p) := by
  simpa [Marker.wide,Up] using h

lemma up_of_wide (h : wide T l p d) : Up T p (d-deg (T l) p) := h

open Filter in
lemma up_final [Fintype Λ] (T : Shifts Λ n) (p) :
    ∀ᶠ d in atTop, Up T p d := by
  unfold Up
  rw [eventually_and, eventually_all]
  refine ⟨eventually_gt_atTop 0, fun i => ?_⟩
  filter_upwards [eventually_gt_atTop (-deg (T i) p)] with d hd
  omega

lemma up_query {J : Type} [Fintype J] {q : Hull.Query n J}
    (h : q.Good 0) (hs : ∀ l, q.Good (T l)) :
    Up T q.p q.degree :=
  ⟨by simpa [Hull.Query.actual,deg] using h.pos, fun l => (hs l).pos⟩

lemma up_surface {L B} (hs : Suitable T L B) {z} (hz : z ≠ 0) :
    Up T (L *ᵥ z) (deg B z) :=
  ⟨hs.pos.2 _ hz, fun l => by simpa [shifted,deg_pull] using (hs.each l).2 _ hz⟩

end Awning

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
