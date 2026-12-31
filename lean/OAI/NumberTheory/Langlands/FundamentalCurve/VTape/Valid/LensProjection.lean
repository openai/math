module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.EnergyLimit

/-! Comparison witnesses for adding an edge profile. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

open Arith Ctx

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

lemma diagonal_disjoint {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) {P M : LProfile G}
    (hm : u - M.mass = P.moment) :
    t.diagonal w u P ⊓ (tLeft _).sub (t.kernel u M) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  have htop := h.act.core_clear (h.neutral hw) (h.clear_top (h.neutral hw))
  have := h.remove (h.core_kernel hw P) htop M hu P.moment_nonneg hm
  simp only [AF.sub_top, inf_top_eq] at this
  rw [diagonal, this, h.sect.rk_sections P.moment_nonneg (h.core_kernel hw P),
    h.capacity_moment hw, mul_zero, rk_bot]

variable {x y z : Ctx R.Bundle} {A B : x.space.Cut} {F P Q M : LProfile G} {w u : ℝ}

omit h [Compatible R] in
private lemma tail_right (x y : Ctx R.Bundle) (M : z.space.Cut) :
    cyl (tailEmb x y z) ((tLeft _).sub M) = (tLeft _).sub M := by
  unfold cyl
  rw [← Emb.insertA_inr (x := y) (y := z) (fun B => B), ← Emb.insertA_trans,
    show (Emb.inr y z).trans (tailEmb x y z) = Emb.inr .. by
      apply Emb.ext; intro; rfl,
    Emb.insertA_inr]

omit h [Compatible R] in
private lemma tail_left (x z : Ctx R.Bundle) (U : y.space.Cut) :
    cyl (tailEmb x y z) ((tRight _).sub U) = (tRight z.space.gen).sub ((tLeft x.space.gen).sub U) := by
  unfold cyl
  rw [← Emb.insertA_inl (x := y) (y := z) (fun B => B), ← Emb.insertA_trans,
    show (Emb.inl y z).trans (tailEmb x y z) = (Emb.inr x y).trans (.inl ..) by
      apply Emb.ext; intro; rfl,
    Emb.insertA_trans, Emb.insertA_inr, Emb.insertA_inl]

lemma joinEdge_disjoint (hw : 0 ≤ w) (hu : 0 ≤ u) (X : (x.pair (t.leaf w)).space.Cut)
    (hm : u - M.mass = P.moment) :
    t.joinEdge x w u X P ⊓ (tLeft _).sub (t.kernel u M) = ⊥ := by
  rw [← tail_right x (t.leaf w) (z := t.leaf u), joinEdge, inf_assoc,
    ← cyl_inf, h.diagonal_disjoint hw hu hm]
  unfold cyl; rw [Emb.insertA_bot, inf_bot_eq]

private lemma tail_masked (x : Ctx R.Bundle) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (F : LProfile G) (hr : P.Rect Q M) :
    cyl (tailEmb x (t.leaf w) (t.leaf u)) (t.diagonal w u P) ⊓
        (tRight _).sub ((tLeft x.space.gen).sub (t.kernel w F)) ≤
      ((tLeft x.space.gen).sub (t.kernel w (F+Q))).boxPlus (t.kernel u M) := by
  have hl := h.diagonal_masked hw hu hr F 0
  rw [h.kernel_zero hu, Sb.tensor_top, zero_add, Sb.boxPlus] at hl
  have hc := Emb.insertA_mono (fun B => B) (tailEmb x (t.leaf w) (t.leaf u)) hl
  rw [Emb.insertA_inf, Emb.insertA_sup] at hc
  erw [Sb.boxPlus, ← tail_right x (t.leaf w) (z := t.leaf u),
    ← tail_left x (t.leaf u) (y := t.leaf w), ← tail_left x (t.leaf u) (y := t.leaf w)]
  exact hc

lemma joinEdge_masked (hw : 0 ≤ w) (hu : 0 ≤ u) (hr : P.Rect Q M) :
    t.joinEdge x w u (t.lens A B w F) P ≤
      (t.lens A B w (F+Q)).boxPlus (t.kernel u M) := by
  rw [joinEdge, cyl, Emb.insertA_inl, lens, lens, Sb.tensor_eq_inf, Sb.tensor_eq_inf,
    Sb.inf_boxPlus, Sb.inf_boxPlus]
  refine le_inf ?_ (le_inf ?_ ?_)
  · exact inf_le_left.trans (((tRight _).sub_mono inf_le_left).trans le_sup_left)
  · exact inf_le_left.trans (((tRight _).sub_mono
      (inf_le_right.trans inf_le_left)).trans le_sup_left)
  · apply le_trans _ (h.tail_masked x hw hu F hr)
    exact le_inf inf_le_right (inf_le_left.trans
      ((tRight _).sub_mono (inf_le_right.trans inf_le_right)))

lemma lens_base (hx : x.Neutral) (hw : 0 ≤ w) :
    t.lens (⊤ : x.space.Cut) B w F = B.tensor (t.kernel w F) := by
  rw [lens, γ, h.sect.sections_top hw hx.space, top_inf_eq]

lemma lens_le (hx : x.Neutral) (hw : 0 ≤ w) :
    t.lens A B w F ≤ t.lens (⊤ : x.space.Cut) B w F := by
  rw [h.lens_base hx hw]
  exact inf_le_right

lemma joinEdge_lens_cut (hx : x.Neutral) (hw : 0 ≤ w) :
    t.joinEdge x w u (t.lens A B w F) P =
      t.joinEdge x w u (t.lens ⊤ B w F) P ⊓
        cyl (.inl ..) (t.γ x w A) := by
  rw [h.lens_base hx hw, joinEdge, joinEdge, lens, cyl_inf, inf_assoc, inf_comm]

end Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.VTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
open ArithmeticIntersections Arith _root_.MeasureTheory Ctx
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Ambient R] [ChargeTensorAPI]

variable {t : VTape R G} (h : t.Valid) {x : Ctx R.Bundle} (hx : x.Neutral)
variable {A B : x.space.Cut} {w w' u : ℝ} {F P Q M : LProfile G}
variable (hu : 0 ≤ u) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hwP : w' - P.mass = w)
variable (hd : (t.k.T u).d (t.kernel u P.rev) = ↑(-(P.mass * rk (t.kernel u P.rev))))
variable (ha : t.s.Core x.space A) (hb : t.s.Core x.space B)
include h hx hu hw hw' hwP hd ha hb

lemma capacity_joinEdge_null {v : ℝ} (hv : 0 ≤ v) :
    ((x.pair (t.leaf w')).pair (t.leaf u)).space.degree.capacity
        (t.joinEdge x w' u (t.lens A B w' F) P) v =
      rk (t.kernel u P.rev) *
        (x.pair (t.leaf w)).space.degree.capacity (t.lens A B w F) v := by
  have hc := h.capacity_moment hu P.rev
  rw [LProfile.moment_rev] at hc
  rw [h.capacity_lens_edge hx hw' hu hv ha hb]
  apply (capacity_tensor_flat (A := (x.pair (t.leaf v)).space) (B := t.k.T u) _ hc hd _).trans
  rw [hwP, h.capacity_lens_swap hx ha hb hw hv]

lemma witness_joinEdge (hr : P.Rect Q M) (hm : u - M.mass = P.moment)
    (hp : 0 < M.mass) (hq : (t.k.T u).Rational (t.kernel u M)) {ε : ℝ}
    (hc : (∫ s, |s - P.moment| ∂hq.quotBundle.slope) ≤ hq.quotBundle.rank * ε) :
    Witness (x.pair (t.leaf w)).space (x.pair (t.leaf w')).space
      (t.lens A B w F) (t.lens ⊤ B w F)
      (t.lens A B w' (F+Q)) (t.lens ⊤ B w' (F+Q)) P.moment ε := by
  have he : hq.quotBundle.rank = t.k.mult * M.mass := by
    have hh := hq.ses.rank
    change (t.k.T u).rank = rk (t.kernel u M) + _ at hh
    rw [h.ranks.source.rank hu, h.rk_kernel hu, max_eq_left (hm.symm ▸ P.moment_nonneg)] at hh
    linarith
  have he' : hq.quotBundle.rank = rk (t.kernel u P.rev) := by
    rw [he, h.rk_kernel hu, LProfile.mass_rev, ← hm, sub_sub_cancel, max_eq_left hp.le]
  have ht := h.act.core_clear hx.space (h.clear_top hx.space)
  have hn := (hx.pair (h.neutral_leaf hw')).pair (h.neutral_leaf hu)
  refine ⟨h.lens_le hx hw', _, _, _, _, _,
    hq.ses.left _, hn.space, he.symm ▸ mul_pos h.mult_pos hp, hc,
    t.joinEdge x w' u (t.lens A B w' F) P, t.joinEdge x w' u (t.lens ⊤ B w' F) P, _,
    h.clear_insert (.inl ..) hn (h.sect.clear_sections hw' ha),
    h.joinEdge_lens_cut hx hw', ?_, ?_, ?_, ?_, ?_⟩
  · erw [Mor.push_le_iff, pull_proj_cyl]
    exact h.joinEdge_masked hw' hu hr
  · erw [Mor.push_le_iff, pull_proj_cyl]
    exact h.joinEdge_masked hw' hu hr
  · rw [ker_proj_right]
    exact h.joinEdge_disjoint hw' hu _ hm
  · intro v hv; rw [he']
    exact h.capacity_joinEdge_null hx hu hw hw' hwP hd ha hb hv
  · intro v hv; rw [he']
    exact h.capacity_joinEdge_null hx hu hw hw' hwP hd ht hb hv

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
