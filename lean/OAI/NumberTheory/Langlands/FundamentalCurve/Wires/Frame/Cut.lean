module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.Sparse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rank

/-!
# Choosing fresh rows for a pool split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable (F : W.Frame d)

/-- Source, kernel and quotient words, and the spare rows used in setting up the
split. -/
structure CutData (x : d.R) where
  p : P.Move
  B : Block P
  f : Mor B.u.obj B.u.obj
  read : d.move p x = F.put B.u f
  ker : B.fork.IsKernel f
  valid : B.fork.Valid (fun _ _ => W.score.Strict)
  uv : Disjoint B.u.rows B.v.rows
  uw : Disjoint B.u.rows B.w.rows
  fresh_v : ∀ i, p i ∉ B.v.rows
  fresh_w : ∀ i, p i ∉ B.w.rows
  J : Set P.I
  count : J.Countable
  fixes : ∀ i ∉ J, p i = i
  inside : ↑B.u.rows ⊆ J

variable {F} [W.Laws] {s : Scores A d.R}

theorem Good.exists_live_fork (hF : F.Good s) (split : W.KerSplit)
    (u : P.Word) (f : Mor u.obj u.obj) (hr : s.rat (F.put u f))
    (h0 : 0 < s.rank (F.put u f)) (h1 : s.rank (F.put u f) < 1) :
    ∃ (T : W.Live) (b : Fork (u.obj ⊗ₒ T.1)), b.IsKernel (f ▷ₐ T.1) ∧
      b.Valid (fun _ _ => W.score.Strict) ∧ 0 < W.size b.K ∧ 0 < W.size b.Q := by
  have hu := inv_pos.mp (hF.pres u).pos
  rw [(hF.pres u).rank, ← div_eq_mul_inv, lt_div_iff₀ hu, zero_mul] at h0
  rw [(hF.pres u).rank, ← div_eq_mul_inv, div_lt_iff₀ hu, one_mul] at h1
  obtain ⟨Y,b,hY,hk,hv⟩ := split _ ((hF.pres u).rat_iff.mp hr)
  refine ⟨⟨Y,hY⟩, b, hk, hv, ?_, ?_⟩
  · rw [← add_lt_add_iff_right (W.size b.Q), b.size, zero_add, W.size_tensor,
      ← hk.rank, (W.whisker Y hY).rank]
    exact mul_lt_mul_of_pos_right h1 hY
  · rw [← hk.rank, (W.whisker Y hY).rank]
    exact mul_pos h0 hY

set_option backward.isDefEq.respectTransparency.types false in
private inductive Row
  | amp
  | ker
  | quot
  deriving Fintype

open Cardinal

/-- Make the choices for a split, working also with a finer coloring; blank
gives the colors requested for fresh wires. All positions affected on the source side
lie in a countable set missing a prescribed small set (assuming support avoids it). -/
theorem Good.exists_cut (hF : F.Good s) (split : W.KerSplit)
    {x : d.R} (hr : s.rat x) (h0 : 0 < s.rank x) (h1 : s.rank x < 1)
    (D : Set P.I) (hD : #D < P.κ)
    (hx : ∃ t : Finset P.I, Disjoint ↑t D ∧ x ∈ d.onWord t)
    {T : Type*} (color : P.I → T) (wire : T → W.Live) (blank : W.Live → T)
    (ha : ∀ t, P.κ ≤ #{i | color i = t})
    (hc : ∀ i, wire (color i) = P.wire i)
    (hb : ∀ w, wire (blank w) = w) :
    ∃ c : F.CutData x, Disjoint c.J D ∧
      (∀ i, color (c.p i) = color i) ∧
      (∀ i ∈ c.B.v.rows, color i = blank (P.wire i)) ∧
      (∀ i ∈ c.B.w.rows, color i = blank (P.wire i)) := by
  obtain ⟨t,hdis,hx⟩ := hx
  obtain ⟨u,rfl⟩ := P.exists_word t
  obtain ⟨f,rfl⟩ := hF.exists_put u hx
  obtain ⟨X,b,hk,hv,hK,hQ⟩ := hF.exists_live_fork split u f hr h0 h1
  let ws : Row → W.Live
    | .amp => X
    | .ker => ⟨b.K, hK⟩
    | .quot => ⟨b.Q, hQ⟩
  have hD' : #(D ∪ ↑u.rows : Set P.I) < P.κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt P.aleph0_le hD (Pool.finite_small u.rows))
  obtain ⟨i,p,S,hsc,hs,hi,hfix,hfresh⟩ :=
    Place.sparse_fresh P.aleph0_le color ha _ hD' (blank ∘ ws)
  let q : P.Move := ⟨p.emb, fun j => by rw [← hc, ← hc, p.emb_apply, p.label]⟩
  have ilab (r) : P.wire (i r) = ws r := by rw [← hc, i.label, Function.comp_apply, hb]
  let v (r) := P.single _ _ (ilab r)
  have sdis : Disjoint S (u.rows : Set P.I) := hs.mono_right Set.subset_union_right
  have iv (r) : Disjoint u.rows (v r).rows := by
    simpa [v] using (show i r ∉ u.rows from Set.disjoint_left.mp sdis (hi r))
  let U := u.pair _ (iv .amp)
  have dv (r) (h : Row.amp ≠ r) : Disjoint U.rows (v r).rows := by
    rw [show U.rows = _ from Pool.Word.rows_pair .., Finset.disjoint_union_left]
    exact ⟨iv r, by simpa [v] using i.injective.ne h⟩
  have fresh r j : q j ∉ (v r).rows := by
    change p j ∉ _
    simpa [v] using hfresh j r
  have blank_v (r) : ∀ j ∈ (v r).rows, color j = blank (P.wire j) := by
    intro j hj
    have : j = i r := by simpa [v] using hj
    rw [this, i.label, ilab, Function.comp_apply]
  refine ⟨{
    p := q
    B := ⟨U, v .ker, v .quot, b.ker, b.quot, b.total⟩
    f := f ▷ₐ X.1
    read := ?_
    ker := hk
    valid := hv
    uv := dv _ (by nofun)
    uw := dv _ (by nofun)
    fresh_v := fresh _
    fresh_w := fresh _
    J := S ∪ u.rows
    count := hsc.union u.rows.countable_toSet
    fixes := fun j hj => hfix j (fun h => hj (.inl h))
    inside := ?_
  }, disjoint_sup_left.mpr ⟨hs.mono_right Set.subset_union_left, hdis⟩,
    p.label, blank_v _, blank_v _⟩
  · change _ = F.put (u.pair _ (iv .amp)) (f ▷ₐ (v .amp).obj)
    rw [hF.pair, hF.aid, mul_one]
    exact (d.move_congr (p := q) (q := 1) hx (fun j hj =>
      hfix j (fun h => Set.disjoint_left.mp sdis h hj))).trans (d.move_one _)
  · change (U.rows : Set P.I) ⊆ _
    simp only [U, v, Pool.Word.rows_pair, Pool.Word.rows_single, Finset.coe_union, Finset.coe_singleton]
    exact Set.union_subset Set.subset_union_right
      (Set.singleton_subset_iff.mpr (.inl (hi _)))
