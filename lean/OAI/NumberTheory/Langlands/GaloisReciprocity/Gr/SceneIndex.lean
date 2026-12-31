module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Scene.Basic

/-!
# Levelness of index cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

variable {w : ℝ} {a b : Ix}

private theorem spare (ha : 0 ≤ a) (hle : a.degree ≤ w) :
    ∃ b : Ix, 0 ≤ b ∧ b.degree = w - a.degree ∧ a ⊓ b = 0 := by
  obtain ⟨p, hp⟩ := Finset.exists_notMem a.support
  rw [Finsupp.notMem_support_iff] at hp
  have h0 := sub_nonneg.mpr hle
  refine ⟨Finsupp.single p (w - a.degree), Finsupp.single_nonneg.mpr h0,
    Finsupp.degree_single .., ?_⟩
  ext q
  rw [Finsupp.inf_apply, Finsupp.zero_apply]
  rcases eq_or_ne q p with rfl|hne
  · rw [hp, Finsupp.single_eq_same, inf_eq_left.mpr h0]
  · rw [Finsupp.single_eq_of_ne hne]; exact inf_eq_right.mpr (ha q)

private theorem deg_smul (t : ℝ) (c : Ix) : (t • c).degree = t * c.degree := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add _ _ _ _ _ ih =>
    rw [smul_add, Finsupp.smul_single, map_add, map_add, ih, Finsupp.degree_single,
      Finsupp.degree_single, mul_add, smul_eq_mul]

private theorem clip (ha : 0 ≤ a) (hw : 0 ≤ w) :
    ∃ c : Ix, 0 ≤ c ∧ c ≤ a ∧ c.degree = min w a.degree := by
  rcases le_or_gt a.degree w with h|h
  · exact ⟨a, ha, le_rfl, (min_eq_right h).symm⟩

  · have d := hw.trans_lt h
    refine ⟨(w / a.degree) • a, fun p => ?_, fun p => ?_, ?_⟩
    · rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (div_nonneg hw d.le) (ha p)
    · rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left (ha p) ((div_le_one d).mpr h.le)
    · rw [deg_smul, div_mul_cancel₀ _ d.ne', min_eq_left h.le]

section
variable {S : Arith} {x : Node S} (hx : x.Valid 1 w)

include hx

theorem index_le (ha : 0 ≤ a) (h : a ≤ b) : x.L a ≤ x.L b :=
  sup_eq_right.mp ((hx.sup ha (ha.trans h)).symm.trans (congrArg _ (sup_eq_right.mpr h)))

private theorem index_rank (ha : 0 ≤ a) : rk (x.L a) = min w a.degree :=
  (hx.rank_L ha).trans (one_mul _)

private theorem index_top (ha : 0 ≤ a) (h : w ≤ a.degree) : x.L a = ⊤ :=
  eq_of_le_of_rk_ge le_top (by
    rw [index_rank hx ha, min_eq_left h, Sb.rk_top]; exact ((hx.rank).trans (one_mul _)).le)

private theorem index_meet (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a ⊔ b).degree ≤ w) :
    x.L a ⊓ x.L b = x.L (a ⊓ b) := by
  have hab := le_inf ha hb
  symm
  refine eq_of_le_of_rk_ge (le_inf (index_le hx hab inf_le_left) (index_le hx hab inf_le_right)) ?_
  have aw := (Ix.degree_le (show a ≤ a ⊔ b from le_sup_left)).trans h

  have bw := (Ix.degree_le (show b ≤ a ⊔ b from le_sup_right)).trans h
  have iw := (Ix.degree_le (show a ⊓ b ≤ a from inf_le_left)).trans aw
  have e := rk_sup_add_rk_inf (x.L a) (x.L b)
  rw [← hx.sup ha hb, index_rank hx (ha.trans le_sup_left), index_rank hx ha, index_rank hx hb,
    min_eq_right aw, min_eq_right bw, min_eq_right h, ← map_add, ← inf_add_sup a b, map_add] at e
  rw [index_rank hx hab, min_eq_right iw]
  linarith only [e]

private theorem index_same (ha : 0 ≤ a) (hle : a ≤ b)
    (e : a.degree = min w b.degree) : x.L a = x.L b :=
  eq_of_le_of_rk_ge (index_le hx ha hle) (by
    rw [index_rank hx ha, index_rank hx (ha.trans hle), e, min_eq_right (min_le_left ..)])

end

namespace Scene.Path

variable [∀ i, (A i).R.Coherent] {s : Scene r n}

private theorem floor (h : s.Path) {v} (g : Hop w v a) :
    ∀ᶠ i in U.f,
      (s.rail w).bill s.k ⊤ i - (s.rail v).bill s.k ⊤ i ≤
        (s.rail w).bill s.k (s.L w a) i := by
  filter_upwards [h.valid, (h.admits g).often] with i hi hs
  rw [sub_le_iff_le_add']
  refine hs.paid (s.k i) (x := ⊤) (y := ⊤) (z := s.L w a i) ?_ ?_
  · rw [Mor.push_top]
    exact (((s.rail w).X i).epic_map _ (hi.link g).epic).range
  · rw [top_inf_eq]
    exact (hi.link g).ker

private theorem pair (h : s.Path) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : b.degree = w - a.degree) (hd : a ⊓ b = 0) :
    ∀ᶠ i in U.f,
      (s.rail w).bill s.k (s.L w a) i + (s.rail w).bill s.k (s.L w b) i ≤
        (s.rail w).bill s.k ⊤ i := by
  have eq : (a ⊔ b).degree = w := by
    have e := congrArg Finsupp.degree (inf_add_sup a b)
    rw [hd, zero_add, map_add, he] at e
    linarith only [e]
  filter_upwards [h.node hw] with i hi
  have bot : s.L w a i ⊓ s.L w b i = ⊥ := by
    unfold Scene.L
    rw [index_meet hi ha hb eq.le, hd]

    exact (eq_of_le_of_rk_ge bot_le (by
      rw [index_rank hi le_rfl, map_zero, min_eq_right hw, rk_bot])).symm
  have top : s.L w a i ⊔ s.L w b i = ⊤ :=
    (hi.sup ha hb).symm.trans (index_top hi (ha.trans le_sup_left) eq.ge)
  have p := bill_sup (s.c w i) (s.k i) bot
  rw [top] at p
  exact p

theorem level_L (h : s.Path) (hw : 0 ≤ w) (ha : 0 ≤ a) :
    s.Level w (s.L w a) := by
  rcases le_total w a.degree with e|e
  · exact (h.level hw).congr ((h.node hw).mono fun _ hi => (index_top hi ha e).symm)
  obtain ⟨b, hb, he, hd⟩ := spare ha e
  have ga := Hop.of_le ha e
  have gb : Hop w a.degree b := ⟨hb, Ix.degree_nonneg ha, by rw [he, sub_sub_cancel]⟩
  have low := Tendsto.sub (h.level hw) (h.level ga.tgt)
  rw [sub_self] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (h.level gb.tgt) (h.floor ga)
  filter_upwards [h.pair hw ha hb he hd, h.floor gb] with i hi hk
  change (s.rail w).bill s.k (s.L w a) i ≤ (s.rail a.degree).bill s.k ⊤ i
  linarith only [hi,hk]

theorem final_sup [∀ i p, ((A i).prime p).canSpec.Good]
    (h : s.Path) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.final.node w).L (a ⊔ b) = (s.final.node w).L a ⊔ (s.final.node w).L b := by
  refine s.send_sup (h.read_L hw ha).1 (h.read_L hw hb).1 ?_
  have hab : 0 ≤ a ⊔ b := ha.trans le_sup_left
  obtain ⟨c, hc, hle, eq⟩ := clip hab hw
  have hx := le_inf hc ha
  have hy := le_inf hc hb
  have join : c ⊓ a ⊔ c ⊓ b = c := by
    ext p
    rw [Finsupp.sup_apply, Finsupp.inf_apply, Finsupp.inf_apply, ← inf_sup_left]
    exact inf_eq_left.mpr (hle p)
  refine (s.rack w).dry_fill (h.ready hw) (h.level_L hw hx) (h.level_L hw hy)
    (h.level_L hw hab) ?_ ?_
  · apply (h.level_L hw (le_inf hx hy)).congr
    filter_upwards [h.node hw] with i hi
    exact (index_meet hi hx hy (by rw [join, eq]; exact min_le_left ..)).symm
  · filter_upwards [h.node hw] with i hi
    refine ⟨index_le hi hx inf_le_right, index_le hi hy inf_le_right, (hi.sup ha hb).symm, ?_⟩
    unfold Scene.L
    rw [← hi.sup hx hy, join]
    exact index_same hi hc hle eq

end Scene.Path

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
