module

public import OAI.NumberTheory.Langlands.DSeries.Aligned
public import OAI.NumberTheory.Langlands.DelayData.MovesDef

/-!
# Moving phase bounds in ultralimits

We work with a simultaneous bound on both the phase displacement
and the mass cost (`Moves`).
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Filter Topology

namespace DelayData.Moves

variable {C E : TriCat} {d : DelayData C} {e : DelayData E}
  {F : C ⥤ E} {δ k : ℝ}

lemma mono (h : d.Moves e F δ k) {δ' k' : ℝ} (l : δ ≤ δ') (l' : k ≤ k') :
    d.Moves e F δ' k' := by
  refine ⟨h.exact, ?_⟩
  intro S hS T hT ε hε
  obtain ⟨P, Q, ⟨hs, hm⟩, ht⟩ := h.joint S hS T hT hε
  exact ⟨P, Q, ⟨hs.mono l, fun X => (hm X).trans
    (mul_le_mul_of_nonneg_right l' (P.mass_nonneg _))⟩, ht⟩

lemma base (h : d.Moves e F δ k) :
    d.base.Sends e.base F (d.K + δ + e.K) := by
  obtain ⟨P, Q, g, p, q, _⟩ := h.joint _ Set.finite_empty _ Set.finite_empty zero_lt_one
  exact (p.disp.sends.trans g.1).trans q.disp.symm.sends

lemma mass (h : d.Moves e F δ k) (X : C) :
    e.mass (F.obj X) ≤ k * d.mass X := by
  rcases le_total k 0 with hk | hk
  · obtain ⟨P, Q, g, p, q, _⟩ := h.joint _ Set.finite_empty _ Set.finite_empty zero_lt_one
    exact (q.mass _).trans ((g.2 X).trans (mul_le_mul_of_nonpos_left (p.mass X) hk))
  · obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    have t := (ht.const_add (d.mass X)).const_mul k
    rw [add_zero] at t
    apply ge_of_tendsto' t
    intro n
    obtain ⟨P, Q, g, _, q, m, _⟩ := h.joint _ (Set.finite_singleton X) _ Set.finite_empty (hu n)
    exact (q.mass _).trans ((g.2 X).trans (mul_le_mul_of_nonneg_left (m X rfl) hk))

end DelayData.Moves

lemma Price.moves_delay {C E : TriCat} {P : Price C} {Q : Price E}
    {F : C ⥤ E} {δ k : ℝ} (hf : TriCat.Exact F)
    (hs : P.Sends Q F δ) (hm : ∀ X, Q.mass (F.obj X) ≤ k * P.mass X) :
    P.delay.Moves Q.delay.toDelayData F δ k :=
  ⟨hf, fun _ _ _ _ _ hε => ⟨P, Q, ⟨hs, hm⟩, P.fits_delay, Q.fits_delay,
    fun _ _ => le_add_of_nonneg_right hε.le, fun _ _ => le_add_of_nonneg_right hε.le⟩⟩

namespace DSeries

variable {I : Type*} {U : UFrame I} {C E : I → TriCat.{0}}

@[expose] def Moves (s : DSeries U C) (t : DSeries U E)
    (F : ∀ i, C i ⥤ E i) (δ k : ℝ) : Prop :=
  ∀ᶠ i in U.f, (s.d i).Moves (t.d i).toDelayData (F i) δ k

namespace Moves
variable {s : DSeries U C} {t : DSeries U E} {F : ∀ i, C i ⥤ E i} {δ k p : ℝ}
  {X : ∀ i, C i} (h : s.Moves t F δ k)
include h

lemma bulk (hx : s.Bulk X) : t.Bulk (fun i => (F i).obj (X i)) := by
  obtain ⟨a, b, hx'⟩ := hx.band
  obtain ⟨c, hc⟩ := s.bddK
  obtain ⟨d, hd⟩ := t.bddK
  obtain ⟨m, hm⟩ := (hx.tendsto_mass.const_mul k).isBoundedUnder_le
  refine ⟨⟨a-(c+δ+d+1), b+(c+δ+d+1), ?_⟩, ⟨m, ?_⟩⟩
  · filter_upwards [h, hx', hc, hd] with i hi xi ci di
    have hb := hi.base.strict (e := c+δ+d+1) (by linarith)
    exact ⟨hb.high xi.1, hb.low xi.2⟩
  · filter_upwards [h, hm] with i hi mi
    exact (hi.mass _).trans mi

lemma neg (hx : s.Neg X) : t.Neg (fun i => (F i).obj (X i)) := by
  unfold Neg at *
  exact squeeze_zero' (Eventually.of_forall fun i => (t.d i).mass_nonneg _)
    (Eventually.mono h fun _ hi => hi.mass _) (by simpa using hx.const_mul k)

lemma mass (hx : s.Bulk X) : t.mass (fun i => (F i).obj (X i)) ≤ k * s.mass X :=
  le_of_tendsto_of_tendsto (h.bulk hx).tendsto_mass (hx.tendsto_mass.const_mul k)
    (Eventually.mono h fun _ hi => hi.mass _)

variable [U.CI]

lemma aligned (hx : s.Bulk X) :
    ∃ P Q, s.Aligned P X ∧ t.Aligned Q (fun i => (F i).obj (X i)) ∧
      ∀ᶠ i in U.f, (P i).Sends (Q i) (F i) δ ∧
        ∀ Y, (Q i).mass ((F i).obj Y) ≤ k * (P i).mass Y := by
  obtain ⟨ε, hε, ht⟩ := exists_pos U
  have : ∀ i, Nonempty (Price (C i)) := fun i => ⟨(s.d i).base⟩
  have : ∀ i, Nonempty (Price (E i)) := fun i => ⟨(t.d i).base⟩
  obtain ⟨P,hP⟩ := U.eventually_exists.mp (Eventually.mono h fun i hi =>
    hi.joint _ (Set.finite_singleton (X i)) _ (Set.finite_singleton ((F i).obj (X i))) (hε i))
  obtain ⟨Q,hQ⟩ := U.eventually_exists.mp hP
  refine ⟨P, Q, s.aligned_of_le ht hx ?_ ?_, t.aligned_of_le ht (h.bulk hx) ?_ ?_,
    hQ.mono fun _ hi => hi.1⟩
  · exact hQ.mono fun _ hi => hi.2.1
  · exact hQ.mono fun _ hi => hi.2.2.2.1 _ rfl
  · exact hQ.mono fun _ hi => hi.2.2.1
  · exact hQ.mono fun _ hi => hi.2.2.2.2 _ rfl

lemma ge (hx : s.Bulk X) (hg : s.Ge p X) :
    t.Ge (p-δ) (fun i => (F i).obj (X i)) := by
  obtain ⟨P, Q, hp, hq, hg'⟩ := h.aligned hx
  rw [hq.bulk.ge_iff_r]
  intro r hr
  let a := r+1+δ
  have hn := hp.neg_lower tendsto_const_nhds (s.ge_iff.mp hg a (by unfold a; linarith))
  have ht := ((hp.lower _).mass_zero hn).const_mul k
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (hq.tendsto_r r) <|
    squeeze_zero' (Eventually.of_forall fun i => (Q i).r_nonneg _ _) ?_ ht
  filter_upwards [h, hg'] with i hi gi
  have z := gi.1.ge ((P i).high_ge ((P i).upper_high a (X i)))
  rw [show a - δ = r+1 by exact add_sub_cancel_right ..] at z
  apply ((Q i).r_triangle r (((P i).cut a (X i)).ext.map hi.exact)).trans
  rw [(Q i).r_ge z, zero_add]
  exact ((Q i).r_le_mass _ _).trans (gi.2 _)

lemma low (hx : s.Bulk X) (hl : s.Low p X) :
    t.Low (p+δ) (fun i => (F i).obj (X i)) := by
  obtain ⟨P, Q, hp, hq, hg⟩ := h.aligned hx
  rw [hq.bulk.low_iff_r]
  intro r hr
  let b := r-δ
  have hn := hp.neg_upper_of_lt tendsto_const_nhds hl (show p < b by unfold b; linarith)
  have ht := ((hp.upper _).mass_zero hn).const_mul k
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (hq.tendsto_r r) <|
    squeeze_zero' (Eventually.of_forall fun i => (Q i).r_nonneg _ _) ?_ ht
  filter_upwards [h, hg] with i hi gi
  have z := gi.1.low ((P i).lower_low b (X i))
  rw [show b + δ = r by exact sub_add_cancel ..] at z
  apply ((Q i).r_triangle r (((P i).cut b (X i)).ext.map hi.exact)).trans
  rw [(Q i).r_low z, add_zero]
  exact ((Q i).r_le_mass _ _).trans (gi.2 _)

end Moves
end DSeries
end OAI.NumberTheory.Langlands
