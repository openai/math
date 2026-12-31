module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FarScores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Flat

/-!
# Agreement on short windows

`fc:binary:short`. The far and fixed evaluations differ negligibly
on sufficiently short windows. We do the induction at each single
address; uniformity around the address follows by rank continuity
and monotonicity. Use that the score `q` is already normalized by
the window duration.

Inputs:
* exact far-duration formula for outer profiles of denominators;
* unary case (return matching).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Ground Scores Filter Topology TimeGroup
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {M : Type} [AddCommGroup M]

namespace Ground

/-- Windows shrinking uniformly near a far-place ultrafilter. -/
abbrev shrink (γ : Ultrafilter G.Far) :=
  (γ : Filter G.Far) ×ˢ 𝓝[>] (0 : ℝ)

end Ground

namespace Scores

def Short (s : Scores A M) (γ : Ultrafilter G.Far) (f : G.Z → G.Z → M) : Prop :=
  ∀ a (ε : ℝ), 0 < ε → ∀ᶠ ic in shrink γ,
    s.q (A.inc ic.1.pt) (ic.1.duration a * ic.2) (f (a / ic.1.jump) 1 - f a 1) < ε

variable (s : Scores A M) [s.Laws]

omit [G.Places] in
theorem q_triangle {p x y z} (hx : s.StrictAt p x) (hy : s.StrictAt p y)

    (hz : s.StrictAt p z) (v) :
    s.q p v (x - z) ≤ s.q p v (x - y) + s.q p v (y - z) := by
  simpa using s.q_add v (hx.sub hy) (hy.sub hz)

variable {s} {γ : Ultrafilter G.Far} {f : G.Z → G.Z → M}

theorem short_iff (hf : s.Eligible f) : s.Short γ f ↔
    ∀ a (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : G.Far in γ,
      s.q (A.inc i.pt) (i.duration a * c) (f (a / i.jump) 1 - f a 1) < ε := by
  constructor
  · intro h a ε he
    obtain ⟨u, hu, v, hv, sub⟩ := mem_prod_iff.mp (h a ε he)
    obtain ⟨c, hc, hc'⟩ := Filter.nonempty_of_mem (inter_mem hv self_mem_nhdsWithin)
    exact ⟨c, hc', mem_of_superset hu (fun i hi => sub (a := (i, c)) ⟨hi, hc⟩)⟩
  · intro h a ε he
    obtain ⟨c, hc, h⟩ := h a ε he
    have small : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ≤ c :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc)
    filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually small] with ic hi hle
    exact (s.q_mono (((hf.strict _ _).sub (hf.strict _ _)).strictAt _)
      (mul_le_mul_of_nonneg_left hle (ic.1.duration_pos _).le)).trans_lt hi

theorem Short.near (h : s.Short γ f) (hf : s.Eligible f) (a) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 a, ∀ᶠ i : G.Far in γ,
      s.q (A.inc i.pt) (i.duration b * c) (f (b / i.jump) 1 - f a 1) < ε := by
  obtain ⟨c, hc, u⟩ := (short_iff hf).mp h a _ (half_pos he)
  refine ⟨c / 2, half_pos hc, ?_⟩
  have e : scale a * (c / 2)<scale a * c :=
    mul_lt_mul_of_pos_left (half_lt_self hc) (scale_pos _)
  have t : ∀ᶠ b in 𝓝 a, scale b * (c / 2) ≤ scale a * c :=
    ((continuous_scale.mul continuous_const).tendsto a).eventually_le_const e
  filter_upwards [hf.near a (half_pos he), t] with b hb ht
  filter_upwards [u] with i hi
  have v : i.duration b * (c / 2) ≤ i.duration a * c := by
    simpa [Far.duration, mul_assoc] using mul_le_mul_of_nonneg_left ht (farWeight_pos i.prime).le
  have ha₀ := (hf.strict a 1).strictAt (A.inc i.pt)
  have ha₁ := (hf.strict (a / i.jump) 1).strictAt (A.inc i.pt)
  have hb₁ := (hf.strict (b / i.jump) 1).strictAt (A.inc i.pt)
  exact (s.q_mono (hb₁.sub ha₀) v).trans_lt
    ((s.q_triangle hb₁ ha₁ ha₀ _).trans_lt ((add_lt_add
      ((s.q_le _ (hb₁.sub ha₁)).trans_lt (hb _)) hi).trans_le (add_halves ε).le))

theorem Short.limit {g : ℕ → G.Z → G.Z → M} (h : ∀ n, s.Short γ (g n))
    (hg : ∀ n, s.Eligible (g n)) (hf : ∀ x y, s.Strict (f x y))
    (u : s.UnifRank (fun i => Function.uncurry (g i)) (Function.uncurry f)) :
    s.Short γ f := by
  intro a ε he
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := (u _ hp).exists
  filter_upwards [h n a _ hp] with i hi
  let b := a / i.1.jump
  let p := A.inc i.1.pt
  have fa := (hf a 1).strictAt p
  have fb := (hf b 1).strictAt p
  have ga := ((hg n).strict a 1).strictAt p
  have gb := ((hg n).strict b 1).strictAt p
  have hb : s.rank (f b 1 - g n b 1) < ε / 3 := by rw [s.rk_symm]; exact hn (b, 1)
  exact (s.q_triangle fb gb fa _).trans_lt
    ((add_lt_add ((s.q_le _ (fb.sub gb)).trans_lt hb)
      ((s.q_triangle gb ga fa _).trans_lt (add_lt_add hi
        ((s.q_le _ (ga.sub fa)).trans_lt (hn (a, 1)))))).trans_le (by linarith))

end Scores

variable {k : Type} [Field k] {W : Wires A k} {X Y Z : W.C} [W.Laws]

namespace Wires

omit [G.Places] in
/-- Composition error, in a version suited to cancellation in division. -/
theorem q_cancel {x x' : Mor X Y} {y y' : Mor Y Z} {p}
    (hx : W.score.StrictAt p x) (hx' : W.score.StrictAt p x')
    (hy : W.score.StrictAt p y) (hy' : W.score.StrictAt p y')
    {r} (hr : W.score.StrictAt p r) (hyr : y ≫ₐ r = aid _) (v) :
    W.score.q p v (x - x') ≤ W.score.q p v ((x ≫ₐ y) - (x' ≫ₐ y')) +
      W.score.q p v (y - y') := by
  have h₀ := W.seq.q_left v ((hx.sub hx').seq hy) hr
  rw [Mor.seq_assoc, hyr, Mor.seq_aid, Mor.sub_seq] at h₀
  have h₁ := W.score.q_triangle (hx.seq hy) (hx'.seq hy') (hx'.seq hy) v
  refine h₀.trans (h₁.trans (add_le_add le_rfl ?_))
  rw [← Mor.seq_sub, ← W.score.q_neg v (hy.sub hy'), neg_sub]
  exact W.seq.q_right _ hx' (hy'.sub hy)

namespace Denoms

variable {D : W.Denoms} {γ : Ultrafilter G.Far}

/-- Exact far formula for denominators and unary matching. -/
structure HasShort (D : W.Denoms) (γ : Ultrafilter G.Far) : Prop where
  escape : ↑γ ≤ Far.escape G
  exactD {X Y : W.C} {U d} (h : D.Has (X := X) (Y := Y) U d) (a) :
    ∀ᶠ i : G.Far in γ, G.D U (a / i.jump) 1 i.pt = ENNReal.ofReal (i.duration a * U a)
  unary {X Y : W.C} {m : Mor X Y} (h : W.score.Strict m) :
    W.score.Short γ (fun x _ => W.score.tr x m)

variable [D.Laws] [G.CalibrationRules]

omit [G.CalibrationRules] [W.Laws] in
theorem HasShort.pole (H : D.HasShort γ)
    {U d} (hd : D.Has (X := X) (Y := Y) U d) (a) :
    ∀ᶠ i : G.Far in γ, ∃ e : IsoA X Y,
      e.hom = d (a / i.jump) 1 ∧ W.score.rat e.inv ∧
      (↑(-(i.duration a * U a)) : EReal) ≤ W.score.nu i.pt e.inv := by
  filter_upwards [H.escape (Far.eventually_out (s := {a}) isCompact_singleton U.isCompact),
    H.exactD hd a] with i hi hi'
  have hu : U (a / i.jump / 1) = 0 := by simpa using Pattern.of_notMem (hi _ rfl)
  obtain ⟨e, eq, p⟩ := D.pole hd _ _ hu
  refine ⟨e, eq, p.rat, ?_⟩
  simpa only [hi', EReal.coe_ennreal_ofReal, max_eq_left
    (mul_nonneg (i.duration_pos _).le (U.nonneg _)), EReal.coe_neg] using p.depth i.pt

theorem HasShort.divide (H : D.HasShort γ)
    {d : G.Z → G.Z → Mor Y Z} {f : G.Z → G.Z → Mor X Z}
    {q : G.Z → G.Z → Mor X Y} {U F}
    (ed : W.score.Eligible d) (ef : W.score.Eligible f) (eq : W.score.Eligible q)
    (hd : D.Has U d) (hF : U.Envelope F) (t : G.Tests W.score.nu F f)
    (r : Quotient U d f q)
    (sd : W.score.Short γ d) (sf : W.score.Short γ f) :
    W.score.Short γ q := by
  intro a ε he
  have p := H.pole hd a
  rcases (U.nonneg a).eq_or_lt with ua|ua
  · filter_upwards [tendsto_fst.eventually p, sd a _ (half_pos he),
      sf a _ (half_pos he)] with ic hi hdi hfi
    obtain ⟨e, he₀, he₁, he₂⟩ := hi
    have sr : W.score.StrictAt (A.inc ic.1.pt) e.inv :=
      ⟨he₁, by simpa [← ua] using he₂⟩
    apply (q_cancel ((eq.strict _ _).strictAt _) ((eq.strict _ _).strictAt _)
      ((ed.strict _ _).strictAt _) ((ed.strict a 1).strictAt _) sr (he₀ ▸ e.hom_inv) _).trans_lt
    rw [r.seq, r.seq]
    exact (add_lt_add hfi hdi).trans_le (add_halves ε).le
  obtain ⟨b, hb, hb'⟩ := exists_between (hF.margin a (Pattern.mem_carrier ua))
  have small : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ b - U a :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (sub_pos.mpr hb)))
  filter_upwards [tendsto_snd.eventually small, tendsto_fst.eventually p,
    tendsto_fst.eventually (H.escape (eventually_D_lower hF.cutoff.continuous hb'))]
    with ic hc hi hi'
  obtain ⟨e, he₀, he₁, he₂⟩ := hi
  rw [r.zero a 1 (by simpa), sub_zero,
    (W.score.q_zero_iff ((eq.strict _ _).strictAt _)
     (mul_pos (ic.1.duration_pos _) hc.1)).mpr _]
  · exact he
  have comp := r.seq (a / ic.1.jump) 1
  rw [← he₀] at comp
  rw [e.seq_hom_eq_iff.mp comp]
  apply le_trans _ (W.seq.depth _ (ef.strict _ _).rat he₁)
  apply le_trans _ (add_le_add (hi'.trans ((t _ _).depth _)) he₂)
  rw [← EReal.coe_add, ← sub_eq_add_neg, ← mul_sub]
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hc.2 (ic.1.duration_pos _).le)

variable [G.LambdaRules] [A.Top]

theorem Flat.short (H : D.HasShort γ) {f : G.Z → G.Z → Mor X Y}
    (h : D.Flat f) : W.score.Short γ f := by
  induction h with
  | left u => exact H.unary u
  | right _ => exact fun _ _ h => .of_forall fun _ => by simpa
  | @add X Y f g hf hg u v =>
    intro a ε he
    filter_upwards [u a _ (half_pos he), v a _ (half_pos he)] with i hi hi'
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    have sf := hf.eligible.strict
    have sg := hg.eligible.strict
    exact (W.score.q_add _ (((sf _ _).sub (sf _ _)).strictAt _)
      (((sg _ _).sub (sg _ _)).strictAt _)).trans_lt
        ((add_lt_add hi hi').trans_le (add_halves ε).le)
  | @seq X Y T f g hf hg u v =>
    intro a ε he
    filter_upwards [u a _ (half_pos he), v a _ (half_pos he)] with i hi hi'
    have sf x := (hf.eligible.strict x 1).strictAt (A.inc i.1.pt)
    have sg x := (hg.eligible.strict x 1).strictAt (A.inc i.1.pt)
    apply (W.score.q_triangle ((sf _).seq (sg _))
      ((sf a).seq (sg (a / i.1.jump))) ((sf a).seq (sg a)) _).trans_lt
    rw [← Mor.sub_seq, ← Mor.seq_sub]
    exact (add_lt_add ((W.seq.q_left _ ((sf _).sub (sf _)) (sg _)).trans_lt hi)
      ((W.seq.q_right _ (sf _) ((sg _).sub (sg _))).trans_lt hi')).trans_le (add_halves ε).le
  | inverse hf l r hg u =>
    intro a ε he
    filter_upwards [u a ε he] with i hi
    have sf x := (hf.eligible.strict x 1).strictAt (A.inc i.1.pt)
    have sg x := (hg x 1).strictAt (A.inc i.1.pt)
    apply (q_cancel (sg _) (sg _) (sf (a / i.1.jump)) (sf a) (sg _) (l _ _) _).trans_lt
    simpa only [r, sub_self, Scores.q_zero, zero_add]
  | limit _ hf h s u => exact .limit u (fun _ => (hf _).eligible) s h
  | divide hf hd d e t q u v =>
    exact H.divide hd.eligible hf.eligible (hf.divide hd d e t q).eligible d e t q v u

end Denoms
end Wires
end OAI.NumberTheory.Langlands.FundamentalCurve
