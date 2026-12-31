module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.PressureLeak
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.PressureSizes
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.Band.Pieces

/-!
# Interpolation from pressure

Completion of the theorem stated in Pressure.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Real Filter

variable {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
    {d : Desk R} {K : GField} {p : Nat.Primes}
    {Cs : (v : V) → Canvas d K p v} {a : V}
    {q : Query K} {C B c r m : ℝ}

variable (g : Ground s Cs a) (pump : Pumps Cs a C B)

private def raise (r : ℝ) : ℕ → ℝ
  | 0 => r
  | j+1 => raise r j + log 2 / 4

private lemma raise_ge (r : ℝ) (j : ℕ) : r ≤ raise r j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [raise]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private lemma raise_step (r : ℝ) (j k : ℕ) :
    exp (raise r (j+1)) ^ (4*k) = exp (raise r j) ^ (4*k) * 2 ^ k := by
  rw [raise, exp_add, mul_pow, pow_mul (exp (log 2 / 4)), ← exp_nat_mul _ 4]
  rw [show ((4:ℕ):ℝ) * (log 2 / 4) = log 2 from by push_cast; ring, exp_log (by norm_num)]

private def tops (q : Query K) (r : ℝ) : ℕ → ℝ
  | 0 => q.X
  | j+1 => exp (raise r (j+1)) ^ 36

include g pump in
/-- Placement by climbing through a geometric sequence of heights.
The first cut already has tiny rank error. -/
private lemma response (h : q.Setup p C B c r m)
    {v : Bool → V} (hv : v false = a) (ready : q.Ready Cs v B) :
    ∃ η : ℝ, 0 < η ∧ ∃ Q,
      Responds (q.rect Cs v) q.x.mass q.T η Q ∧ q.PaysAll Cs a C Q ∧
      ↑(-q.full C) ≤ R.d _ (Q.ge (q.layer r)) ∧
      ∃ U, dist (Q.ge (q.layer r)) U ≤ q.tiny r ∧
        ∀ i, R.Approaches (v i) U (q.rect Cs v i) := by
  let p' j := q.tune (tops q r j)
  have hs (j) : (p' j).Setup p C B c (raise r j) m := by
    cases j
    · exact h
    · exact h.higher (raise_ge r _)
  have hr (j) : (p' j).Ready Cs v B := by
    apply (hs j).ready ready.one ready.fit ready.wide
    intro i
    refine (ready.prime i).trans ?_
    rw [h.levels, (hs j).levels]
    gcongr
    exact raise_ge r j
  have ht (j) : (p' (j+1)).T = 512 * (p' j).T := by
    rw [Query.T, Query.T, (hs (j+1)).levels, (hs j).levels]
    change exp (raise r (j+1)) ^ (4*9) * q.w * q.u =
      512 * (exp (raise r j) ^ (4*9) * q.w * q.u)
    rw [raise_step]; ring
  obtain ⟨η, hη, Q, hp, move⟩ := pump q v hv _ hr ht
  let l j := q.layer (raise r j)
  have hl (j) : 0 < l j := (hs j).layer_pos
  have next (j) : l (j+1) = 64 * l j := by
    change q.w * q.u * exp (raise r (j+1)) ^ (4*6) =
      64 * (q.w * q.u * exp (raise r j) ^ (4*6))
    rw [raise_step]; ring
  have recover := fun j => (hp j).1.recover (S := s)
    (fun i => (g.canvas _).ticking_rect (ready.fit i)) g.flat (hp j).2.full hη (hl j) (hs j).layer_T

  refine ⟨η, hη, Q 0, (hp 0).1, (hp 0).2, (recover 0).1,
    climb (q.rect Cs v) (fun j => (Q j).ge (l j)) (fun j => l j / η)
      (fun j => q.tiny (raise r j)) ?_ (fun j => div_pos (hl j) hη)
      (fun j => by rw [next, mul_div_assoc])
      (fun j => (hs j).tiny_pos) ?_ ?_ ?_⟩
  · intro j
    exact AR.approximable_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (recover j).1)
  · intro j
    unfold Query.tiny
    rw [show 8 = 4*(2:ℕ) from rfl, raise_step, div_mul_eq_div_div]
    norm_num
  · intro j i t ha hb
    exact ((recover j).2 i ha hb).trans (hs j).small
  · intro j
    apply (hs (j+1)).motion_small
    change (7 * l (j+1))^2 * gap ((Q j).ge (l j)) ((Q (j+1)).ge (l (j+1))) ≤ _
    rw [next, ← mul_assoc, show (7:ℝ) * 64 = 448 from by norm_num]
    exact move _ _ (hl j).le

include g pump in
private lemma strips (hc : Enough C B c) : StripPlacements Cs a := by
  intro v label l b w _ hspan hw x D₀
  let f (i : Bool) := if i then v else a
  let φ (i : Bool) := (Cs (f i)).phase
  obtain ⟨D, ⟨hD, hD₀⟩, hfit, hwide⟩ := (((eventually_ge_atTop 0).and
    (eventually_ge_atTop D₀)).and
    ((eventually_all.mpr (fun i => eventually_ge_atTop ((φ i).cost x))).and
     (eventually_all.mpr (fun i => eventually_ge_atTop (w * (φ i).L))))).exists
  refine ⟨D, hD₀, ?_⟩
  obtain ⟨r, ⟨⟨hr, ha⟩, hrd, hD'⟩, hL⟩ :=
    ((((eventually_ge_atTop c).and (eventually_ge_atTop (log (p : ℕ)))).and
      ((eventually_ge_atTop (log (NumberField.rootDiscr K))).and (eventually_ge_atTop (D / w)))).and
      (eventually_all.mpr (fun i => eventually_ge_atTop (φ i).L))).exists
  have hz : r ≤ exp r := by linarith [add_one_le_exp r]
  let q : Query K := ⟨D, w, Band.one label l b, b, exp r, exp r ^ 36⟩

  have setup : q.Setup p C B c r r := by
    refine ⟨hc, ⟨hD, hw, ?_, hr, ha, (div_le_iff₀' hw).mp (hD'.trans hz), hz,
      (Band.piecesLE_one label l b).mono (by linarith only [hz, hr, hc.minimum]), hrd⟩, rfl, rfl⟩
    intro x hx
    obtain ⟨⟨hx, hx'⟩,-⟩ := Band.mem_one.mp hx
    exact Band.mem_Ico.mpr ⟨show b - 1/8 ≤ x.1 by linarith only [hspan, hx], hx'⟩
  obtain ⟨_, _, _, _, _, _, U, _, hu⟩ := response g pump setup (v := f) rfl
    (setup.ready (.inr ⟨label, fun _ _ hm => (Band.mem_one.mp hm).2⟩) hfit hwide
      (fun i => (exp_le_exp.mpr (hL i)).trans setup.z_X.le))
  exact ⟨U, hu false, hu true⟩

include g

private lemma peak (h : q.Setup p C B c r m) (row) :
    (Cs a).phase.peak q.x row ≤ q.w := by
  have hw := h.w_pos.le
  have hx (u l) : q.x u l ≤ q.w := by
    rw [Query.x, Band.profile_apply, max_eq_left hw]
    split <;> [exact le_rfl; exact hw]
  have hs : q.x.support ≤ Band.Ico (q.s - 1/8) (q.s - 1/8 + (Cs a).phase.L) := by
    rw [Query.x, Band.support_profile _ h.w_pos]
    intro x hx
    obtain ⟨hx,hx'⟩ := Band.mem_Ico.mp (h.short hx)
    exact Band.mem_Ico.mpr ⟨hx, by linarith only [hx', g.phase.L_bound]⟩
  simpa [g.unram] using g.phase.peak_short hx hs row

private lemma at_anchor (h : q.Setup p C B c r m)
    (hd : q.w * (Cs a).phase.L ≤ q.D) :
    q.Ready Cs (fun _ => a) B :=
  h.ready (.inl rfl)
    (fun _ => (g.phase.cost_le (b := q.w) (fun row => by
      simpa [g.unram] using peak g h row)).trans hd)
    (fun _ => hd) (fun _ => (exp_le_exp.mpr (g.period.trans_le h.anchor)).trans h.z_X.le)

variable {i : Ink d K p}

include pump in
private lemma proxies (hc : Enough C B c) (hi : i.Good Cs) :
    i.Proxy c := by
  intro D w J b r m h
  have hw := h.w_pos
  let q : Query K := ⟨max D (w * (Cs a).phase.L), w, J, b, exp m, exp r ^ 36⟩
  have hd : D ≤ q.D := le_max_left ..
  have hL := g.period.trans_le h.anchor
  have hd' : q.D ≤ D + w * r :=
    max_le (le_add_of_nonneg_right (mul_nonneg hw.le (g.phase.L_pos.le.trans hL)))
      ((mul_le_mul_of_nonneg_left hL hw.le).trans (le_add_of_nonneg_left h.D_nonneg))
  have setup : q.Setup p C B c r m := by
    suffices hd : max D (w * (Cs a).phase.L) ≤ w * exp r from
      ⟨hc, { h with D_nonneg := h.D_nonneg.trans (le_max_left ..), width := hd }, rfl, rfl⟩
    exact max_le h.width (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp r]) hw.le)
  obtain ⟨_, _, Q, _, _, hu, U, he, hU⟩ := response g pump setup rfl
    (at_anchor g setup (le_max_right ..))
  rw [(hU false).unique ((hi.paints a).approaches _ _)] at he
  let f := d.proj K p q.D D 0
  refine ⟨(R.gen.map f).push (Q.ge (q.layer r)), ?_, ?_⟩
  · have cut : Desk.Cut q.D D 0 := ⟨h.D_nonneg, le_rfl, by simpa [Thick.Digits.total]⟩
    rw [← hi.project cut, ← Sb.dist_eq]
    refine le_trans ?_ (he.trans setup.tiny_le)
    rw [dist_eq_rdist, dist_eq_rdist]
    exact add_le_add ((R.gen.map f).gap_push ..) ((R.gen.map f).gap_push ..)

  · rw [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg]
    exact (EReal.coe_le_coe_iff.mpr (neg_le_neg (setup.price D hd'))).trans
      (hu.trans (g.flat.d_le_push f _))

private lemma narrow (hi : i.Good Cs) {D W : ℝ} {x y : StepProfile K.G}
    (hw : 0 < W) (hd : W ≤ D) (hxy : x ⊓ y = ⊥)
    (hp : ∀ r, (Cs a).phase.peak (x ⊔ y) r * (Cs a).phase.L < W) :
    i.mark D x ⊓ i.mark D y = ⊥ ∧ Short a (i.mark D x ⊔ i.mark D y) W := by
  have hl := g.phase.L_pos
  have fit : (Cs a).phase.cost (x ⊔ y) ≤ D := by
    have h (r) : (Cs a).phase.peak (x ⊔ y) r ≤
        (Cs a).phase.e * (W / (Cs a).phase.L) := by
      simpa [g.unram] using (le_div_iff₀ hl).mpr (hp r).le
    exact (g.phase.cost_le h).trans ((div_mul_cancel₀ _ hl.ne').trans_le hd)
  have paint := hi.paints a
  constructor
  · refine (eq_of_le_of_rk_ge bot_le ?_).symm
    have ex : rk (i.mark D x) = x.mass :=
      paint.len (((Cs a).phase.cost_mono hl le_sup_left).trans fit)
    have ey : rk (i.mark D y) = y.mass :=
      paint.len (((Cs a).phase.cost_mono hl le_sup_right).trans fit)
    have e : rk (i.mark D x ⊔ i.mark D y) = x.mass + y.mass := by
      rw [← hi.join]
      exact (paint.len fit).trans (StepProfile.mass_sup (disjoint_iff.mpr hxy))
    rw [rk_bot]
    linarith only [ex, ey, e, rk_sup_add_rk_inf (i.mark D x) (i.mark D y)]
  · rw [← hi.join, Short, paint.sp fit]
    exact g.low hw hd _ hp

include pump

private lemma leak (hi : i.Good Cs) (h : q.Setup p C B c r m) {D' : ℝ}
    (hw' : q.w * (Cs a).phase.L ≤ D') (hd : D' + c * q.w * (m + r) ≤ q.D)
    {y : StepProfile K.G} (hxy : q.x ⊓ y = ⊥)
    (hy : ∀ r, (Cs a).phase.peak y r * (Cs a).phase.L ≤ D')
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ q.w * q.u * exp r)
    {P} (hp : Optim R k (i.mark q.D q.x) P) :
    P.pair (.ind (i.mark q.D y)) ≤
      q.D * q.w * q.J.cost + K.d * q.w ^ 2 * q.u * exp (-r) := by
  have hl := g.phase.L_pos
  obtain ⟨W, hW, hD, margin⟩ := h.margin hl (g.period.trans_le h.anchor) hw' hd
  have hpos := mul_pos h.w_pos hl
  have peaks (row) : (Cs a).phase.peak (q.x ⊔ y) row * (Cs a).phase.L < W := by
    have h1 := ((Cs a).phase.peak_sup_le hl q.x y row).trans
      (add_le_add (peak g h row) le_rfl)
    linarith only [mul_le_mul_of_nonneg_right h1 hl.le, hy row, hW]
  obtain ⟨hbot, hs⟩ := narrow g hi (hpos.trans_le margin.wide) hD hxy peaks
  have ready := at_anchor g h (margin.wide.trans hD)
  obtain ⟨η, heta, Q, hresp, hpays, _, U, he, hU⟩ := response g pump h rfl ready
  rw [(hU false).unique ((hi.paints a).approaches _ _)] at he
  rw [dist_comm, dist_eq_rdist] at he
  have hu' : 0 < q.w * q.u / exp r ^ 3 :=
    div_pos (mul_pos h.w_pos q.u_pos) (by positivity)
  have hl' : q.layer r ≤ q.T := by linarith only [h.layer_pos, h.layer_T]
  apply (hresp.leak heta.le hp g.flat hk hbot ((hi.paints a).len (ready.fit false))
    (hk'.trans h.w_layer) hl' ((gap_le_rdist ..).trans he) hu' (hpays.fine margin hs)).trans
  refine h.leak_price hk hk' ((rk_mono le_top).trans ?_) rfl
  rw [Sb.rk_top, (g.desk.digits K p).len_tile, max_eq_left h.D_nonneg]

private lemma leakage (hc : Enough C B c) (hi : i.Good Cs) :
    i.Leakage c (Cs a).phase := by
  intro D w J b r m h
  rw [← g.period]
  intro _ hw hd _ hxy hy _ hk hk' _ hp
  let q : Query K := ⟨D, w, J, b, exp m, exp r ^ 36⟩
  have setup : q.Setup p C B c r m := ⟨hc, h, rfl, rfl⟩
  exact leak g pump hi setup hw hd hxy hy hk hk' hp

omit g pump in
public theorem theoremAPI : API where
  interpolates C B hc := by
    obtain ⟨c, enough⟩ := exists_enough C B hc
    refine ⟨c, by linarith [enough.minimum], ?_⟩
    intro V n R s d K p Cs a g pump
    obtain ⟨i, hi⟩ := assemble_ink g.flat g.desk g.canvas (strips g pump enough)
    exact ⟨i, hi, proxies g pump enough hi, leakage g pump enough hi⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
