module

public import OAI.NumberTheory.Langlands.Search.Upper.Rays
import OAI.NumberTheory.Langlands.Search.Upper.Ratchet
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# One-sided order estimate on a pool

Using the prediction lower bound at that pool, in particular
applied to indicators, we can lift order by `Ratchet.path`: at each
step the lift goes up regularly, because sums are preserved.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Combinatorics.Langlands

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

open Score

private theorem add_ge (f k : Score S) {s t u : ℝ} (h : u ≤ s+t) :
    f.ge s ⊓ k.ge t ≤ (f+k).ge u := by
  have rf := f.realizes_fst k
  have rk := f.realizes_snd k
  rw [← rf.cut_ge s, ← rk.cut_ge t, ← (rf.add rk).cut_ge u,
    ← (f.pairGrid k).cut_inter (rf.event_ge _) (rk.event_ge _)]
  exact (f.pairGrid k).cut_mono ((rf.event_ge _).inter (rk.event_ge _))
    ((rf.add rk).event_ge _) (fun _ h' => h.trans (add_le_add h'.1 h'.2))

/-- Push inequality at every height, on a pool u. -/
private def Push (u : S) (f k : Score S) (d e : ℝ) :=
  ∀ t, gap (u ⊓ f.ge t) (k.ge (t-d)) ≤ e

omit [CutOK S] in
private theorem Push.trans {u : S} {f k y} {d d' e e'}
    (h : Push u f k d e) (h' : Push u k y d' e') :
    Push u f y (d+d') (e+e') := by
  intro t
  rw [← sub_sub]
  refine (gap_triangle ..).trans (add_le_add ?_ (h' (t-d)))
  exact (gap_inf₂_right ..).trans
    ((add_le_add (gap_nonpos.mpr inf_le_left) (h t)).trans (zero_add _).le)

omit [CutOK S] in
private theorem Push.iter {u : S} {X : ℕ → Score S} {d e}
    (h : ∀ j, Push u (X j) (X (j+1)) d e) (m : ℕ) :
    Push u (X 0) (X m) (m*d) (m*e) := by
  induction m with
  | zero => intro t; simp
  | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, add_one_mul]
      exact ih.trans (h j)

variable {g n : ℕ} [LiftResults]

/-- Raw order control, allows polynomial losses for tails. -/
public structure Zone (R : ℝ) (H : Score L → Score S) (u : S)
    (d e : ℝ) : Prop where
  d_pos : 0 < d
  nn : 0 ≤ e
  low {f} (hf : Score.InRange f (-R) R) {a} (ha : constant a ≤ f) :
    gap u ((H f).ge (a-d)) ≤ e
  order {f k} (hf : Score.InRange f (-R) R) (hk : Score.InRange k (-R) R)
      (split : Split f) (h : f ≤ k) (t : ℝ) :
    gap (u ⊓ (H f).ge t) ((H k).ge (t-d)) ≤ e

public theorem Zone.high {Λ : ℝ} {H : Score L → Score S} {R u d e}
    (Z : Zone R H u d e) (lift : IsGLift Λ H)
    {f} (hf : Score.InRange f (-R) R) (split : Split f)
    {b} (bl : -R ≤ b) (br : b ≤ R) (hb : f ≤ constant b) :
    rk (u ⊓ (H f).ge (b+3*d)) ≤ 2*e := by
  have bnd : Score.InRange (constant (L := L) b) (-R) R :=
    ⟨constant_mono bl, constant_mono br⟩
  have neg : Score.InRange (constant (L := L) (-b)) (-R) R :=
    ⟨constant_mono (by linarith), constant_mono (by linarith)⟩
  have hi := Z.order hf bnd split hb (b+3*d)
  have lo := Z.low neg le_rfl
  have dis : (H (constant b)).ge (b+3*d-d) ⊓ (H (constant (-b))).ge (-b-d) = ⊥ := by
    apply le_bot_iff.mp
    apply (add_ge _ _ (show d ≤ _ by linarith)).trans
    rw [← lift.props.add bnd.l2 neg.l2]
    have eq : constant (L := L) b + constant (-b) = 0 := by
      let G := f.grid
      exact (((G.realizes_constant b).add (G.realizes_constant (-b))).eq_iff
        G.realizes_zero).mpr (.of_forall fun _ => add_neg_cancel b)
    rw [eq,lift.props.zero]
    simp [zero_def, Z.d_pos.not_ge]
  rw [two_mul]
  have h := (gap_inf₂_right ..).trans
    (add_le_add hi ((gap_mono_left inf_le_left _).trans lo))
  simpa [dis, gap] using h

/-- Tolerance losses for pushing through the whole mesh. -/
@[expose] public def slip (n : ℕ) (R : ℝ) := (4*R+2)*tolerance n

@[expose] public def toll (g n i : ℕ) :=
  (T g n * (2*count g n i + 1) + 2) * burr g n

variable {p : Cfg g n} {H : Score L → Score S}

private theorem close (lift : IsGLift p.Λ H) (fine : Focus p) (u : S) {f k}
    (hf : Score.L2 f) (hk : Score.L2 k) {δ : ℝ} (hp : 0 < δ)
    (hd : (f.d2 k)^2 ≤ den L * (δ^2/T g n)) :
    Push u (H f) (H k) δ (burr g n) :=
  fun t => (gap_mono_left inf_le_right _).trans (fine.close lift hf hk hp hd (by simp))

private theorem inc (lift : IsGLift p.Λ H) {u : S} {r} (hp : 0 < r) {f}
    (hf : Score.L2 f) (z : L) {e : ℝ}
    (h : gap u ((H (ind z)).ge (-(tolerance n))) ≤ e) :
    Push u (H f) (H (f + (ind z).scale r)) (r*tolerance n) e := by
  intro t
  have hz := inRange_ind z
  rw [lift.props.add hf (hz.scale hp.le).l2, lift.props.scale hz.l2]
  apply (gap_anti_right (add_ge _ _ (show t-_ ≤ t+r*(-tolerance n) by linarith)) _).trans
  rw [ge_scale _ hp, mul_div_cancel_left₀ _ hp.ne']
  apply (gap_inf₂_right ..).trans
  rw [gap_eq_zero.mpr inf_le_right, zero_add]
  exact (gap_mono_left inf_le_left _).trans h

private theorem make (lift : IsGLift p.Λ H) (fine : Focus p)
    {R : ℝ} (rp : 0 < R) (fast : (2*R/T g n)^2 ≤ (tolerance n)^2/T g n)
    {u : S} {i : ℕ}
    (lo : ∀ z, gap u ((H (ind z)).ge (-(tolerance n))) ≤ 2*count g n i*burr g n)
    {f k} (hf : Score.InRange f (-R) R) (hk : Score.InRange k (-R) R)
    (split : Split f) (h : f ≤ k) :
    Push u (H f) (H k) (slip n R) (toll g n i) := by
  have dp := lift.den_pos
  have t := T_pos' g n
  have e := pos_tol n
  let r := 2*R / T g n
  have hp : 0 < r := by unfold r; positivity
  have eq : (T g n : ℝ)*r = 2*R := by unfold r; field_simp
  obtain ⟨X,l2,left,right,next⟩ := Ratchet.path rp hp (le_of_eq eq.symm) hf hk split h
  have step (j) :
      Push u (H (X j)) (H (X (j+1))) (r*tolerance n + r*tolerance n)
        (2*count g n i*burr g n + burr g n) := by
    obtain ⟨z,near⟩ := next j (den L * ((r*tolerance n)^2 / T g n)) (by positivity)
    exact (inc lift hp (l2 j) z (lo z)).trans
      (close lift fine u ((l2 _).add' ((inRange_ind z).scale hp.le).l2)
        (l2 _) (by positivity) near)
  have mul := mul_le_mul_of_nonneg_left fast dp.le
  have first := close lift fine u hf.l2 (l2 _) e (left.trans mul)
  have last := close lift fine u (l2 _) hk.l2 e (right.trans mul)
  have mid := Push.iter step (T g n)
  rw [mul_add, ← mul_assoc _ r, eq] at mid
  unfold slip toll
  convert (first.trans mid).trans last using 1 <;> ring

private theorem zone_of (lift : IsGLift p.Λ H) (fine : Focus p)
    {z R : ℝ} (rp : 1 ≤ R) (fast : (2*R/T g n)^2 ≤ (tolerance n)^2/T g n)
    (zoom : Zoom p (z-1) R) (tiny : tolerance n ≤ 1)
    {i : ℕ} {x} (ok : Tray.OK p i x) :
    Zone R H (x.region H z) (slip n R) (toll g n i) := by
  have lo (f : Score L) (hf : f.InRange (-R) R) {a} (ha : constant a ≤ f) :
      gap (x.region H z) ((H f).ge (a-tolerance n)) ≤ 2*count g n i*burr g n := by
    rw [region_sup H ok]
    calc
      _ ≤ ∑ _ : Leaf g n i, (burr g n + burr g n) := by
        refine (gap_sup_left ..).trans (Finset.sum_le_sum fun j _ => ?_)
        have y := ok.shape (label j) j.2
        have down := (fine.proxy_ray lift y.range.l2 (ok.close ..)
          (show z-1+_ ≤ z by linarith)).2
        have low := (zoom.prediction lift y hf).1
        have h := (predict_bounds zoom.pos lift.den_pos y ⟨ha,hf.2⟩).1
        exact (gap_triangle ..).trans (add_le_add down ((gap_anti_right
          (ge_antitone _ (sub_le_sub_right h _)) _).trans low))
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]; ring
  have cnt := count_nn g n i
  have pos := pos_burr g n
  have slip' : tolerance n ≤ slip n R :=
    le_mul_of_one_le_left (pos_tol n).le (by linarith)
  refine ⟨(pos_tol n).trans_le slip', by unfold toll; positivity, ?_, ?_⟩
  · intro f hf a ha
    apply (gap_anti_right (ge_antitone _ (sub_le_sub_left slip' _)) _).trans
    apply (lo f hf ha).trans
    unfold toll
    gcongr
    have t : (1:ℝ) ≤ T g n := by exact_mod_cast T_pos g n
    nlinarith
  · intro f k hf hk split h t
    refine make lift fine (by linarith) fast ?_ hf hk split h t
    intro y
    simpa only [zero_sub] using
      lo (ind y) ((inRange_ind y).mono (by linarith) rp) (inRange_ind y).1

open Filter

public theorem zone {I : Type} (d : Setup I) (z : ℝ) {R : ℝ} (rp : 1 ≤ R) :
    ∀ᶠ w in d.W.f,
      ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
        [CompleteLattice S] [Ranked S] [CutOK S] (H : Score L → Score S),
        IsGLift (d.cfg w).Λ H →
        ∀ i x, Tray.OK (d.cfg w) i x →
          Zone R H (x.region H z) (slip (d.n w.2) R) (toll d.g (d.n w.2) i) := by
  filter_upwards [focus d, zoom d (z-1) (show 0 < R by linarith),
    (degTol d).le d.degOne (by norm_num),
    (((d.degConst (by linarith : 0 < 2*R)).div d.degT).pow 2).le
      (((degTol d).pow 2).div d.degT) (by push_cast; linarith)] with w fine zoom tiny fast
  intro _ _ _ _ _ _ _ _ _ lift _ _ ok
  exact zone_of lift fine rp fast zoom tiny ok

end OAI.NumberTheory.Langlands.Search.Upper
