module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail.Cast
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Console
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Padded marker and cast

Pad costs are peeled by coupons. Used both on single-layer (cold)
and many-layer (bulk at a leaf) casting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

namespace Farm

variable {W : Web} {K : GField} {P : Farm W K} {T : Rail P.X}
  {I : Band K.G} {w f : ℝ} {s t : Set ℕ}

namespace Open

variable (h : P.Open)
include h

lemma nonneg : 0 ≤ P.H := h.temp.pos.le
lemma fuels (m) : 0 ≤ P.fuel m := feed_nonneg h.large h.nonneg _
lemma cnt (T : Rail P.X) : T.n ≤ exp P.u := T.bound.trans h.count

lemma pad_large : P.X + 1 ≤ exp P.u :=
  le_trans (show P.X + 1 ≤ P.X^2 by nlinarith [h.large])
    ((pow_le_pow_right₀ (Large.one h.large) (by norm_num : 2 ≤ 5000)).trans h.count)

lemma pad_one : 1 ≤ P.u :=
  exp_le_exp.mp ((show exp 1 ≤ P.X + 1 by linarith [h.large,exp_one_lt_d9]).trans h.pad_large)

lemma stride (T : Rail P.X) : ((T.m+1:ℕ):ℝ) ≤ exp P.u := by
  push_cast
  exact (add_le_add_left T.le 1).trans h.pad_large

lemma width {m j : ℕ} (hj : j ≤ m) (hw : 0 ≤ w) :
    P.width j w ≤ P.width m w := by
  unfold Farm.width castWidth
  gcongr
  · have := GateLarge.log_nonneg h.gate
    have := W.L_pos
    positivity

lemma uniform (I : Band K.G) (m) : UniformFee (P.S.box I 1 (P.fuel m)) :=
  fun _ => by rw [h.ready.marker_fee _ (h.fuels m), h.ready.marker_fee _ (h.fuels m)]

end Open

abbrev Crew.rail [PackingAPI] (h : P.Open) {m} (hc : P.Crew m I w) : Rail P.X :=
  ⟨Classical.choice (PackingAPI.pack h.large), m, h.large, hc.pos, hc.le⟩

lemma w_le (W : Web) (w : ℝ) : w ≤ w + W.L + 1 := by linarith [W.L_pos]

lemma fits_shift {x : Ω → 𝓞 K} (hx : Fits x w) {j m : ℕ} (hj : j ≤ m) :
    Fits ((W.p : Ω → 𝓞 K)^j * x) (m * W.L + w) := by
  have he : j * W.L ≤ m * W.L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) W.L_pos.le
  exact (hx.shift W.p j).mono (add_le_add_left he w)

lemma uses_shift {x : Ω → 𝓞 K} (hx : Uses s x) (j : ℕ) :
    Uses s ((W.p : Ω → 𝓞 K)^j * x) := by
  exact hx.map ((W.p : 𝓞 K)^j * ·)

variable {a b : T.Row K} [FineWeb W]

lemma Crew.cast (h : P.Open) (hc : P.Crew T.m I w)
    (hst : Space s t) (hin : T.Input W s a b)
    (wa : ∀ j, Fits (a j) w) (wb : ∀ j, Fits (b j) w) :
    ∃ (d : Deal W) (z : Ω → 𝓞 K),
      d.Step s t (P.cost T.m) ∧ Uses t z ∧ Fits z (P.width T.m w) ∧
      ∀ i M, d.ask i M → T.Cast M a b P.H z :=
  Rail.cast hin hst (fun j => (wa j).mono (w_le W w))
    (fun j => (wb j).mono (w_le W w)) (hc.nonneg.trans (w_le W w))
    h.gate hc.cap h.nonneg (h.cnt T)

lemma Crew.activate (h : P.Open) (hc : P.Crew T.m I w)
    {i} {M : Model (W.B i)} {z} (hz : T.Cast M a b P.H z)
    (hin : T.Input W s a b)
    {d : ℕ} (hd : 1 ≤ d) (hk : P.k ≤ T.m*d)
    (hb : M.Ear (P.S.ramp I d (P.fuel T.m) i) (∑ j, b j)) :
    M.Ear (P.target i) z := by
  apply hz.activate (h.ready.active i) hd h.nonneg (hc.bands i) _ hb
  intro j
  rw [anchor_cold _ _ hk]
  exact typed_zero (hin.anchor.typed i M j)

lemma Leaf.wick (h : P.Open) (hc : P.Leaf T.m I w f)
    (hst : Space s t) (hin : T.Input W s a b)
    (wa : ∀ j, Fits (a j) w) (wb : ∀ j, Fits (b j) w) :
    ∃ (d : Deal W) (z : Ω → 𝓞 K),
      d.Step s t (P.pad T.m f) ∧ Uses t z ∧ Fits z (P.width T.m w) ∧
      (∀ i M, d.ask i M →
        (∀ j, Warm M (anchorHeat P.X T.m P.k 1 P.H) (a j)) →
        M.Ear (P.target i) z) ∧
      ∀ M, d.pool M → ∀ n,
        Warm M P.H (digits W.p (T.m+n)
          (z - (W.p : Ω → 𝓞 K)^T.m * T.clean W n a b)) := by
  have he : 0 ≤ boost P.X T.m P.H := boost_nonneg T.large h.nonneg _
  have hfit := (h.ready.box_depth hc.short 1 (h.fuels T.m)).trans
    (depth_mono le_rfl (h.fuels T.m) (feed_le T.large h.nonneg T.pos))
  obtain ⟨r,hsr,hrt⟩ := hst.half
  let b' : T.Row K := fun j => (W.p : Ω → 𝓞 K)^1 * b j
  have hb : Packet W s T.D b' := hin.drive.map ((W.p : 𝓞 K)^1 * ·)
  have wb' (j) : Fits (b' j) (w+W.L) :=
    (fits_shift (W := W) (wb j) le_rfl).mono (by simp [add_comm])
  have eq (j) : digits W.p 1 (b' j) = 0 := by
    dsimp only [b']
    rw [map_mul, map_pow, map_natCast]
    funext i
    rw [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, word_pow_zero _ _ le_rfl, zero_mul]
    rfl
  have le := le_add_of_nonneg_right (a := w) W.L_pos.le
  obtain ⟨p,d,hp,wp,hd,ask,pad⟩ :=
    hc.quote.add_pad (h.uniform _ _) he hfit hsr T.sep hb wb' eq hc.reps le
      (by simpa using h.cnt T)
  have hin' : T.Input W r a (b'+p) :=
    ⟨hin.anchor.mono hsr.st,(hb.mono hsr.st).add hp T.sep.region⟩
  obtain ⟨g,z,hg,uz,wz,hz⟩ :=
    Rail.cast hin' hrt (fun j => (wa j).mono (w_le W _))
      (fun j => (wb' j).add ((wp j).mono le)) (hc.nonneg.trans (w_le W _))
      h.gate hc.cap h.nonneg (h.cnt T)
  refine ⟨d+g,z,(hd.add hg).weaken ?_,uz,wz,?_,?_⟩
  · have nn : 0 ≤ bill W K (boost P.X T.m P.H) 1 := by
      have := chi.nonneg (Calibrated.nonneg (W := W)) he
      have := W.L_pos
      unfold bill
      positivity
    unfold Farm.pad Farm.cost
    gcongr
    exact sub_le_comm.mp T.mass_drive.1
  · rintro i M ⟨h1,h2⟩ ha
    apply (hz _ _ h2).activate (h.ready.active i) le_rfl h.nonneg (hc.bands i) ha
    rw [ask] at h1
    change M.Ear (P.S.ramp I 1 (P.fuel T.m) i) _
    rw [ramp_one]
    exact h1
  · rintro M ⟨h1,h2⟩ n
    have cz := hz _ _ (hg.good.claim _ h2)
    have wr (j) : Warm M (boost P.X T.m P.H) ((b'+p) j - (W.p : Ω → 𝓞 K)^1 * b j) := by
      change Warm _ _ (b' j + p j - b' j)
      rw [add_sub_cancel_left]
      exact pad M h1 j
    exact (congrArg (fun k => Warm M P.H (digits W.p (k+n)
      (z - (W.p : Ω → 𝓞 K)^k * T.clean W n a b))) (one_mul T.m)).mp
      (cz.peel_short hin 1 n h.nonneg wr)

end Farm
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

lemma leave_space {s : Set ℕ} (hs : s.Infinite) :
    ∃ t : Set ℕ, t.Infinite ∧ Space t s := by
  have h : Space ∅ s := ⟨Set.empty_subset _, by simpa⟩
  obtain ⟨t,ht,hst⟩ := h.half
  exact ⟨t, by simpa using ht.inf, hst⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
