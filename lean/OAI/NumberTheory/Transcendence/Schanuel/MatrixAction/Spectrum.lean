module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Drift
public import OAI.Analysis.TensorNorm
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues

/-!
# Matched spectral displacement

At a matched anchor the bill is computed by singular values.
Corollaries include second moment bounds for block actions.

Together with Fee matching, deduces flow and entropy bounds (including
Fshift): cost is convex along product ray, bounded by cost on parallel
read ray at baseline plus constant. Switchable at the cold end for all
labels, hot end for read statistic, gives matching there. Hence the
boundedness, hence nonincrease. We record consequences for general states
as well (e.g. `fee_rise`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Spectrum

namespace ComplexGL

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- SVD choices. -/
def stave (g : ComplexGL Q) : LogSVD g.val :=
  LogSVD.choose g.val (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, g.val_inv⟩)

def stageLeft (g : ComplexGL Q) : ComplexGL Q :=
  ⟨(stave g).left, (stave g).leftᴴ, (stave g).left_mul, (stave g).mul_left⟩

def stageRight (g : ComplexGL Q) : ComplexGL Q :=
  ⟨(stave g).right, (stave g).rightᴴ, (stave g).right_mul, (stave g).mul_right⟩

def pitch (g : ComplexGL Q) : Q → ℝ := (stave g).pitch

lemma uni_stageLeft (g : ComplexGL Q) : Uni (stageLeft g) := uni_iff.mpr rfl

lemma uni_stageRight (g : ComplexGL Q) : Uni (stageRight g) := uni_iff.mpr rfl

lemma svd (g : ComplexGL Q) :
    g = stageLeft g * wave (fun i => pitch g i) * stageRight g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, wave_val]
  simp_rw [← Complex.ofReal_exp]
  exact (stave g).eq_mul

lemma log_det (g : ComplexGL Q) : Real.log ‖g.val.det‖ = ∑ i, pitch g i :=
  (stave g).log_det

lemma pitch_le_of {u v : ComplexGL Q} (hu : Uni u) (hv : Uni v)
    {d : Q → ℂ} {b : ℝ} (h : ‖(u * wave d * v).val‖ ≤ Real.exp b) (i : Q) :
    (d i).re ≤ b := by
  rw [Units.val_mul, CStarRing.norm_mul_mem_unitary _ hv, Units.val_mul,
    CStarRing.norm_mem_unitary_mul _ hu] at h
  rw [← Real.exp_le_exp]
  apply le_trans _ h
  simpa [Complex.norm_exp] using Matrix.norm_entry_le_l2_opNorm (wave d).val i i

lemma abs_pitch_le {g : ComplexGL Q} {b : ℝ} (h : ‖g.val‖ ≤ Real.exp b)
    (h' : ‖(g⁻¹).val‖ ≤ Real.exp b) (i : Q) :
    |pitch g i| ≤ b := by
  rw [svd g] at h h'
  rw [mul_inv_rev, mul_inv_rev, ← wave_neg, ← mul_assoc] at h'
  have u := uni_stageLeft g
  have v := uni_stageRight g
  rw [abs_le', and_comm]
  exact ⟨by simpa using pitch_le_of v.inv u.inv h' i, pitch_le_of u v h i⟩

end ComplexGL

namespace MatrixAction

open ComplexGL Alphabet

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

lemma bill_after_left_free (x : A X) (t : ℝ) (g h : X → ComplexGL Q)
    (hg : T.bill x t g = 0) :
    T.bill x t (g * h) = T.bill x t h := by
  rw [← cost_screen] at hg
  rw [← cost_screen, cost_mul_zero_left _ _ _ _ hg, cost_screen]

lemma bill_after_right_free (x : A X) (t : ℝ) (g h : X → ComplexGL Q)
    (hh : T.bill x t h = 0) :
    T.bill x t (g * h) = T.bill x t g := by
  rw [← cost_screen] at hh
  rw [← cost_screen, cost_mul_zero_right _ _ _ _ hh, cost_screen]

lemma bill_anchor_peel [Fintype X] (t : ℝ) {u v : X → ComplexGL Q}
    (hu : ∀ x, Uni (u x)) (hv : ∀ x, Uni (v x)) (d : X → Q → ℝ) :
    T.bill (A.anchor X t) t (u * (fun a => wave (fun i => d a i)) * v) ^ 2 =
      driftSq k d := by
  rw [bill_after_right_free _ _ _ _ _ (T.bill_anchor_uni t hv),
    bill_after_left_free _ _ _ _ _ (T.bill_anchor_uni t hu), bill_anchor_wave_sq]
  rfl

lemma bill_anchor_spectral [Fintype X] (t : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.anchor X t) t g ^ 2 = driftSq k (pitch ∘ g) := by
  rw [← T.bill_anchor_peel t (fun x => uni_stageLeft (g x)) (fun x => uni_stageRight (g x))]
  congr 2
  exact funext fun x => svd (g x)

lemma bill_anchor_temp (t u : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.anchor X t) t g = T.bill (A.anchor X u) u g := by
  let := Fintype.ofFinite X
  rw [← sq_eq_sq₀ (T.bill_nonneg ..) (T.bill_nonneg ..),
    bill_anchor_spectral, bill_anchor_spectral]

lemma bill_anchor_norm_sq [Fintype X] (t : ℝ) {g : X → ComplexGL Q} {b : X → ℝ}
    (h : ∀ x, ‖(g x).val‖ ≤ Real.exp (b x))
    (h' : ∀ x, ‖((g x)⁻¹).val‖ ≤ Real.exp (b x)) :
    T.bill (A.anchor X t) t g ^ 2 ≤ (2 / k^2) * 𝔼 x, b x ^ 2 := by
  rw [bill_anchor_spectral, driftSq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply Finset.expect_le_expect
  intro x _
  apply Finset.expect_le Finset.univ_nonempty
  exact fun i _ => sq_le_sq.mpr ((abs_pitch_le (h x) (h' x) i).trans (le_abs_self _))

lemma bill_anchor_bound (t : ℝ) (g : X → ComplexGL Q) (B : ℝ)
    (h : ∀ x, ‖(g x).val‖ ≤ Real.exp B)
    (h' : ∀ x, ‖((g x)⁻¹).val‖ ≤ Real.exp B) :
    T.bill (A.anchor X t) t g ≤ 2 * B / k := by
  let := Fintype.ofFinite X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i⟩ := (inferInstance : Nonempty Q)
  have hB : 0 ≤ B := (abs_nonneg _).trans (abs_pitch_le (h x) (h' x) i)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one T.one_le_k
  rw [← sq_le_sq₀ (T.bill_nonneg ..) (by positivity)]
  apply (T.bill_anchor_norm_sq t (b := fun _ => B) h h').trans
  simp
  field_simp
  nlinarith

variable {P : Type} [Alphabet P] [Fintype P] [DecidableEq P]

lemma bill_block_anchor_spectral [Fintype X] (t : ℝ) (g : X → P → ComplexGL Q) :
    T.bill (A.anchor X t) t (fun x => block (g x)) ^ 2 =
      driftSq k (fun x (i : P × Q) => pitch (g x i.1) i.2) := by
  rw [← T.bill_anchor_peel t
    (fun x => Uni.block (fun p => uni_stageLeft (g x p)))
    (fun x => Uni.block (fun p => uni_stageRight (g x p)))]
  congr 2
  funext x
  have w := block_wave (fun p i => pitch (g x p) i)
  unfold Function.uncurry at w
  rw [Pi.mul_apply, Pi.mul_apply, ← w, ← map_mul, ← map_mul]
  apply congrArg
  exact funext fun p => svd (g x p)

lemma bill_block_anchor_sq_le [Fintype X] (t : ℝ)
    {g : X → P → ComplexGL Q} {b : X → P → ℝ}
    (h : ∀ x p, ‖(g x p).val‖ ≤ Real.exp (b x p))
    (h' : ∀ x p, ‖((g x p)⁻¹).val‖ ≤ Real.exp (b x p)) :
    T.bill (A.anchor X t) t (fun x => block (g x)) ^ 2 ≤
      (2 / k^2) * 𝔼 x, 𝔼 p, b x p ^ 2 := by
  rw [bill_block_anchor_spectral, driftSq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply Finset.expect_le_expect
  intro x _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_le_expect
  intro p _
  apply Finset.expect_le Finset.univ_nonempty
  exact fun i _ => sq_le_sq.mpr ((abs_pitch_le (h x p) (h' x p) i).trans (le_abs_self _))

/-! ## Monotonicity along flows -/

open Circuit CAT
open scoped NNReal

lemma bill_ghost_dist (x : A X) (t u : ℝ) (g : X → ComplexGL Q) :
    T.bill x t g ≤ T.bill x u g + 2 * |t - u| * √(2 * width Q) := by
  have he : dist (T.screen Q x t) (T.screen Q x u) = |t-u| * √(2 * width Q) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_screen_sq, dist_self, mul_pow,
      sq_abs, Real.sq_sqrt (mul_nonneg (by norm_num) (width_nonneg _))]
    ring
  simpa only [cost_screen, he, ← mul_assoc] using T.cost_dist (T.screen Q x t) (T.screen Q x u) g

lemma bill_flow_le (r : Ray (A X)) (x : A X) (t v : ℝ) (g : X → ComplexGL Q)
    (h : ∃ B, ∀ s, T.bill (r s) (v * s) g ≤ B)
    (u : ℝ≥0) :
    T.bill (r.flow u x) (t + v * u) g ≤ T.bill x t g := by
  obtain ⟨B,h⟩ := h
  let D := (B + 2 * dist x (r 0)) + 2 * |t| * √(2 * width Q)
  have hb (s : ℝ≥0) : T.bill (r.flow s x) (t + v * s) g ≤ D := by
    apply (T.bill_ghost_dist _ _ (v * s) _).trans
    rw [add_sub_cancel_right]
    apply add_le_add _ le_rfl
    apply (T.bill_dist _ (r s) _ _).trans
    have he := r.dist_flow_le s x (r 0)
    simp at he
    gcongr; exact h _
  by_contra! he
  let δ := T.bill (r.flow u x) (t + v * u) g - T.bill x t g
  obtain ⟨c, hc⟩ := exists_gt (max 1 ((D - T.bill x t g) / δ))
  obtain ⟨hc, hc'⟩ := max_lt_iff.mp hc
  have cp : 0 < c := by linarith
  let s : ℝ≥0 := ⟨u * c, by positivity⟩
  have us : (u:ℝ) ≤ s := le_mul_of_one_le_right u.2 hc.le
  let w : unitInterval := ⟨c⁻¹, by positivity, inv_le_one_of_one_le₀ hc.le⟩
  have e : (u:ℝ) = w * s := by change _ = c⁻¹ * (u * c : ℝ); field_simp
  have ef : r.flow u x = chord x (r.flow s x) w := by
    apply eq_chord
    · rw [dist_comm _ x, r.dist_flow, r.dist_flow, e, mul_assoc]
    · rw [r.dist_flow_time, r.dist_flow, dist_comm, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr us), e]
      exact le_of_eq (by ring)
  have p := T.bill_chord₂ x (r.flow s x) t (t + v * s) g w
  rw [← ef, show (1 - (w:ℝ))*t + w*(t+v*s) = t+v*u by rw [e]; ring] at p
  have q := p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb s) w.2.1))
  rw [show (w:ℝ) = c⁻¹ from rfl] at q
  field_simp at q
  rw [div_lt_iff₀ (show 0 < δ from sub_pos.mpr he)] at hc'
  unfold δ at hc'
  linarith

lemma bill_shift_le (x : A X) (t s : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.shift x s) (t + s) g ≤ T.bill x t g := by
  rw [StateSpace.shift_def]
  rcases Line.signs s with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [Line.shift_pos, ← one_mul (u:ℝ)]
    apply T.bill_flow_le
    exact ⟨T.bill (A.anchor X 0) 0 g, fun a => by rw [one_mul]; exact (T.bill_anchor_temp ..).le⟩
  · rw [Line.shift_neg, ← neg_one_mul (u:ℝ)]
    apply T.bill_flow_le
    exact ⟨T.bill (A.anchor X 0) 0 g, fun a => by rw [neg_one_mul]; exact (T.bill_anchor_temp ..).le⟩

lemma bill_shift (x : A X) (t s : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.shift x s) (t + s) g = T.bill x t g := by
  apply le_antisymm (T.bill_shift_le ..)
  simpa using T.bill_shift_le (A.shift x s) (t+s) (-s) g

lemma fee_shift (x : A X) (t s : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.shift x s) (t + s) w z = T.fee x t w z :=
  T.bill_shift ..

section Switch

variable {S : Type}

omit [Alphabet X] in
lemma Switchable.of_refines {S' : Type} {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) {s' : X → S'} (r : Refines s s') :
    Switchable x t s' :=
  fun p hp => h p (fun a b h => hp a b (r h))

omit [Alphabet X] in
lemma Switchable.shift {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) (u : ℝ) :
    Switchable (A.shift x u) (t + u) s := by
  intro p hp
  rw [← A.shift_anchor, ← A.shift_pack, A.run_shift, h p hp]

lemma switchable_read (f : X → S) {t : ℝ} (ht : 0 ≤ t) :
    Switchable (A.read f t) t f := by
  intro p hp
  rw [← A.read_id _ ht, ← A.read_pair _ _ ht, A.run_read _ _ ht]
  let σ (x : X) := if p x then Equiv.swap false true else 1
  let g := Prod.map f (@id Bool)
  have h : Refines g (g ∘ (byKey σ).symm) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨hf, rfl⟩ : f a = f c ∧ b = d := Prod.mk.inj h
    simp [g, hf, σ, hp _ _ hf]
  have d := A.dist_read_of_refines h ht
  rw [Function.comp_def, shannon_equiv, sub_self, mul_zero] at d
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp d)).symm

lemma switchable_read_cold (f : X → S) {t : ℝ} (ht : 0 ≤ t) :
    Switchable (A.read f t) 0 id := by
  let c : Bool → Unit := fun _ => ()
  have hc : A.read c t = A.anchor Bool 0 := by
    have h := A.dist_read_sq c ht le_rfl
    simp [c] at h
    exact h
  intro p _
  rw [← hc, ← A.read_pair _ _ ht, A.run_read _ _ ht]
  rfl

lemma fee_matched {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) (w : Q → ℂ) {z : X → ℂ} (r : Refines s z) (u : ℝ) :
    T.fee x t w z = T.fee (A.anchor X u) u w z :=
  (T.matched_phase h w (fun _ _ h => r h)).trans (T.fee_anchor_transfer ..)

lemma fee_read (f : X → S) {t : ℝ} (ht : 0 ≤ t) (w : Q → ℂ) {z : X → ℂ} (r : Refines f z) (u : ℝ) :
    T.fee (A.read f t) t w z = T.fee (A.anchor X u) u w z :=
  T.fee_matched (switchable_read f ht) w r u

lemma fee_flow (x : A X) (t : ℝ) (f : X → S) (u : ℝ≥0) (w : Q → ℂ) (z : X → ℂ) :
    T.fee ((A.readRay f).flow u x) t w z ≤ T.fee x t w z := by
  conv_lhs => enter [3]; rw [← add_zero t, ← zero_mul (u:ℝ)]
  unfold fee
  apply T.bill_flow_le
  refine ⟨T.fee (A.anchor X 0) 0 w z, fun s => ?_⟩
  rw [zero_mul]
  exact le_of_eq (T.fee_matched (switchable_read_cold f s.2) w Refines.id 0)

lemma fee_flow_add (x : A X) (t : ℝ) (f : X → S) (u : ℝ≥0) (w : Q → ℂ) {z : X → ℂ}
    (r : Refines f z) :
    T.fee ((A.readRay f).flow u x) (t + u) w z ≤ T.fee x t w z := by
  rw [← one_mul (u:ℝ)]
  unfold fee
  apply T.bill_flow_le
  refine ⟨T.fee (A.anchor X 0) 0 w z, fun s => ?_⟩
  rw [one_mul]
  exact le_of_eq (T.fee_read f s.2 w r 0)

/-- Energy estimate comparing two ghost temperatures via query entropy. -/
lemma fee_rise (x : A X) {l t : ℝ} (hlt : l ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee x t w z ≤ T.fee x l w z + 2 * (t - l) * √(shannon z) := by
  let u : ℝ≥0 := ⟨t-l, sub_nonneg.mpr hlt⟩
  apply (T.fee_dist _ ((A.readRay z).flow u x) _ _ _).trans
  have h := T.fee_flow_add x l z u w (Refines.refl _)
  rw [show l+(u:ℝ) = t from add_sub_cancel ..] at h
  rw [Ray.dist_flow, mul_assoc]
  exact add_le_add h le_rfl

lemma fee_ghost_mono (x : A X) {l t : ℝ} (hlt : l ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee x l w z ≤ T.fee x t w z := by
  let u : ℝ≥0 := ⟨t-l, sub_nonneg.mpr hlt⟩
  rw [← T.fee_shift x l u, show l+(u:ℝ) = t from add_sub_cancel .., StateSpace.shift_def,
    Line.shift_pos, ← StateSpace.readRay_id]
  exact T.fee_flow ..

lemma fee_read_relative (f : X → S) {t : ℝ} (ht : 0 ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.read f t) t w z ≤ T.fee (A.anchor X t) t w z +
      2 * t * √(shannon (fun a => (f a, z a)) - shannon f) := by
  let g a := (f a, z a)
  apply (T.fee_dist _ (A.read g t) _ _ _).trans
  have r : Refines g f := Refines.fst
  have e : dist (A.read g t) (A.read f t) = t * √(shannon g - shannon f) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), A.dist_read_of_refines r ht,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr (shannon_mono r))]
  rw [T.fee_read g ht w Refines.snd t, dist_comm, e, ← mul_assoc]

end Switch

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
