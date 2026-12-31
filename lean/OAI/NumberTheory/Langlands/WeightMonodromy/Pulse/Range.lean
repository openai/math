module

public import OAI.NumberTheory.Langlands.Enlarge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Params
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bundle
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Desk band operations

* Clip to a narrow range.
* Drive band for the chain of length m: one boost, small width
  increase, many labels allowed.
* Assemble a marker quote by short strips.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle
open Template Finset

variable {W : Web} {K : GField} {S : Desk W K} {I J : Band K.G}
  {s v M X : ℝ}

lemma half_le_log (p : Nat.Primes) : 1/2 ≤ log (p:ℕ) := by
  have two : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.2.two_le
  have eq : (exp (1/2))^2 = exp 1 := by
    rw [sq, ← exp_add]
    norm_num
  rw [le_log_iff_exp_le (by linarith : (0:ℝ) < (p:ℕ))]
  nlinarith [exp_one_lt_three]

lemma span_le {l r : ℝ} (hle : l ≤ r) (h : J ≤ .Ico l r) :
    J.span ≤ r - l := by
  rcases hle.eq_or_lt with rfl | hle
  · apply le_trans (Band.span_mono h)
    rw [Band.Ico_eq_bot, Band.span_bot, sub_self]
    exact le_rfl
  · apply le_trans (Band.span_mono h)
    rw [Band.span, Band.right_Ico hle, Band.left_Ico hle]

lemma Desk.Allows.clean (h : S.Allows J) (i) : Slots.Clean K (S.σ i) J := by
  rcases h with hm | ⟨_,g⟩
  · exact (hm i).clean _
  · exact fun _ _ _ ha hb _ => (g ha).trans (g hb).symm

structure Clip (S : Desk W K) (J : Band K.G) (s v M : ℝ) : Prop where
  lo : 0 ≤ v
  hi : v ≤ 1/2
  one : 1 ≤ M
  sub : J ≤ .Ico (s-v) s
  allow : S.Allows J
  pieces : J.PiecesLE M

namespace Clip

variable (c : Clip S J s v M)
include c

lemma widen {v'} (hle : v ≤ v') (hv : v' ≤ 1/2) : Clip S J s v' M :=
  ⟨c.lo.trans hle,hv,c.one,c.sub.trans (Band.Ico_mono (by linarith) le_rfl),c.allow,c.pieces⟩

lemma span : J.span ≤ v := by
  simpa using span_le (by linarith [c.lo]) c.sub

lemma narrow (p : Nat.Primes) : J.span ≤ log (p:ℕ) :=
  c.span.trans (c.hi.trans (half_le_log p))

lemma mass : J.mass ≤ K.d := by
  apply J.mass_le_span.trans
  rw [K.card_G]
  exact mul_le_of_le_one_right (by positivity) (by linarith [c.span,c.hi])

lemma cost : J.cost ≤ K.d * exp s :=
  (Band.cost_le c.sub).trans (mul_le_mul_of_nonneg_right c.mass (exp_pos _).le)

lemma clean (i) : Slots.Clean K (S.σ i) J := c.allow.clean i

lemma enlarge {e} (he : 0 ≤ e) (narrow : v+2*e ≤ 1/2) :
    Clip S (J.enlarge e) (s+e) (v+2*e) M := by
  refine ⟨by linarith [c.lo],narrow,c.one,?_,?_,c.pieces.enlarge e⟩
  · rw [show s+e-(v+2*e) = s-v-e by ring]
    exact Band.enlarge_le_Ico c.sub he
  · rcases c.allow with hm | ⟨g,hg⟩
    · exact .inl hm
    refine .inr ⟨g,?_⟩
    intro t l h
    obtain ⟨_,ht,-⟩ := (Band.mem_enlarge he).mp h
    exact hg ht

lemma shift (d) : Clip S (J.shift d (.refl _)) (s+d) v M := by
  refine ⟨c.lo,c.hi,c.one,?_,?_,c.pieces.shift _ _⟩
  · rw [Band.le_iff]
    intro r g h
    have hr : (r-d,g) ∈ J := Band.mem_shift.mp h
    have e : s-v ≤ r-d ∧ r-d < s := c.sub hr
    change s+d-v ≤ r ∧ r < s+d
    constructor <;> linarith
  · rcases c.allow with hm | ⟨g,hg⟩
    · exact .inl hm
    · exact .inr ⟨g,fun _ _ h => hg (Band.mem_shift.mp h)⟩

end Clip

variable {m : ℕ}

def blur (X : ℝ) (m : ℕ) := m * drift X
def drive (J : Band K.G) (X : ℝ) (m : ℕ) :=
  (J.enlarge (blur X m)).shift (log (weight X m)) (.refl _)
def driveTop (s X : ℝ) (m : ℕ) :=
  s + blur X m + log (weight X m)

lemma blur_mono (hX : Large X) : Monotone (blur X) :=
  fun _ _ hm => mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hX.drift_pos.le

lemma blur_nonneg (hX : Large X) (m) : 0 ≤ blur X m :=
  mul_nonneg (Nat.cast_nonneg _) hX.drift_pos.le

lemma drive_exp (hX : Large X) (s m) :
    exp (driveTop s X m) = exp s * (weight X m * exp (blur X m)) := by
  rw [driveTop, exp_add, exp_log (hX.weight_pos _), exp_add]; ring

section Drive

variable (c : Clip S J s v M) (hX : Large X)
include c hX

lemma Clip.drive_band (narrow : v + 2*blur X m ≤ 1/2) :
    Clip S (drive J X m) (driveTop s X m) (v + 2*blur X m) M :=
  (c.enlarge (blur_nonneg hX _) narrow).shift _

lemma Clip.drive_mass :
    (drive J X m).mass ≤ J.mass + K.d * M * (2*blur X m) := by
  rw [drive,Band.mass_shift,← K.card_G]
  exact c.pieces.mass_enlarge (blur_nonneg hX _)

lemma Clip.drive_cost :
    (drive J X m).cost ≤ J.cost * weight X m +
      (K.d * M * (2*blur X m)) * exp (driveTop s X m) := by
  let J' := J.enlarge (blur X m)
  have hj : J ≤ J' := Band.le_enlarge _ (blur_nonneg hX _)
  let I := J' \ J
  have hd : Disjoint I J := disjoint_sdiff_self_left
  have eq : I ⊔ J = J' := sdiff_sup_cancel hj
  have hm : I.mass ≤ K.d * M * (2*blur X m) := by
    rw [← K.card_G]
    have h := Band.mass_sup hd
    rw [eq] at h
    linarith [c.pieces.mass_enlarge (blur_nonneg hX m)]
  have cost : I.cost ≤ K.d * M * (2*blur X m) * exp (s + blur X m) :=
    (Band.cost_le (sdiff_le.trans (Band.enlarge_le_Ico c.sub (blur_nonneg hX _)))).trans
      (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
  rw [drive,Band.cost_shift,driveTop,exp_add,exp_log (hX.weight_pos _)]
  change J'.cost * _ ≤ _
  rw [← eq, Band.cost_sup hd, add_comm I.cost, add_mul, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cost (hX.weight_pos _).le)

lemma Clip.drive_ladder (narrow : v + 2*blur X m ≤ 1/2) (i) :
    Ladder X m (S.σ i) J (drive J X m) := by
  let L (j) := log (weight X m) - log (weight X j)
  let B (j) := (J.enlarge (blur X (m-j))).shift (L j) (.refl _)
  refine ⟨B,?_,?_⟩
  · rw [Band.le_iff]
    intro r g hr
    change (r - L m,g) ∈ J.enlarge (blur X (m-m))
    simpa [L,blur]
  intro j hj
  have step : blur X (m-(j+1)) + drift X = blur X (m-j) := by
    rw [show m-j=m-(j+1)+1 by omega]
    unfold blur
    push_cast
    ring
  have le := blur_mono hX (Nat.sub_le m (j+1))
  have c' := (c.enlarge (e := blur X (m-(j+1))) (blur_nonneg hX _) (by linarith)).shift (L (j+1))
  refine ⟨c'.narrow _, c'.clean i, ?_⟩
  intro r g hr e he
  change (r - L (j+1),g) ∈ J.enlarge (blur X (m-(j+1))) at hr
  obtain ⟨x,hx,err⟩ := (Band.mem_enlarge (blur_nonneg hX _)).mp hr
  have hb : (r - L (j+1) - e,g) ∈ J.enlarge (blur X (m-j)) := by
    refine (Band.mem_enlarge (blur_nonneg hX _)).mpr ⟨x,hx,abs_le.mpr ?_⟩
    constructor <;> linarith [abs_le.mp err, abs_le.mp he]
  constructor
  · have eq : r - log (exp e * weight X j / weight X (j+1)) - L j = r - L (j+1) - e := by
      rw [log_div (mul_pos (exp_pos _) (hX.weight_pos _)).ne' (hX.weight_pos _).ne',
        log_mul (exp_pos _).ne' (hX.weight_pos _).ne', log_exp]
      unfold L; ring
    exact Band.mem_shift.mpr (eq.symm ▸ hb)
  · have eq : r - log (exp e / weight X (j+1)) - log (weight X m) = r - L (j+1) - e := by
      rw [log_div (exp_pos _).ne' (hX.weight_pos _).ne', log_exp]
      unfold L; ring
    have hle := Band.enlarge_mono (le_refl J) (blur_nonneg hX _)
      (blur_mono hX (Nat.sub_le m j))
    exact Band.mem_shift.mpr (eq.symm ▸ hle hb)

end Drive

section Sales
variable [FineWeb W]

lemma Desk.Ready.box_batch (h : S.Ready) (c : Clip S J s v M)
    {ι : Type*} (B : Finset ι) (A : ι → Band K.G) (hb : B.sup A ≤ J) (n H i) :
    S.box (B.sup A) n H i = B.sup (fun j => S.box (A j) n H i) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp only [sup_empty]
    refine (Echo.eq_of_le_len bot_le ?_).symm
    simp [box, Echo.len_bot, (h.active i).box_len]
  | insert j B hj ih =>
    rw [sup_insert] at hb
    rw [sup_insert, sup_insert, ← ih (le_trans le_sup_right hb)]
    exact (h.active i).box_sup _ _ _
      ((Band.span_mono hb).trans (c.narrow _)) ((c.clean i).mono hb)

def taxBase (W : Web) (K : GField) (X w : ℝ) :=
  w + 100 * (log W.R + log (rootDiscr K) + 1) + 10^7 * log X

def tax (W : Web) {K : GField} (J : Band K.G) (s M X H w : ℝ) :=
  (1 + 2 * W.δ * H) *
    (taxBase W K X w * J.cost + K.d * M * (4*10^7 * exp s / X)) / W.c

private lemma tax_error {a b : ℝ} (h : a < b) (w : b-a ≤ 1) (hb : b ≤ s) (hX : 0 < X) :
    (log (4 / min 1 (b-a)) - log X) * (exp b - exp a) ≤ 4 * exp s / X := by
  have ha := sub_pos.mpr h
  rw [min_eq_right w, ← log_div (by positivity) hX.ne']
  have e : exp b - exp a ≤ (b-a)*exp s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) ha.le)
    have q := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
    rw [← exp_add, sub_add_cancel] at q
    linarith
  calc
    _ ≤ 4/(b-a)/X * ((b-a)*exp s) :=
      mul_le_mul (log_le_self (by positivity)) e
        (sub_nonneg.mpr (exp_le_exp.mpr h.le)) (by positivity)
    _ = _ := by field_simp

lemma Desk.Armed.quote (h : S.Armed) (c : Clip S J s v M)
    (hc : 0 < W.c) (hX : 0 < X) {H w : ℝ} (hH : 0 ≤ H) (hw : 0 ≤ w) :
    Quote (S.box J 1 H) w (tax W J s M X H w) := by
  let g := fun r : Band.Strip K.G => S.box r.band 1 H
  let err := 4*10^7 * exp s / X
  let f := fun r : Band.Strip K.G => (1+2*W.δ*H) * (taxBase W K X w * r.band.cost + err) / W.c
  have nn : 0 ≤ 1+2*W.δ*H := by have := W.nonneg; positivity
  have eq : S.box J 1 H = fun i => J.strips.sup (fun r => g r i) := by
    funext i
    have e := h.toReady.box_batch c _ _ (le_of_eq J.sup_strips) 1 H i
    rwa [J.sup_strips] at e
  rw [eq]
  refine (Quote.sup (g := g) (f := f) ?_).weaken le_rfl ?_
  swap
  · have eqCost : J.cost = ∑ r ∈ J.strips, r.band.cost := by
      simpa [J.sup_strips] using Band.cost_finset_sup J.pairwiseDisjoint_strips
    dsimp only [f]
    rw [← sum_div, ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← mul_sum, ← eqCost, tax]
    have nb : (J.strips.card:ℝ) ≤ K.d * M := by
      simpa only [K.card_G] using c.pieces.card_strips
    unfold err
    gcongr
  · intro r hr
    have hr' := Band.strip_le hr
    have hab := (Band.mem_strips.mp hr).lt
    have width := (Band.span_mono hr').trans (c.span.trans c.hi)
    rw [Band.Strip.band, Band.span, Band.left_one _ hab, Band.right_one _ hab] at width
    refine (h.tickets r.g _ _ H w hab width hH hw).weaken le_rfl ?_
    have hb : r.b ≤ s := by
      rw [← Band.right_one r.g hab]
      exact Band.right_le (Band.one_ne_bot hab) (hr'.trans c.sub)
    unfold toll f err taxBase
    have hw : r.b - r.a ≤ 1 := by linarith
    have pos := sub_nonneg.mpr (exp_le_exp.mpr hab.le)
    rw [Band.Strip.band, Band.cost_one, max_eq_left pos]
    apply div_le_div_of_nonneg_right _ hc.le
    apply mul_le_mul_of_nonneg_left _ nn
    linear_combination 100 * (mul_le_mul_of_nonneg_right hw pos) + 10^7 * (tax_error hab hw hb hX)

end Sales

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
