module

public import OAI.NumberTheory.Langlands.ProbePeak
public import OAI.NumberTheory.Langlands.Probe.Forecast
import OAI.NumberTheory.Langlands.Price.Vertex
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.PriceRay

/-!
# Forecast in integral dimension one

Use vertex price on pair (j,j+1), with weights z+j+1, −(z+j).
Compare across pairs via a single Kronecker triangle and uniqueness up to
a half-turn. Sharp recovery angles via dévissage into two singletons.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Fire

open _root_.CategoryTheory Limits Filter Topology
open scoped Real

def lampion (z : ℂ) (j : ℤ) : ℂ := j + z

def θ (z : ℂ) (j : ℤ) := angle z j

variable {z : ℂ}

lemma θπ (z j) : π * θ z j = (lampion z j).arg := by
  rw [θ, angle, mul_div_cancel₀ _ (Real.pi_ne_zero)]
  simp [lampion]

@[simp] lemma im (z j) : (lampion z j).im = z.im := by simp [lampion]

lemma nr (hz : 0 < z.im) (j) : lampion z j ≠ 0 := by
  intro k
  apply hz.ne'
  rw [← im z j, k]; rfl

lemma pos (hz : 0 < z.im) (j) : 0 < ‖lampion z j‖ := norm_pos_iff.mpr (nr hz j)

lemma dec (hz : 0 < z.im) (j) : θ z (j+1) < θ z j := by
  rw [θ, θ, angle_eq hz, angle_eq hz, div_lt_div_iff_of_pos_right Real.pi_pos]
  gcongr
  omega

lemma tends (hz : 0 < z.im) (j) : ContinuousAt (θ · j) z := by
  have p : lampion z j ∈ Complex.slitPlane := .inr (by rw [im]; exact hz.ne')
  simp only [θ, angle, Complex.ofReal_intCast]
  exact ((Complex.continuousAt_arg p).comp (f := fun z => (j : ℂ) + z) (by fun_prop)).div_const _

lemma glow (z j) : (‖lampion z j‖ : ℂ) * ray (θ z j) = lampion z j := by
  rw [ray,θπ,Complex.norm_mul_exp_arg_mul_I]

lemma neg_ray (p) : ray (p-1) = -ray p := by
  simpa [ray_one] using congrArg Neg.neg (ray_add (p-1) 1).symm

def gap (z : ℂ) (j : ℤ) := θ z (j+1)-(θ z j-1)

lemma gap_ok (hz : 0 < z.im) (j) : gap z j ∈ Set.Ico 0 1 := by
  rw [gap]
  have a : 0 < θ z (j+1) := angle_pos hz _
  have b : θ z j < 1 := angle_lt_one hz _
  constructor <;> linarith [dec hz j]

lemma aperture (hz : 0 < z.im) (j) :
    z.im ≤ Real.cos (π * (gap z j/2)) * ‖lampion z (j+1)‖ * (2 * ‖lampion z j‖) := by
  let x := π * (θ z j - θ z (j+1)) / 2
  have hgap := gap_ok hz j

  have c : 0 < Real.cos (π * (gap z j/2)) := cos_pi_mul_pos
    (abs_lt.mpr ⟨by linarith [hgap.1], by linarith [hgap.2]⟩)
  have s : Real.sin (2*x) ≤ Real.cos (π * (gap z j/2)) * 2 := by
    rw [Real.sin_two_mul, show Real.sin x = Real.cos (π * (gap z j/2)) by
      rw [show x = π/2 - π * (gap z j/2) by unfold x gap; ring,Real.sin_pi_div_two_sub]]
    nlinarith [Real.cos_le_one x]
  suffices a : z.im = Real.sin (2*x) * ‖lampion z (j+1)‖ * ‖lampion z j‖ by
    refine a.le.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right s (norm_nonneg _)) (norm_nonneg _)).trans ?_)
    exact le_of_eq (by ring)
  rw [show 2*x = π * θ z j - π * θ z (j+1) by unfold x; ring,
    θπ, θπ,Real.sin_sub, Complex.sin_arg, Complex.sin_arg,
    Complex.cos_arg (nr hz _), Complex.cos_arg (nr hz _), im, im]
  have a := pos hz j
  have b := pos hz (j+1)
  field_simp
  simp [lampion]

def power (z : ℂ) (j : ℤ) := duo ‖lampion z (j+1)‖ ‖lampion z j‖
def phase (z : ℂ) (j : ℤ) := duo (θ z (j+1)) (θ z j-1)

variable {C D : TriCat.{0}}

abbrev Lit (F : ℤ → C ⥤ D) (P : Price D) (z : ℂ) (j : ℤ) (V : Price C) :=
  V.Vertex (D := fun _ => D) (fun _ => P) (duo (F j) (F (j+1))) (power z j) (phase z j)
    (θ z j-1) (θ z (j+1))

variable {F : ℤ → C ⥤ D} (l : Lamp F) {P : Price D} {j : ℤ} {V : Price C}

include l in
lemma exists_lit (hz : 0 < z.im) (j) (pc : P.Complete) : ∃ V, Lit F P z j V :=
  l.vertex j pc _ (phase z j) (by rintro (_|_) <;> exact pos hz _) (gap_ok hz j)

lemma sum_duo {R : Type} [AddCommMonoid R] (f : Bool → R) :
    ∑ i, f i = f false + f true := by simp [add_comm]

def formula (f : ℤ → ℂ) (z : ℂ) (j : ℤ) :=
  lampion z (j+1) * f j - lampion z j * f (j+1)

lemma charge (h : Lit F P z j V) (X) :
    V.Z X = formula (fun i => P.Z ((F i).obj X)) z j := by
  rw [h.charge X, sum_duo]
  simp [formula, phase, duo, power, glow, neg_ray]
  rw [sub_eq_add_neg]

include l in
lemma common (P : Price D) (X) (z : ℂ) (j : ℤ) :
    formula (fun i => P.Z ((F i).obj X)) z j =
    formula (fun i => P.Z ((F i).obj X)) z 0 := by
  let g := formula (fun i => P.Z ((F i).obj X)) z
  have k (i : ℤ) : g i = g (i+1) := by
    have t := P.add (l.triangle X i)
    rw [P.add (D.biprod_tri ..).ext, show i+2 = i+1+1 by omega] at t
    dsimp [g, formula, lampion]
    push_cast
    linear_combination (-((i : ℂ)+1+z)) * t
  change g j = _
  induction j using Int.induction_on with
  | zero => rfl
  | succ i a => rw [← k, a]
  | pred i a => rw [k, sub_add_cancel, a]

include l

lemma split_low (h : Lit F P z j V) {X p}
    (a : P.Low (p-θ z (j+1)) ((F j).obj X))
    (b : P.Low (p-(θ z j-1)) ((F (j+1)).obj X)) :
    V.Low p X := by
  obtain ⟨A,B,t,s,u⟩ := l.blink X j
  apply V.low_ext t
  · refine (h.single_low true (by rintro (_|_) n; exact s; contradiction) p).mpr ?_
    exact P.low_iso b (((t.map (l.exact _)).iso₁ u).some.symm)
  · refine (h.single_low false (by rintro (_|_) n; contradiction; exact u) p).mpr ?_
    exact P.low_iso a (((t.map (l.exact _)).iso₂ s).some)

lemma split_high (h : Lit F P z j V) {X p}
    (a : P.High (p-θ z (j+1)) ((F j).obj X))
    (b : P.High (p-(θ z j-1)) ((F (j+1)).obj X)) :
    V.High p X := by
  obtain ⟨A,B,t,s,u⟩ := l.blink X j
  apply V.high_ext t
  · refine (h.single_high true (by rintro (_|_) n; exact s; contradiction) p).mpr ?_
    exact P.high_iso b (((t.map (l.exact _)).iso₁ u).some.symm)
  · refine (h.single_high false (by rintro (_|_) n; contradiction; exact u) p).mpr ?_
    exact P.high_iso a (((t.map (l.exact _)).iso₂ s).some)

lemma redeem_lo (hz : 0 < z.im) (h : Lit F P z j V) {X p}
    (a : P.Low p ((F j).obj X)) (b : P.Low (p+1) ((F (j+1)).obj X)) :
    V.Low (p+θ z j) X :=
  split_low l h (P.low_mono a (by linarith [dec hz j])) (P.low_mono b (by linarith))

lemma redeem_hi (hz : 0 < z.im) (h : Lit F P z j V) {X p}
    (a : P.High (p-1) ((F j).obj X)) (b : P.High p ((F (j+1)).obj X)) :
    V.High (p-(1-θ z (j+1))) X :=
  split_high l h (P.high_mono a (by linarith)) (P.high_mono b (by linarith [dec hz j]))

lemma adjacent (hz : 0 < z.im) (h : Lit F P z j V) {W}
    (k : Lit F P z (j+1) W) : V = W := by
  apply Price.Disp.eq_one
  · constructor
    · intro p X v
      obtain ⟨_,s⟩ := D.exists_susp ((F j).obj X)
      have a := h.high v true
      apply k.of_high
      rw [show p-1-(θ z (j+1)-1) = p-θ z (j+1) by ring]
      rintro (_|_)
      · exact a
      · have t := (l.triangle X j).rot s
        rw [show j+2=j+1+1 by omega] at t
        exact P.high_ext t (P.high_ext (D.biprod_tri ..).ext a a)
          (P.high_shift s (h.high v false) (by linarith))
    · intro p X v
      have a := h.low v true
      have fee := Price.Blend.right (P := P) (l.triangle X j)
      rw [show j+2=j+1+1 by omega] at fee
      have b := fee.low (h.low v false) (P.low_ext (D.biprod_tri ..).ext a a)
      exact W.low_mono (redeem_lo l hz k a b) (by linarith [dec hz j])
  · funext X
    rw [charge h, charge k, common l _ _ _ j, common l _ _ _ (j+1)]

lemma all_lit (hz : 0 < z.im) (pc : P.Complete) :
    ∃ V, ∀ j, Lit F P z j V := by
  choose V k using fun j => exists_lit l hz j pc
  have e (j) := adjacent l hz (k j) (k _)
  refine ⟨V 0, fun j => ?_⟩
  suffices V j = V 0 by rw [← this]; exact k _
  induction j using Int.induction_on with
  | zero => rfl
  | succ i a => rw [← e, a]
  | pred i a => rw [e, sub_add_cancel, a]

omit l

lemma left_cost (z : Unit → ℂ) (x) :
    left (one 1) z (realInt x) = 1-θ (z ()) (x ()) := by simp [one, left, realInt, θ]

lemma right_cost (z : Unit → ℂ) (x) :
    right (one 1) z (realInt x) = θ (z ()) (x ()) := by simp [one, right, realInt, θ]

abbrev wide (F : ℤ → C ⥤ D) (x : Unit → ℤ) := F (x ())

variable {w : Unit → ℂ}

lemma issue (hw : w ∈ upper) (k : ∀ j, Lit F P (w ()) j V) :
    Issue (one 1) (wide F) P V w w := by
  have a (j) : 0 < θ (w ()) j := angle_pos (hw ()) _
  have b (j) : θ (w ()) j < 1 := angle_lt_one (hw ()) _
  have fee (i : Unit → ℤ) (hi : i ∈ box (one 1) 0) (x y : ℤ) (eq : i () = 0 → x = y) :
      θ (w ()) x ≤ θ (w ()) y + toll i := by
    rw [toll, Fintype.sum_unique]
    change _ ≤ _ + (i () : ℝ)
    rcases (box_zero.mp hi ()).1.eq_or_lt with z | z
    · rw [eq z.symm, ← z]; simp
    · have : (1 : ℝ) ≤ i () := by exact_mod_cast (show 1 ≤ i () by omega)
      linarith [a y, b x]
  constructor
  · intro p X x i hi v u hu
    rw [right_cost] at hu
    rw [← add_sub_cancel_right u (θ (w ()) ((x-i) () + 1))]
    exact (k ((x-i) ())).high (v (by
      linarith [fee i hi ((x-i) () + 1) ((x+1) ()) (by intro e; simp [e])])) false
  · intro p X x i hi v
    have t : P.Low _ ((F ((x+i) () - 1 + 1)).obj X) :=
      (k ((x+i) () - 1)).low v true
    rw [sub_add_cancel] at t
    refine P.low_mono t ?_
    rw [left_cost]
    linarith [fee i hi ((x-1) ()) ((x+i) () - 1) (by intro e; simp [e])]

include l in
lemma redeem (hw : w ∈ upper) (k : ∀ j, Lit F P (w ()) j V) :
    Redeem (one 1) (wide F) P V w := by
  have a : (0 : Unit → ℤ) ∈ box (one 1) 0 := zero_mem_box_zero _
  have b : (1 : Unit → ℤ) ∈ box (one 1) 0 := box_zero.mpr (fun _ => ⟨zero_le_one,le_rfl⟩)
  have t : toll (1 : Unit → ℤ) = 1 := by simp [toll]
  constructor
  · intro p X x h u hu
    have v := h _ a
    have m := h _ b
    rw [toll_zero, sub_zero, sub_zero] at v
    rw [t] at m
    rw [left_cost, ← sub_add_cancel (x ()) 1] at hu
    rw [← add_sub_cancel_right u (1-θ (w ()) (x () - 1 + 1))]
    refine redeem_hi l (hw ()) (k _) (m (by linarith)) ?_
    erw [sub_add_cancel]
    rw [sub_add_cancel] at hu
    exact v (by linarith)
  · intro p X x h
    have v := h _ a
    have m := h _ b
    rw [toll_zero, add_zero, add_zero] at v
    rw [t] at m
    rw [right_cost]
    exact redeem_lo l (hw ()) (k _) v m

lemma read (hz : 0 < z.im) (k : Lit F P z j V) (X) :
    P.mass ((F j).obj X) ≤ (z.im⁻¹ * (2 * ‖lampion z j‖)) * V.mass X := by
  have c : 0 ≤ Real.cos (π * (gap z j/2)) := k.cos_pos.le
  have t := k.le_mass X
  rw [sum_duo] at t
  rw [mul_assoc, le_inv_mul_iff₀ hz]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (aperture hz j) (P.mass_nonneg _)
    _ = (2 * ‖lampion z j‖) * (Real.cos (π * (gap z j/2)) *
        (‖lampion z (j+1)‖ * P.mass ((F j).obj X))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (k.pos true).le (P.mass_nonneg _))) c) t) (by positivity)

variable {x : Unit → ℤ} {R : ℝ}

lemma bound (hw : w ∈ upper) (h : Temperate w x R) :
    0 ≤ R ∧ ‖lampion (w ()) (x ())‖ ≤ 2 * R := by
  have i := hw ()
  obtain ⟨a,b⟩ := h.1 ()
  refine ⟨i.le.trans b,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [im, abs_of_pos i, lampion, Complex.add_re, Complex.intCast_re, add_comm _ (w ()).re]
  linarith

def rate : TollRate where
  cost R := max 1 (max (R*(2*(2*R))) (4*R+1))
  pos _ := one_pos.trans_le (le_max_left ..)

lemma meter (hw : w ∈ upper) (k : ∀ j, Lit F P (w ()) j V) :
    Meter (one 1) (wide F) P V w rate where
  eval {x R} h X := by
    obtain ⟨p,a⟩ := bound hw h
    refine (read (hw ()) (k (x ())) X).trans (mul_le_mul_of_nonneg_right ?_ (V.mass_nonneg _))
    dsimp [rate]
    exact le_max_of_le_right (le_max_of_le_left (mul_le_mul (h.2 ())
      (by linarith) (by positivity) p))
  recover {x R} h X {e} he m := by
    have u := (k (x ())).mass_le X
    rw [sum_duo] at u
    have a := (bound hw h).2
    have b : ‖lampion (w ()) (x () + 1)‖ ≤ 2 * R + 1 := by
      rw [show lampion (w ()) (x () + 1) = lampion (w ()) (x ()) + 1 by
        simp [lampion,add_right_comm]]
      exact (norm_add_le _ _).trans (by simpa)
    have m₀ := m x (fun i => ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩)
    have m₁ := m (x+1) (fun i => ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩)
    refine u.trans ((add_le_add (mul_le_mul_of_nonneg_left m₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left m₁ (norm_nonneg _))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (by linarith))) he

variable {path : (Unit → ℂ) → Price C}
  (k : ∀ w ∈ upper, ∀ j, Lit F P (w ()) j (path w))

include k

lemma continuousOn : ContinuousOn path upper := by
  intro w hw
  have p : Tendsto (fun z : Unit → ℂ => z ()) (𝓝[upper] w) (𝓝 (w ())) :=
    (continuous_apply ()).continuousAt.continuousWithinAt
  have t j := (tends (hw ()) j).tendsto.comp p
  have n (j : ℤ) := (p.const_add (j : ℂ)).norm
  exact (k w hw 0).tendsto
    (r := fun z => power (z ()) 0) (a := fun z => phase (z ()) 0)
    (l := fun z => θ (z ()) 0-1) (u := fun z => θ (z ()) (0+1))
    (q := fun _ _ => P)
    (mem_of_superset self_mem_nhdsWithin (fun z hz => k z hz _)) (fun _ => tendsto_const_nhds)
    (fun | false => n _ | true => n _) (fun | false => t _ | true => (t _).sub_const _)
    ((t _).sub_const _) (t _)

include l

lemma stamp (X : C) :
    Stamp (one 1) Int.cast (fun x => P.Z ((wide F x).obj X)) upper
      (fun w => (path w).Z X) := by
  let f := fun i => P.Z ((F i).obj X)
  let p := MvPolynomial.C (f 0) + MvPolynomial.C (f (0+1) - f 0) * MvPolynomial.X ()
  have e (w : Unit → ℂ) (j : ℤ) :
      MvPolynomial.eval (-w) p = formula f (w ()) j := by
    rw [common l P X _ j]
    simp [p, formula, lampion]
    ring
  refine ⟨p, fun _ => ?_,fun x => ?_,fun z hz => (charge (k z hz 0) X).trans (e z 0).symm⟩
  · unfold p
    exact (MvPolynomial.degreeOf_add_le ..).trans
      (max_le (by simp) ((MvPolynomial.degreeOf_mul_le ..).trans (by rw [MvPolynomial.degreeOf_C]; simp [one])))
  · change f (x ()) = _
    rw [← neg_neg (Int.cast ∘ x), e _ (x ())]
    simp [formula,lampion]

omit k

lemma forecasted : Forecasted (one 1) (wide F) rate := by
  intro P
  choose v h using fun w : Unit → ℂ => show ∃ V : Price C, V.Complete ∧
      (w ∈ upper → ∀ j, Lit F P.val (w ()) j V) from by
    by_cases hw : w ∈ upper
    · obtain ⟨V,a⟩ := all_lit l (hw ()) P.property
      exact ⟨V,(a 0).complete,fun _ => a⟩
    · obtain ⟨V,a⟩ := all_lit l (z := Complex.I) (by simp) P.property
      exact ⟨V,(a 0).complete,fun p => (hw p).elim⟩
  have k w := (h w).2
  exact ⟨v,{
    exact _ := l.exact _
    complete w := (h w).1
    continuousOn := continuousOn k
    charge := stamp l k
    issue hw := issue hw (k _ hw)
    redeem hw := redeem l hw (k _ hw)
    meter hw := meter hw (k _ hw)
  }⟩

end OAI.NumberTheory.Langlands.Probe.Fire

namespace OAI.NumberTheory.Langlands.Probe
open DG

public theorem firefly [LampAPI] :
    ∃ r, ∀ (A : DGCat.{0}) [Stable A],
      Forecasted (one 1) (C := (cat ℤ (one 1) A).triCat) (A := A.triCat)
        (eval ℤ (one 1) A) r :=
  ⟨_,fun A _ => Fire.forecasted (LampAPI.lamp A)⟩

end OAI.NumberTheory.Langlands.Probe
