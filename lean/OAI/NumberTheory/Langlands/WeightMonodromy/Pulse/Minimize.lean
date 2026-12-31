module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Ray
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bath
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Norm minimality and the sensor pairing

Reading the echo on ψ (the difference with fresh CRT digit) forces
norm at least that of the specializing sensor, by freshness. The
echo may not fit the CRT digit, but does fit after radial contraction.
Then we use this norm bound along interpolations with the specializing
sensor to obtain a pairing lower bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT _root_.NumberField ArithmeticIntersections Real Tensor

namespace Request
variable (R : Request)

lemma pos : 0 < R.u := sub_pos.mpr R.ab

lemma span : R.J.span = R.u := by
  rw [Band.span, Band.right_one _ R.ab, Band.left_one _ R.ab]
lemma mass : R.J.mass = R.u :=
  (Band.mass_one ..).trans (max_eq_left R.pos.le)

variable {G : Geo finiteKit} {p : Nat.Primes} {S : Slots G R.K}
  {τ : R.K →+* Cp p} {t : ℝ}
  (g : Slots.Geometry S τ) (ht : 0 ≤ t)

include g ht

lemma len : (S.box R.J Set.univ 1 t).len = R.u*t := by
  simp [g.box_len,R.mass,ht]
lemma sq : (S.box R.J Set.univ 1 t).sq = R.u*t^2 := by
  simp [g.box_sq,R.mass,ht]
lemma bound : (S.box R.J Set.univ 1 t).Bound t := by
  simpa [ht] using g.box_bound R.J Set.univ 1 t

end Request

variable {R : Request}

namespace Chamber

variable (C : Chamber R)

private lemma fits_digit {G : Geo finiteKit} [Echo.API G]
    {P : Echo G (𝓞 R.K)} {p : Nat.Primes} {n : ℕ} (d : (p:ℕ)^n ∣ (C.n:ℕ))
    (f : P.Fits (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.digit R.K p n)) : P.Fits C.digit := by
  apply f.up (Function.RightInverse.surjective C.dig)
  intro x hx
  have dv := OKMod.mk_eq_zero.mp hx
  change red R.K p n x = 0
  rw [red_eq_zero]
  have h : (p : 𝓞 R.K)^n ∣ C.n := by
    exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 R.K) d
  exact dvd_trans h dv

variable [R.M.Energy]

scoped instance (M : Mill) [M.Energy] (i : Option M.ι) : Fine (M.net.web.B i) :=
  Mill.Energy.there (M := M) i

private lemma local_fit {i t}
    (ht : t ≤ log ((R.M.site i).p:ℕ) * exp R.a) :
    (R.lEcho i t).Fits C.digit := by
  let : Echo.API (R.M.D.W.loc (R.M.site i)) := (Mill.Energy.here (M := R.M) i).echo
  obtain ⟨k,hk,d⟩ := C.rich i
  have v := (R.geo i).box_fits_small Set.univ 1 (R.span.le.trans hk)
    (show t ≤ _ from by rw [Band.left_one _ R.ab]; exact ht)
  exact C.fits_digit (n := k*1) (by simpa using d) v

lemma zoom_rep (t) : (R.zEcho t).Rep C.digit (C.target t) := by
  obtain ⟨k,hk,d⟩ := C.rich none
  have f := R.M.law_zoom.fitsAll R.K (R.σ none) rfl Set.univ 1 t (R.span.le.trans hk)
  exact (C.fits_digit (P := R.zEcho t) (n := k*1) (by simpa using d) f).rep

private lemma slope {a b c d : ℝ} (h : ∀ t : ℝ, 0 ≤ t → a + t*b ≤ c + t*d) : b ≤ d := by
  by_contra! g
  have h0 := h 0 le_rfl
  have pos := sub_pos.mpr g
  have hh := h ((c-a)/(b-d)+1) (by have : 0 ≤ c-a := by linarith only [h0]
                                   positivity)
  linarith only [hh,g,div_mul_cancel₀ (c-a) pos.ne']

omit [R.M.Energy] in
private lemma norm_min [Gear] {G : Geo finiteKit} [Echo.API G] [Control G] [Split G]
    [FiniteAPI G]
    {P : Echo G (𝓞 R.K)} (fit : P.Fits C.digit)
    {x : State G C.Y} (w : Watch x P C.ψ) :
    P.sq ≤ dist x 0 ^ 2 := by
  let r : Em G C.F := P.view C.digit
  have h : Sees r x (fun a => -C.pick a.1 + a.2) := by
    rw [show (fun a : C.Y => -C.pick a.1 + a.2) = (fun a => C.digit (C.ψ a)) from
      funext fun a => by rw [C.digit_diff,sub_eq_add_neg,add_comm]]
    exact (fit.rep.reads_iff w.low).mp w.read
  have see : Sees r (grade x).2 id :=
    sees_iff.mpr (le_antisymm ((miss_snd_add (X := R.X) (Y := C.F.lab) r w.low
      (fun i => -C.pick i) id).trans_eq h.zero)
      (miss_nonneg ..))
  have e (t : ℝ) (ht : 0 ≤ t) : cap t r ≤ cost t (grade x).2 :=
    (le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _))).trans
      (FiniteAPI.fresh see fit.rep.pos ht)

  rw [← fit.rep.details.sq_eq]
  apply slope (a := lon (grade x).1 + lon r.state) (c := lon x)
  intro t ht
  rw [add_assoc]
  have a : lon (grade x).1 ≤ cost t (grade x).1 :=
    le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _))
  exact (add_le_add a (e t ht)).trans (Gear.grade_cost ht x)

variable [Gear] [RayGear]

omit [Gear] in
private lemma radial_sq {G : Geo finiteKit} {X : L} (x : State G X) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    dist (interp 0 x r) 0 ^ 2 ≤ r ^ 2 * dist x 0 ^ 2 := by
  have e := RayGear.cat 0 x hr 0
  rw [dist_self,dist_comm 0] at e
  linarith only [e]

lemma sun_min {i t} (ht : 0 ≤ t) {x}
    (w : Watch x (R.lEcho i t) C.ψ) :
    R.u * t^2 ≤ dist x 0 ^ 2 := by
  let G := R.M.D.W.loc (R.M.site i)
  let : Echo.API G := (Mill.Energy.here (M := R.M) i).echo
  let : FiniteAPI G := (Mill.Energy.here (M := R.M) i).meter.fin
  let d := log ((R.M.site i).p:ℕ) * exp R.a
  have pos : 0 < d :=
    mul_pos (log_pos (by exact_mod_cast (R.M.site i).p.2.one_lt)) (exp_pos _)
  let r := min 1 (d/(t+1))
  have rp : 0 < r := by unfold r; positivity
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨rp.le,min_le_left ..⟩
  have tiny : r*t ≤ d :=
    (mul_le_mul_of_nonneg_left (show t ≤ t+1 by linarith) rp.le).trans
      ((le_div_iff₀ (by positivity : 0 < t+1)).mp (min_le_right ..))
  have a := C.norm_min (C.local_fit tiny) (Watch.contract hr
    ((R.geo i).box_contracts _ _ _ _ hr.1 hr.2) w)
  have e : (R.lEcho i (r*t)).sq = R.u * (r*t)^2 :=
    R.sq (R.geo i) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos rp 2)
  rw [e] at a
  linarith only [a,radial_sq x hr]

omit [RayGear] in
lemma zoom_min {t} (ht : 0 ≤ t) {x}
    (w : Watch x (R.zEcho t) C.ψ) :
    R.u * t^2 ≤ dist x 0 ^ 2 := by
  have e : (R.zEcho t).sq = R.u*t^2 := R.sq R.zGeo ht
  rw [← e]
  exact C.norm_min (C.zoom_rep t).fits w

omit [R.M.Energy] [Gear] in
lemma sun_sq (i) {t} (ht : 0 ≤ t) :
    dist (C.sun i t) 0 ^ 2 = R.u*t^2 := by
  rw [sun,ray,Solar.norm,RayGear.stretch _ ht,mul_pow,C.disk.norm R.ab C.wide,mul_comm]

omit [R.M.Energy] [Gear] in
lemma cool_sq {t} (ht : 0 ≤ t) :
    dist (C.cool t) 0 ^ 2 = R.u*t^2 :=
  (congrArg (· ^ 2) (R.M.Z.cool.norm (C.sun none t))).trans (C.sun_sq none ht)

omit [Gear] [RayGear] in
private lemma first_order {w u v b d : ℝ}
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1,
      w*((1-s)*u+s*v)^2 ≤ (1-s)*(w*u^2)+s*b-s*(1-s)*d) :
    u * (w*v) ≤ (w*u^2+b-d)/2 := by
  suffices 2*u*(w*v) ≤ w*u^2+b-d by linarith
  apply slope (a := w*v^2) (c := b)
  intro t ht
  have pos : 0 < t+1 := by positivity
  have g := h (1/(t+1)) ⟨by positivity,(div_le_one pos).mpr (by linarith)⟩
  field_simp at g
  linarith only [g]

lemma sun_pair [Bose.FreshAPI] [OpticAPI]
    {i h t} (hh : 0 ≤ h) (ht : 0 ≤ t) {x} (w : Watch x (R.lEcho i h) C.ψ) :
    t * (R.u*h) ≤ pairing x (C.sun i t) := by
  rw [pairing,C.sun_sq i ht,add_comm,dist_comm x (C.sun i t)]
  apply first_order
  intro s hs
  have m : 0 ≤ (1-s)*t+s*h :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht) (mul_nonneg hs.1 hh)
  have low := C.sun_min m (Request.window_mix ht hh hs (C.watch_sun i ht) w)
  rw [← C.sun_sq i ht] -- in RHS
  exact low.trans (RayGear.cat _ _ hs _)

abbrev topFc (G : Geo finiteKit) (H) := anchor G C.F.lab H

omit [RayGear] in
private lemma read_top {i h H} (hh : 0 ≤ h) (le : h ≤ H)
    {x} (w : Watch x (R.lEcho i h) R.x) :
    Watch (x ⊗ₑ C.topFc _ H) (R.lEcho i h) C.ψ := by
  let G := R.M.D.W.loc (R.M.site i)
  let : Echo.API G := (Mill.Energy.here (M := R.M) i).echo
  have low : LowAll (C.topFc G H) 0 :=
    fun _ _ => emit_anchor _ _ _ (hh.trans le)
  have read : (R.lEcho i h).Reads (C.topFc G H) C.rep :=
    (R.bound (R.geo i) hh).2 (fun _ _ => emit_anchor _ _ _ le)
  exact ⟨Gear.low_prod w.low low, ((Flow.right _ _ w.low).reads low read).sub
    ((Flow.left _ _ low).reads w.low w.read)⟩

lemma transferred_pair [Bose.FreshAPI] [OpticAPI] (mix : R.M.Mixture)
    {h H} (hh : 0 ≤ h) (le : h ≤ H) {y : R.M.net.Candidates R.X}
    (watch : ∀ i, Watch (y i) (R.echo h (some i)) R.x) {t} (ht : 0 ≤ t) :
    t * (R.u*h - R.height / R.M.net.c) ≤
      pairing (R.M.net.send y ⊗ₑ C.topFc _ H) (C.cool t) := by
  let z : R.M.net.Candidates C.F.lab := fun i => C.topFc _ H

  have send : R.M.net.send z = C.topFc _ H := by
    simpa only [Bank.shade_const,Em.state_c] using!
      mix.shade C.F (reg_const H)
  rw [← send,← mix.tensor]
  apply mix.beam_test _ _ _ _ (C.disk.height R.ab C.wide) _ _ ht
  intro i s hs
  exact C.sun_pair (i := some i) hh hs (C.read_top (i := some i) (x := y i) hh le (watch i))

end Chamber
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
