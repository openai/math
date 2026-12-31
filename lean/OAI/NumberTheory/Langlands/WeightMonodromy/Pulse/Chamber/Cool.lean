module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Minimize
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bath
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic

/-!
# Exact sensor ray at zoom

Pass the original-place reading to zoom:
* For short width, use prism identification and reduction of ordinary
  windows.
* For broad width (integer number of periods), the fitting box is
  simply an anchor, both at tiny temperatures and in zoom, by length
  and the order-one width formula.

At zoom that reading determines the ray by norm minimality. It is
exactly the echo emitter, on the fresh register at the difference
digit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT _root_.NumberField ArithmeticIntersections Tensor Real Filter Lab

variable {R : Request}

namespace Chamber

open ArithmeticGeometry.Langlands

variable (C : Chamber R)

private lemma zoom_t (H : ℝ) (hH : 0 ≤ H) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ n in atTop, Zoom.t n * H ∈ Set.Icc (0:ℝ) v := by
  filter_upwards [eventually_ge_atTop ⌈H/v⌉₊] with n hn
  refine ⟨mul_nonneg (Zoom.t_pos _).le hH, ?_⟩
  have h : H/v ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [Zoom.t, inv_mul_le_iff₀ (by positivity)]
  exact (div_le_iff₀ hv).mp (h.trans (by linarith))

variable [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] [R.M.Energy]
  {H : ℝ}

private lemma zoom_step (hH : 0 ≤ H) (n) :
    Watch (interp 0 (C.sun none H) (Zoom.t n)) (R.lEcho none (Zoom.t n * H)) C.ψ := by
  have r : Zoom.t n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Zoom.t_pos _).le, inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg (α := ℝ))])⟩
  rw [sun,ray,RayGear.sun_contract _ _ hH r]
  exact C.watch_sun none (mul_nonneg r.1 hH)

private lemma zoom_low (hH : 0 ≤ H) : LowAll (C.cool H) 0 := by
  intro A f
  apply RayGear.zoom_emit R.M.Z (x := C.sun none H) (RayGear.zoom_anchor _ _ 0)
  filter_upwards with n
  rw [mul_zero]
  exact (C.zoom_step hH n).low A f

omit [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] in
private lemma plate_smul (hH : 0 ≤ H) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t • Slots.plate (Set.Ico a b) Set.univ H =
      Slots.plate (Set.Ico a b) Set.univ (t*H) := by
  rw [← plate_disk _ _ hH, ← plate_disk _ _ (mul_nonneg ht hH), smul_smul]

set_option backward.isDefEq.respectTransparency.types false in
private lemma short_cool (hH : 0 ≤ H) (sh : R.u ≤ log (R.M.a.p:ℕ)) :
    (R.zEcho H).Reads (C.cool H) C.ψ := by
  let τ := (R.σ none).comp R.g.toRingHom
  let A := Sample.ofField τ 1
  let r := (Sample.refract τ 1).toAddMonoidHom
  have embed (x) : A.embed (r x) = MT.Ball.proj _ _ (integerMap τ x) := rfl
  have base := R.M.law_base.prism R.K (R.σ none)
  have zoom := R.M.law_zoom.prism R.K (R.σ none)

  let s := Slots.plate (Set.Ico R.a R.b) Set.univ H
  have fit : OFit .zoom A s := Slots.oFit_plate _ MeasurableSet.univ sh (by simp)
  have rep := (OpticAPI.zoom R.M.ca (R.M.D.rated ..) R.M.Z).plain A Nat.zero_lt_one fit
  have eq := zoom.box_one A r R.g embed sh MeasurableSet.univ (h := H) (by simp)
  change R.zEcho H = _ at eq
  rw [eq,Echo.reads_test]
  intro _
  apply RayGear.zoom_emit R.M.Z (x := C.sun none H) rep
  have lp : 0 < log (R.M.a.p:ℕ) := log_pos (by exact_mod_cast R.M.a.p.2.one_lt)
  have pos : 0 < depthBudget R.M.a.p 1 * exp R.a := by unfold depthBudget; positivity
  filter_upwards [zoom_t H hH pos] with n hn
  dsimp only [s]
  rw [plate_smul hH R.a R.b (Zoom.t_pos _).le]
  obtain ⟨low,read⟩ := C.zoom_step hH n
  have eq := base.box_one A r R.g embed sh MeasurableSet.univ (fun _ => hn.2)
  change R.lEcho none (Zoom.t n*H) = _ at eq
  rw [eq,Echo.reads_test] at read
  exact read low

omit [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] [R.M.Energy] in
private lemma full {B : Bank} [Fine B] {k : ℕ} {P : Echo B.geo (𝓞 R.K)}
    (rat : R.K.d = 1) (width : R.u = k*R.M.net.web.L)
    (len : P.len = R.u*H) (bound : P.Bound H)
    (fit : P.Fits (redAdd R.K R.M.a.p k)) :
    P = Echo.tap B.geo (redAdd R.K R.M.a.p k) H := by
  apply Echo.eq_of_le_len (fit.le_tap bound)
  have rep := Echo.rep_tap (G := B.geo) (p := redAdd R.K R.M.a.p k)
    (red_surj _ _ _) bound.1
  rw [len,← rep.details.lon_eq,Em.state_c,lon_anchor,Bank.physical]
  have card := word_card R.K R.M.a.p k
  rw [rat,pow_one] at card
  change Nat.card (word R.K R.M.a.p k).lab = _ at card
  rw [card,Nat.cast_pow,log_pow,width]
  exact (mul_comm _ _).le

private lemma wide_cool (hH : 0 ≤ H) (rat : R.K.d = 1) {k : ℕ}
    (width : R.u = k*R.M.net.web.L) :
    (R.zEcho H).Reads (C.cool H) C.ψ := by
  have len : R.J.span ≤ k * log (R.M.a.p:ℕ) := by
    exact R.span.le.trans width.le
  have zoom := R.M.law_zoom.fitsAll R.K (R.σ none) rfl Set.univ 1 H len
  have w' : R.u = ((k*1 : ℕ):ℝ)*R.M.net.web.L := by simpa using width
  erw [full (B := R.M.net.web.B none) (P := R.zEcho H) rat w' (R.len R.zGeo hH)
      (R.bound R.zGeo hH) zoom, Echo.reads_tap]
  intro _
  apply RayGear.zoom_emit R.M.Z (x := C.sun none H) (RayGear.zoom_anchor _ _ H)
  have pos : 0 < log (R.M.a.p:ℕ)*exp R.J.left :=
    mul_pos (log_pos (by exact_mod_cast R.M.a.p.2.one_lt)) (exp_pos _)
  filter_upwards [zoom_t H hH pos] with n hn
  obtain ⟨low,read⟩ := C.zoom_step hH n
  have eq : R.lEcho none (Zoom.t n*H) = Echo.tap _
      (redAdd R.K R.M.a.p (k*1)) (Zoom.t n*H) :=
    full (B := R.M.localBank none) (P := R.lEcho none (Zoom.t n*H)) rat w'
      (R.len (R.geo none) hn.1) (R.bound (R.geo none) hn.1)
      ((R.geo none).box_fits_small Set.univ 1 len hn.2)
  rw [eq,Echo.reads_tap] at read
  exact read low

lemma watch_cool (hH : 0 ≤ H) :
    Watch (C.cool H) (R.zEcho H) C.ψ := by
  refine ⟨C.zoom_low hH,?_⟩
  rcases R.mode with sh|⟨rat,k,e⟩
  · exact C.short_cool hH (sh.trans (log_half _))
  · exact C.wide_cool hH rat e

abbrev twist : Gate C.Y C.Y := shear C.F ⟨C.pick,trivial⟩
abbrev twisted (t) := push C.twist (0 ⊗ₑ (C.target t).state)

omit [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] in
lemma target_sq (hH : 0 ≤ H) :
    dist (C.target H).state 0 ^ 2 = R.u*H^2 :=
  (C.zoom_rep H).details.sq_eq.trans (R.sq R.zGeo hH)

omit [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] in
lemma target_len (hH : 0 ≤ H) :
    lon (C.target H).state = R.u*H :=
  (C.zoom_rep H).details.lon_eq.trans (R.len R.zGeo hH)

omit [RayGear] [Gear] [Bose.FreshAPI] [OpticAPI] in
lemma target_high (hH : 0 ≤ H) : C.target H ≤ Em.c _ _ H :=
  ((C.zoom_rep H).details.bound_iff hH).mp (R.bound R.zGeo hH)

omit [RayGear] [Bose.FreshAPI] [OpticAPI] in
lemma target_low (t) : LowAll (C.target t).state 0 := fun A f =>
  Gear.post (A := C.F) (C := A) (x := (C.target t).state) (t := 0) (f := id) f (C.zoom_rep t).pos

omit [RayGear] [Bose.FreshAPI] [OpticAPI] in
private lemma twisted_watch :
    Watch (C.twisted H) (R.zEcho H) C.ψ := by
  have path : Flow (C.target H).state id (C.twisted H) (C.digit ∘ C.ψ) := by
    refine Flow.trans ?_ (Flow.gate _ C.twist _)
    have e : (C.digit ∘ C.ψ) ∘ C.twist = Prod.snd := by
      funext y
      rw [Function.comp_apply,Function.comp_apply,C.digit_diff,twist,shear_apply]
      exact add_sub_cancel_right _ _
    rw [e]
    exact Flow.right _ id low_origin

  have low := path.low (C.target_low _)
  exact ⟨low, ((C.zoom_rep H).reads_iff low).mpr (path.sees (Sees.self _))⟩

lemma identify (hH : 0 ≤ H) : C.cool H = C.twisted H := by
  have ht : 1/2 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have mid := Watch.mix R.zEcho
    (fun t _ _ h => R.zGeo.box_contracts _ _ _ _ h.1 h.2)
    hH hH ht (C.watch_cool hH) C.twisted_watch
  rw [show (1-1/2)*H+1/2*H = H by ring] at mid
  have cat := (C.zoom_min hH mid).trans (RayGear.cat _ _ ht _)
  have left := C.cool_sq hH
  have right : dist (C.twisted H) 0 ^ 2 = R.u * H^2 := by
    rw [twisted,dist_push_zero,dist_tens_zero_sq,C.target_sq hH]
    simp
  have close {a b d e : ℝ} (h : a = e) (i : b = e)
      (j : e ≤ (1-1/2)*a+1/2*b-1/2*(1-1/2)*d^2) : d = 0 := by nlinarith
  exact dist_eq_zero.mp (close left right cat)

end Chamber

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
