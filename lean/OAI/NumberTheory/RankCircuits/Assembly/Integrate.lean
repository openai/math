module

public import OAI.NumberTheory.RankCircuits.Assembly.Tiles

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Window MeasureTheory

namespace Cell

variable (C : Cell) (S : Scene) (t : ℝ)

private theorem stitch (F : ℝ → ℝ) (f : Strip → ℝ → ℝ)
    (hc : ∀ q, Continuous (f q))
    (h : ∀ u, Set.EqOn (f (C.strip S t u)) F (C.strip S t u).band) :
    ∑ u, (∫ x in (C.strip S t u).band, f (C.strip S t u) x) =
      ∫ z in band, F (t+C.x+z) := by
  have hb : C.box t = ⋃ u, (C.strip S t u).band :=
    Set.ext fun _ => by
      rw [Set.mem_iUnion]
      exact ⟨C.strip_cover S t,fun ⟨_,h⟩ => C.strip_sub S t _ h⟩
  have he : ∫ z in band, F (t+C.x+z) = ∫ x in C.box t, F x := by
    rw [band,← intervalIntegral.integral_of_le width_pos.le,
      intervalIntegral.integral_comp_add_left,add_zero,
      intervalIntegral.integral_of_le (by cash [width_pos])]
    rfl
  rw [he,hb,integral_iUnion_fintype (s := fun u => (C.strip S t u).band) (fun _ => measurableSet_Ioc)]
  · exact Finset.sum_congr rfl fun u _ => setIntegral_congr_fun measurableSet_Ioc (h u)
  · exact fun u v hv => Set.disjoint_left.mpr fun _ hu h => hv (C.strip_sep _ _ _ _ hu h)
  · exact fun u => (hc _).integrableOn_Ioc.congr_fun (h u) measurableSet_Ioc

private theorem mass_mean (P : Palette) (a : Style) :
    ∫ x in band, P.f (P.atStyle x a).1 = width := by
  let f (x) := P.f (P.atStyle x a).1
  have hm : Measurable f := by unfold f; fun_prop
  have hi (b c) : IntervalIntegrable f volume b c := by
    rw [intervalIntegrable_iff, Set.uIoc]
    exact intable_c hm.aestronglyMeasurable 2 (fun x => by
      unfold f; rw [abs_of_pos (P.f_pos _)]; exact P.f_le _)
  have h : Function.Periodic f P.period := by
    intro x
    dsimp [f,Palette.atStyle,Palette.wrap]
    rw [add_right_comm,toIocMod_add_right]
  have h₁ : ∫ x, f x ∂P.unif = 1 := by
    simpa [f,Palette.atStyle,add_comm a.1,P.int_f] using P.int_rotate a.1 P.f
  rw [P.int_unif] at h₁
  have h₂ : ∫ x in (0:ℝ)..P.period, f x = P.period := by cash [P.period_pos]
  have h₃ := h.intervalIntegral_add_zsmul_eq (P.n : ℤ) 0 hi
  simpa [band,zsmul_eq_mul,h₂,Tile.nper,intervalIntegral.integral_of_le width_pos.le] using h₃

theorem mass :
    ∑ u, (C.strip S t u).mass = C.m * width := by
  unfold Strip.mass
  rw [stitch _ _ _ (fun x => C.m * S.P.f (S.P.atStyle (x-(t+C.x)) C.a).1) Strip.f]
  · simp [integral_const_mul,mass_mean]
  · intro; unfold Strip.f; fun_prop
  · exact fun _ _ hx => (C.profiles _ _ _ hx).1

/-- Unit cell moment profile (no weight or position exponential). -/
def factor (h : ℝ) := S.P.moment S.X C.a (fun z => exp (h*z))

def moment (h : ℝ) := C.m * exp (h*C.x) * C.factor S h

theorem moment_total (h : ℝ) :
    ∑ u, (C.strip S t u).moment h = exp (h*t) * C.moment S h := by
  unfold Strip.moment
  rw [C.stitch S t
    (fun x => C.m * S.P.fb S.X (S.P.atStyle (x-(t+C.x)) C.a) * exp (h*x))
    (fun q x => q.f x * q.bankAt x * exp (h*x))]
  · rw [moment,factor, Palette.moment,← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z _
    dsimp
    rw [add_sub_cancel_left,mul_add,mul_add,exp_add,exp_add]
    cash
  · intro; unfold Strip.f Strip.bankAt; fun_prop
  · intro u x hx
    obtain ⟨hf,hb,_⟩ := C.profiles S t u hx
    dsimp
    rw [hf,hb,Palette.fb]
    cash

theorem factor_nonneg (h : ℝ) : 0 ≤ C.factor S h :=
  integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (Palette.f_pos _ _).le (Palette.b_nonneg ..)) (exp_pos _).le

theorem factor_le {h : ℝ} (hh : h ≤ 1) : C.factor S h ≤ bank S.X := by
  have hp := bank_nonneg S.X
  rw [factor,Palette.moment,band]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const
    (C:=8 * bank S.X) measure_Ioc_lt_top ?_)
  · rw [Real.volume_real_Ioc_of_le width_pos.le]
    cash unfold [width]
  · rintro z ⟨hz,hz'⟩
    generalize S.P.atStyle z C.a = a
    have he : exp (h*z) ≤ 2 := exp_two (by cash)
    cash [S.P.f_le a.1, S.P.f_pos a.1, S.P.abs_b S.X a,
      exp_pos (h*z), S.P.f a.1 * S.P.b S.X a - 4*bank S.X,
      S.P.b_nonneg S.X a] unfold [Palette.fb]

theorem echo_left (e : Return) :
    (C.echo e).moment S (-1/2) = C.moment S (-1/2) := by
  simp only [moment,factor,echo]
  rw [mul_assoc C.m, ← exp_add,
      show -e.gap/2 + -1/2*(C.x-e.gap) = -1/2*C.x by cash]

theorem echo_right (e : Return) :
    (C.echo e).moment S (1/2) = exp (-e.gap) * C.moment S (1/2) := by
  simp only [moment,factor,echo]
  rw [mul_assoc C.m,← exp_add,
      show -e.gap/2 + 1/2*(C.x-e.gap) = -e.gap + 1/2*C.x by cash, exp_add]
  cash

theorem charge (D : Cell) :
    C.m * D.m * S.P.charge S.X (D.x-C.x) (C.a,D.a) =
      C.moment S (-1/2) * D.moment S (1/2) + D.moment S (-1/2) * C.moment S (1/2) := by
  simp only [Palette.charge,moment,factor]
  rw [show (D.x-C.x)/2 = -1/2*C.x+1/2*D.x by cash,
      show -(D.x-C.x)/2 = -1/2*D.x+1/2*C.x by cash, exp_add,exp_add,
      show (fun z => exp (-z/2)) = (fun z => exp (-1/2*z)) by ext; congr 1; cash,
      show (fun z => exp (z/2)) = (fun z => exp (1/2*z)) by ext; congr 1; cash]
  ring

variable (D : Cell)

theorem mem_stripe (q : PPIdx) (x : ℝ) :
    x ∈ stripe C.x D.x q t ↔ x ∈ C.box t ∧ x+shift q ∈ D.box t := by
  simp only [stripe,box,Set.mem_Ioc]
  constructor
  · intro h
    exact ⟨⟨by cash,by cash⟩,by cash,by cash⟩
  · intro h; exact ⟨by cash,by cash⟩

variable (d : Recipe) (hd : d.η = jitter S.X)
  {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks A θ) (χ : Color)
include hd

theorem reward (q : PPIdx) (hq : q.1 ∈ A) :
    ∑ uv : C.Tiles S × D.Tiles S,
      (C.strip S t uv.1).reward (D.strip S t uv.2) d R χ q =
    C.m * D.m *
      (Window.weight q * S.P.reward S.X R χ q C.x D.x (C.σ*D.σ) t (C.a,D.a)) := by
  let h := C.σ * D.σ * hue χ q
  let F (z : RailPoint) :=
    S.P.payoff S.X h
      (S.P.atStyle (z.1-(t+C.x)) C.a, S.P.atStyle (z.1+shift q-(t+D.x)) D.a)
      z.2.1 (rot (ppAngle θ q) z.2).1
  let b := stripe C.x D.x q t
  let M (uv : C.Tiles S × D.Tiles S) : Set RailPoint :=
    Prod.fst ⁻¹' (C.strip S t uv.1).meet (D.strip S t uv.2) q
  have hb (uv) : M uv ⊆ Prod.fst ⁻¹' b :=
    fun _ ⟨hl,hr⟩ => (mem_stripe ..).mpr ⟨C.strip_sub _ _ _ hl,D.strip_sub _ _ _ hr⟩
  have cover : Prod.fst ⁻¹' b = ⋃ uv, M uv := Set.ext fun z => by
    rw [Set.mem_iUnion]
    refine ⟨fun hz => ?_,fun ⟨_,h⟩ => hb _ h⟩
    obtain ⟨hl,hr⟩ := (mem_stripe ..).mp hz
    obtain ⟨u,hu⟩ := C.strip_cover S t hl
    obtain ⟨v,hv⟩ := D.strip_cover S t hr
    exact ⟨(u,v),hu,hv⟩
  have hm (uv) : MeasurableSet (M uv) :=
    (measurableSet_Ioc.inter
      (measurableSet_Ioc.preimage (measurable_id.add_const _))).preimage measurable_fst
  have sep : Pairwise (Function.onFun Disjoint M) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨hi,hi'⟩ ⟨hj,hj'⟩
    exact hij (Prod.ext (C.strip_sep _ _ _ _ hi hj) (D.strip_sep _ _ _ _ hi' hj'))
  have hint : IntegrableOn F (Prod.fst ⁻¹' b) (R.rail q.1 hq).μ := by
    obtain ⟨B,hB⟩ := S.P.payoff_bdd S.X h
    change Integrable F ((R.rail q.1 hq).strip b)
    have : IsFiniteMeasure ((R.rail q.1 hq).strip b) := by unfold b stripe; infer_instance
    exact intable_c (Measurable.aestronglyMeasurable (by unfold F; fun_prop)) B (fun _ => hB ..)
  unfold Strip.reward
  rw [← Finset.mul_sum, mul_left_comm (C.m * D.m), Palette.reward, Tracks.strip, dite_eq_left hq]
  apply congrArg (Window.weight q * ·)
  change _ = _ * ∫ z in Prod.fst ⁻¹' b, F z ∂(R.rail q.1 hq).μ
  rw [cover,integral_iUnion_fintype hm sep (fun i => hint.mono_set (hb i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro uv _
  rw [Tracks.strip,dite_eq_left hq,Rail.strip,← integral_const_mul]
  apply setIntegral_congr_fun (hm uv)
  rintro z ⟨hl,hr⟩
  obtain ⟨lf,lb,lc⟩ := C.profiles S t _ hl
  obtain ⟨rf,rb,rc⟩ := D.profiles S t _ hr
  simp only [F, Strip.pay,Palette.payoff,Palette.ff,lf,lb,lc,rf,rb,rc,hd,jitWeight]
  rw [show (C.strip S t uv.1).σ * (D.strip S t uv.2).σ * hue χ q = h from rfl,
      ← mul_assoc (C.m * D.m)]
  congr 1
  cash
