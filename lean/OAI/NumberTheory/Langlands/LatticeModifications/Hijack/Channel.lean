module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.CubeChart.Cube
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# One broadcast channel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates FieldSetup FieldSetup.Scope Real Filter _root_.Topology Pin Traj Compression
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}
variable {τ T : S.clock.Color} {V : S.clock.Panel → ℝ} {α ε δ : ℝ}
variable {g₀ D C : ℝ}
variable {K : LabelKit} {A : RateAtlas K} {G : EN.Geo K} {Q : Choir A G p}
    {m : Micro} {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups}
variable {i : S.clock.Osc} {u : ℝ} {y : q.Site s}

open scoped Matrix.Norms.Operator

/-- Jitter margin. -/
def Buffered (S : FieldSetup F) (m : Micro) : Prop :=
  ∀ g ∈ S.chart.cube (4*m.paintSide), ∀ b,
    ‖(S.move b g).val - 1‖ ≤ m.ordinaryBlur / (m.bandwidth * m.M^500)

lemma buffered (ok : S.OkLie) : ∀ᶠ m in comap Micro.M atTop, Buffered S m := by
  obtain ⟨B,hB,h⟩ := ok.bound
  have ht : Tendsto (fun m : Micro => 4*m.paintSide) (comap Micro.M atTop) (𝓝 0) := by
    have hg : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
      tendsto_log_atTop.comp tendsto_comap
    simpa [Micro.paintSide] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_rpow_atTop (show (0:ℝ)<6.09 by norm_num)).comp hg)).const_mul 4
  have local_chart := ok.chart_ok.toLocal
  filter_upwards [ht.eventually (local_chart.near_cube h),ht.eventually local_chart.bound,
    brashM,tendsto_comap.eventually (eventually_ge_atTop B)] with m hh hb hm hB'
  intro g hg b
  cases b with
  | none =>
    apply ((hh g hg).trans (mul_le_mul_of_nonneg_left (hb g hg) hB.le)).trans
    have d : -(m.lg ^ 6) - log 2 < log m.ordinaryBlur := Speed.lt_log_dyad _
    growth unfold [Micro.paintSide,Micro.bandwidth] [hm,d,hB,hB',m.ordinaryBlur_pos]
  | some _ =>
    simpa [FieldSetup.move] using
      (show 0 ≤ m.ordinaryBlur / (m.bandwidth * m.M^500) by positivity)

abbrev baseline (S : FieldSetup F) (τ V) (u : ℝ) (i : S.clock.Osc) :=
  u * tempo S τ V i.1

abbrev duration (S : FieldSetup F) (τ V) (u α : ℝ) (i : S.clock.Osc) :=
  hold α * baseline S τ V u i

abbrev ceiling (S : FieldSetup F) (τ) (ε α : ℝ) (i : S.clock.Osc) :=
  α / (walk S τ i * (1-ε))

variable (season : Season q.shape p s τ V g₀ D C ε α δ T)
  {j : ℝ} (hj : j ∈ Set.Icc (-δ) δ)
  (hu : 0 < u)
  (hy : y.string = X.center.string s)

local notation "v" => S.clock.spreadAxes V
local notation "U" => baseline S τ V u i
local notation "h" => duration S τ V u α i
local notation "top" => ceiling S τ ε α i
local notation "J" => request S.clock T (u • v) (U*g₀) i j α
local notation "r" => tempo S τ V

private def peg (X : q.Loupe (fun _ => s)) (y : q.Site s) :=
  { X with center := { X.center with label := y.label } }

local notation "focal" => play (Quake.Loupe.center (peg X y)) s T (Sigma.fst i) j

include season
private lemma rpos : 0 < r i.1 := tempo_pos i.1 (season.speed _)

include hu in
private lemma upos : 0 < U := mul_pos hu (rpos season)

include hu in
private lemma steno (hm : BrashM m) : Steno m U h α (chill α) := by
  have tiny := season.tiny
  have hh := season.αpos
  refine ⟨upos season hu,⟨?_,?_⟩,⟨hh,by linarith⟩,season.ratio,hm⟩
  · exact le_mul_of_one_le_left (upos season hu).le (by unfold hold; linarith)
  · exact mul_le_mul_of_nonneg_right (by unfold hold; linarith) (upos season hu).le

omit season in
private lemma lo : (J).lo = launch S T j i.1 :=
  (show exp (_ + -j) = _ from exp_add _ _).symm

include hj in
private lemma width : (J).width ∈ Set.Icc 0 top := by
  rw [request_width]
  have pos : 0 < walk S τ i * (1-ε) :=
    mul_pos (S.clock.speed_pos ..) (sub_pos.mpr season.εlt)
  have save : (J).lo * (walk S τ i * (1-ε)) < 1 := by
    rw [lo]; exact (season.windy _ hj i.1).saving
  constructor
  · exact mul_nonneg request_lo_pos.le season.αpos.le
  · rw [ceiling,le_div_iff₀ pos,mul_right_comm]
    exact mul_le_of_le_one_left season.αpos.le save.le

include hu hj
private def trip (shelf : (focal).Bounded (exp (m.lg^2))) :
    FieldTrip (peg X y) D g₀ m U where
  z := u • v
  color := T
  j := j
  i := i
  band := J
  pos := upos season hu
  cone := by
    refine ⟨0,⟨le_rfl,.inl season.ordinary⟩,?_⟩
    rw [mul_zero,zero_add,baseline,mul_assoc]
    exact (season.drop _).smul hu
  norm := season.norm
  ord := season.ordered
  recut := hj.2.trans ((season.width.2.trans season.εlt).le)
  op := request_open season.αpos
    (add_pos (mul_pos hu (season.speed i.1)) (mul_pos (upos season hu) season.pos))
  short := by
    have : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
    rw [request_hi]
    exact mul_le_mul_of_nonneg_left (by linarith [season.tiny]) request_lo_pos.le
  slot := request_slot (season.windy _ hj i.1).slot.le
  depth := rfl
  shelf := shelf


private def uncolor (x : q.Pair) (y : q.Site s) := { x with label := y.label }

private lemma trial (shelf : (focal).Bounded (exp (m.lg^2)))
    {x d} (hx : Customer X y m v u δ x d) {z} (hz : z ∈ Set.Icc (1-α) (1+α)) :
    Case (trip season hj hu shelf) (z*h) (chill α*(z*h)) d (uncolor x y) := by
  have tiny := season.tiny
  have one := season.αpos
  have cp : 0 < chill α := by unfold chill; linarith
  have zp : 0 < z := by linarith [hz.1]
  have hp : 0 < hold α := by unfold hold; linarith
  have pos := upos (i := i) season hu
  have hp' : 0 < h := mul_pos hp pos
  refine ⟨rfl,hx.shell,hx.exact,hx.pitched,hx.depth.1,
    mul_pos cp (mul_pos zp hp'),?_,?_,?_,?_⟩
  · refine ⟨u • V,fun a => mul_pos hu (season.speed a),hx.depth.1,?_⟩
    intro a ha
    have f := (season.windy _ hj a).chillable.le
    rw [season.uniform a i.1 ha] at f
    change chill α*(z*h) * exp j * S.clock.speed T a ≤ u * V a
    have := S.clock.speed_pos T a
    refine le_trans (b := chill α*((1+α)*h) * exp j * S.clock.speed T a)
      (by gcongr; exact hz.2) ?_
    unfold duration baseline
    linear_combination u * f
  · unfold duration
    rw [← mul_assoc,mul_comm U]
    apply mul_le_mul_of_nonneg_right _ pos.le
    exact (mul_le_mul (by linarith [hz.2] : z ≤ 2)
      (by unfold hold; linarith : hold α ≤ 2) hp.le (by norm_num)).trans (by norm_num)
  · change z*h ≤ (J).cap
    rw [Pin.cap,lo,request_depth]
    apply le_trans (mul_le_mul_of_nonneg_right hz.2 hp'.le)
    change _ ≤ _ * (u * V i.1 + _)
    unfold duration baseline
    linear_combination u * (season.windy _ hj i.1).high.le
  · have hi : 0 < (J).hi := (trip season hj hu shelf).op.hi_pos
    change (J).hi * d i ≤ _
    have di : d i ≤ u * V i.1 + u*δ := hx.depth.2 i
    refine le_trans (mul_le_mul_of_nonneg_left di hi.le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz.1 hp'.le)
    rw [request_hi,lo]
    unfold duration baseline
    linear_combination u * (season.windy _ hj i.1).low.le

variable [HaveKinematics]

omit season hu hj in
private lemma tinted {x : q.Pair} {d} (hx : Customer X y m v u δ x d)
    (hb : Buffered S m) :
    Views m m.ordinaryBlur (play x s T i.1 j) (play (uncolor x y) s T i.1 j) := by
  obtain ⟨g,hg,lab⟩ := hx.offset
  let a := (uncolor x y).site s
  have e : x.site s = a.offset g := congrArg₂ Quake.Site.mk rfl lab
  have k := (l.kinematics.offset a g (S.dial T none) (S.clock.reads i.1) j).symm
  rw [← e,inv_inv] at k
  exact ⟨_,k,hb g hg _⟩

abbrev path (T : S.clock.Color) (ν : S.clock.Variant) (b : S.clock.Summand) (j : ℝ)
    (x : q.Site s) :=
  x.path (S.dial T ν) b j

include hy
theorem channel [OfferAPI p]
    (hm : BrashM m) (hb : Buffered S m) (hg : FieldGood l D g₀ C m)
    {ν : S.clock.Variant} {b : S.clock.Summand} (hν : ν = none)
    (hr : b = S.clock.reads i.1)
    (shelf : (path T ν b j y).Bounded (exp (m.lg^2)))
    {N : Lab finiteKit} {z : Msg (S.Idx b) Unit N}
    (port : Q.Port m m.ordinaryBlur z)
    (W : PosReal) {M : ℝ} (hM : workerClock m * W = M)
    (hyfine : Fine m (path T ν b j y)) :
    let sing := fun x => (Q.sing m z (path T ν b j x)).take W
    let E := M * z.disp (G.pull (A 1)) 1
    ∃ (L : Sound G (A W N)), ∃ s₀ ∈ Set.Icc 0 top,
      L.Right m (sing y) E h (chill α) α M C (M/m.M) ∧
      ∀ {x d}, Customer X y m v u δ x d →
        Fine m (path T ν b j (x.site s)) →
        L.Asks m E h (chill α) α (M/m.M) (sing (x.site s)) (M*(s₀*d i)) := by
  subst ν b
  have eq : focal = path T none (S.clock.reads i.1) j y :=
    congrArg (path T none (S.clock.reads i.1) j) (congrArg₂ Quake.Site.mk hy.symm rfl)
  have bound := eq.symm ▸ shelf
  obtain ⟨P,hits⟩ := hg (trip season hj hu bound)
  have wide : (J).hi * α ≤ (1+α) * (J).width := by
    rw [request_hi,request_width]
    exact le_of_eq (by ring)
  obtain ⟨L,right,asks⟩ := (steno season hu hm).tape P wide port W hM
  refine ⟨L,_,width (u := u) season hj,right hyfine ?_,?_⟩
  · change Views _ _ _ focal
    rw [eq]
    exact ⟨1,.refl _,by simp; positivity⟩
  · intro x d hx hfine
    exact asks hfine (tinted hx hb) (fun _ hz => hits (trial season hj hu bound hx hz))

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
