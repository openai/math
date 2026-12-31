module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Resound
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# The radio station for one price stencil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates FieldSetup FieldSetup.Scope Real Filter _root_.Topology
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

variable {t : Tuner} {b : Option g.Color} {Y : R.Film S.chassis p}

structure Forecast (S : FieldSetup F) (τ : S.clock.Color) (V : S.clock.Panel → ℝ)
    (ε α : ℝ) (m : Micro) : Prop where
  brash : BrashM m
  big : Big (rawCap m)
  duration (i : S.clock.Osc) {u} : 0 < u →
    Hijack.duration S τ V u α i ∈ Set.Icc (u/rawCap m) (rawCap m*u)
  pitch : rawCap m ^ (-0.05 : ℝ) ≤ α*ε
  disp : m.lg ^ 11 ≤ rawCap m
  error : rawCap m / m.M ≤ 1 / rawCap m ^ 100

local notation "v" => S.clock.spreadAxes V
local notation "h" => duration S τ V u α i
local notation "top" => ceiling S τ ε α i
local notation "ρ" => chill α
local notation "H" => k.raw t S.chassis
local notation "B" => rawCap m
local notation "M" => g.mass m b

lemma forecast (hv : ∀ i, 0 < V i) (he : 0 < ε) (ha : 0 < α) :
    ∀ᶠ m in comap Micro.M atTop, Forecast S τ V ε α m := by
  have ht : Tendsto rawCap (comap Micro.M atTop) atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_comap))
  have hh := eventually_all.mpr fun i =>
    let c := hold α * tempo S τ V i
    ht.eventually ((eventually_ge_atTop c⁻¹).and (eventually_ge_atTop c))
  have hp := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.05)).comp ht).eventually
      (ge_mem_nhds (mul_pos ha he))
  filter_upwards [hh,hp,ht.eventually big,brashM] with m hh hp hb hm
  refine ⟨hm,hb,?_,hp,?_,?_⟩
  · intro i u hu
    have pos := mul_pos (show 0 < hold α by unfold hold; positivity)
      (tempo_pos (τ := τ) i.1 (hv _))
    constructor
    · rw [div_le_iff₀ hb.pos]
      have hle := (inv_le_iff_one_le_mul₀ pos).mp (hh i.1).1
      unfold duration baseline
      linear_combination u * hle
    · unfold duration baseline
      linear_combination u * (hh i.1).2
  · growth unfold [rawCap] [hm]
  · have bound := Brash.hi ⟨by growth [hb],le_of_eq (show rawCap m = _ from rfl)⟩ hm
    growth [bound,hm,hb]

/-- Conditions for a radio broadcast. -/
structure Broadcast (Q : Choir A G p) (t : Tuner) (k : Hire w R)
    (g : R.Groups) (b : Option g.Color)
    (τ T : S.clock.Color) (V : S.clock.Panel → ℝ)
    (g₀ D C ε α δ u : ℝ) (X : q.Loupe (fun _ => s)) (i : S.clock.Osc)
    (Y : R.Film S.chassis p) (y : q.Site s) : Prop where
  outlook : Season q.shape p s τ V g₀ D C ε α δ T
  forecast : Forecast S τ V ε α m
  field : FieldGood l D g₀ C m
  buffer : Buffered S m
  dry : Q.DryTrades t S.chassis m
  pos : 0 < u
  mass : g.mass m b ∈ Set.Icc (1/rawCap m) (rawCap m)
  hires : ∀ j : g.Part b, HireSlot k j i δ
  mark : y.string = X.center.string s
  fine : Reel.Reasonable Y m.coarse
  channel : Broadcasting k g b T Y y
  shelf : ∀ j : g.Part b, (Y j.val).Bounded (exp (m.lg^2))

namespace Broadcast

variable (a : Broadcast Q t k g b τ T V g₀ D C ε α δ u X i Y y)

private abbrev weight (m : Micro) (j : g.Part b) := R.wt m j.val.1

private lemma rate (m : Micro) (j : g.Part b) :
    workerClock m * R.rate j.val.1 = weight m j := by
  unfold workerClock weight Reel.wt; ring

include a

private lemma port (j : g.Part b) :
    Q.Port m m.ordinaryBlur ((H).msg j.val) := by
  refine a.dry.port (some (w.worker (k.leaf j))) (k.row j) _ rfl ?_
  funext _
  have hf : (w.worker (k.leaf j)).2 = false := (a.hires j).finer
  simp [Chassis.blur,hf]

private lemma energy {Z} (hz : Reel.Reasonable Z m.coarse) :
    ((H).echo Q g Z b).energy m = (H).energy Q m g b := by
  simp only [Echo.energy,Band.echo,Band.note,RayBeam.pi,RayBeam.take,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←mul_assoc,rate]
  exact congrArg _ ((a.port j).variance (hz j.val).1 (hz j.val).2)

private lemma brew :
    Brew B u h ((H).energy Q m g b) (∑ j : g.Part b, weight m j / m.M) α ρ M C ε where
  toHum := a.outlook.toHum
  big := a.forecast.big
  hpos := (div_pos a.pos (rawCap_pos m)).trans_le (a.forecast.duration i a.pos).1
  duration := a.forecast.duration i a.pos
  cost := by
    rw [sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right a.mass.2 (by positivity))
    rw [Reel.Groups.mass,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((a.port j).disp.2.trans a.forecast.disp) (R.wt_pos m _).le
  error := by
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right a.mass.2 (by positivity)).trans a.forecast.error
  heavy := a.mass.1
  pitch := a.forecast.pitch

variable [HaveKinematics] [OfferAPI p]

private lemma row (j : g.Part b) :
    let E := weight m j * ((H).msg j.val).disp (G.pull (A 1)) 1
    let eta := weight m j / m.M
    ∃ L : Sound G ((H).letter A j), ∃ s₀ ∈ Set.Icc 0 top,
      L.Right m ((H).note Q j (Y j)) E h ρ α (weight m j) C eta ∧
      ∀ {Z}, Reel.Reasonable Z m.coarse →
        ∀ {x d}, Customer X y m v u δ x d → Broadcasting k g b T Z (x.site s) →
        L.Asks m E h ρ α eta ((H).note Q j (Z j)) (weight m j * (s₀*d i)) := by
  have hj := a.hires j
  have shelf := a.shelf j
  have fine := a.fine j
  rw [a.channel j] at shelf fine ⊢
  obtain ⟨L,s₀,hs,right,ask⟩ := Hijack.channel a.outlook hj.recut a.pos a.mark a.forecast.brash
    a.buffer a.field hj.variant hj.summand shelf (a.port j) _ (rate m j) fine
  refine ⟨L,s₀,hs,right,?_⟩
  intro Z hz x d hx hZ
  have fine' := hz j
  rw [hZ j] at fine' ⊢
  exact ask hx fine'

theorem onAir : OnAir t Q k g b τ T v u ε α δ X i Y y := by
  choose L s₀ hs right ask using a.row
  have brew := a.brew
  have good := Sound.right ((H).letters A g b) L right
  refine ⟨_,∑ j : g.Part b, weight m j * s₀ j,
    ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (R.wt_pos m _).le (hs j).1),?_⟩,
    fun _ single => good.fits brew (a.energy a.fine) single,
    ?_⟩
  · apply le_trans (b := M*top)
    · rw [Reel.Groups.mass,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hs j).2 (R.wt_pos m _).le
    · exact le_of_eq (by unfold ceiling; ring)
  · intro Z hz x d hx hZ
    refine good.sells brew (le_of_eq_of_le (a.energy hz) brew.cost) ?_
    rw [Finset.sum_mul]
    exact Sound.asks _ L (fun j => by rw [mul_assoc]; exact ask j hz hx hZ)

end Broadcast

theorem law [HaveKinematics] [OfferAPI p] [FieldAPI l] (ok : S.OkLie)
    (dry : ∀ᶠ m in comap Micro.M atTop, ∀ {K : LabelKit} {A : RateAtlas K} {G : EN.Geo K}
      {Q : Choir A G p}, Q.Valid → Q.DryTrades t S.chassis m) :
    Law l t := by
  intro shape ord side target htarget speeds hn hv e he
  obtain ⟨gap,locale'⟩ := locale ord hn hv
  obtain ⟨cost,hc,field⟩ := FieldAPI.good (l := l) (‖target‖+1) locale'.pos
  obtain ⟨width,hw,r,hr,U⟩ := season locale' htarget (lt_add_one _) hc.le he
  refine ⟨width,hw,r,hr,_,U,?_⟩
  filter_upwards [dry,field,forecast (τ := target) locale'.speed he.1 hw.1,buffered ok] with
    year dry' field' weather guard
  intro _ _ _ _ valid _ outlook _ shape_eq
  subst shape
  intro _ pos _ _ _ _ _ mass _ hires _ _ mark _ fine station shelf
  exact Broadcast.onAir ⟨outlook,weather,field',guard,dry' valid,pos,mass,hires,mark,fine,station,shelf⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
