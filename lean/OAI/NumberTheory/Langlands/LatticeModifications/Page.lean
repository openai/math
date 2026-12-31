module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Caloric
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Wage and damage geometry

Fix the task, bid, aperture, narrowness and satellite height (a Page).
Wavelength assays cover the increased height targets with the
single damage allowance. The factor two to the dimension comes
from crossing a nearby point on the ray.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Cuisine Quest Iris Lander Author Clearance Stamen
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}

lemma Mandate.Site.Good.pays {P : Mandate.Site l y} (g : P.Good) {x z : Qty}
    (hz : 0 ≤ z) (h : z ≤ x + x) :
    Plate.volume P.t P.X z ≤ 2^S.clock.totalDim * Plate.volume P.t P.X x := by
  let f (x : Qty) : S.clock.Jump → ℝ := P.polar P.X (fun i => x i)
  have fm {x y} (h : x ≤ y) : S.clock.span (f x) ≤ S.clock.span (f y) := by
    intro k
    simp only [f, P.polar_sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (h i))
      ((g.strict (P.left i.property) false).basic.span_pos k).le
  have f0 : f 0 = 0 := by
    unfold f
    simp
    exact map_zero _
  have nn := fm hz
  rw [f0,map_zero] at nn
  have dbl : (2:ℝ) • f x = f (x+x) := by
    rw [two_smul]
    unfold f
    rw [← map_add]
    exact congrArg _ (by ext; simp)
  simp only [Plate.volume,Schedule.paint,ClockData.bleed_tint]
  change S.clock.lenRR 0 (f z) ≤ 2^_ * S.clock.lenRR 0 (f x)
  rw [← ClockData.lenRR_smul,dbl,ClockData.lenRR_real,ClockData.lenRR_real]
  refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ =>
    div_nonneg (pow_nonneg (nn i) _) (Nat.cast_nonneg _)) (fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (nn i) (fm h i) _) (Nat.cast_nonneg _)))
    (S.clock.vol_pos _).le

namespace Persona

variable
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    {I : Type} {U : UFrame I} {b : Album x U}

structure Page (a : Persona b y) (d : Dealer S) (D : Domain S.clock)
    (o : Thermo a.twin) (bid : Bid) (τ : Mountain.Task (Worth.Mask S)) (δ : ℝ) (v : ℚ) :
    Prop where
  weather : a.Weathered D o
  deal : Contract d p D bid
  ok : τ.Priced S
  label : τ.label = 0
  narrow : Hill.Narrow δ τ.mask
  small : δ ∈ Set.Ioc (0:ℝ) 1
  high : o.High τ v
  asks : bid.k * τ.a ≤ v

namespace Page

variable {a : Persona b y}

def Target (o : Thermo a.twin) (q : Qty) : Prop :=
  ∃ s w z, Stamen.Tube (|s|+1) w (a.twin.fx.extend o.X.ray) ∧ o.card.height s ≤ z ∧ q = w + o.X.width z

omit [GenericKit] in
private lemma whitens {G : Face} {w q} (hw : G.White w) (hq : G.supports q) (h : w ≤ q) :
    G.White q where
  supports := hq
  nonneg := hw.nonneg.trans h
  positive i m := by
    obtain ⟨j,hj⟩ := hw.positive i m
    exact ⟨j,hj.trans_le (h _)⟩

variable {d : Dealer S} {D : Domain S.clock} {o : Thermo a.twin} {bid : Bid}
  {τ : Mountain.Task (Worth.Mask S)} {δ : ℝ} {v : ℚ} (t : a.Page d D o bid τ δ v)
include t

lemma right :
    a.site.Y.White (o.Y.width v) ∧ o.threshold τ.a < o.Y.width v o.Y.hub := by
  simpa only [t.label,sub_zero] using t.weather.ready.high t.ok.1.1 t.high

lemma call : CallSign a.site d bid (a.twin.fx.extend o.X.ray) (a.twin.fy.extend o.Y.ray)
    (a.site.t.sched.paint a.site.X (a.layout o).wx) := by
  refine ⟨?_,?_,congrArg _ ?_,(congrArg _ ?_).trans t.weather.sunny.pigment.symm,
    t.deal.good,t.deal.wins t.weather.playing.good _ t.weather.sunny⟩
  · simpa [Beam.width] using t.weather.ready.x.white one_pos
  · simpa [Beam.width] using t.weather.ready.y.white one_pos
  · ext i
    rw [Face.extend_apply,dite_eq_left i.property]
  · ext i
    rw [Face.extend_apply,dite_eq_left i.property]

lemma hot {q} (h : o.X.width o.card.C ≤ q) :
    o.threshold τ.a < q o.X.hub := by
  refine lt_of_lt_of_le ?_ (h _)
  rw [Beam.width_val]
  exact (mul_le_of_le_one_right t.weather.ready.g.le t.ok.1.2).trans_lt
    (t.weather.ordered.wide_rat (t.weather.sunny.red.left.base _))

lemma crust {q} (hq : Target o q) :
    a.site.X.White q ∧ o.X.width o.card.C ≤ q ∧
      ∃ z : ℚ, o.card.C ≤ z ∧ a.site.X.White (o.X.width z - q) ∧ o.X.width z ≤ q + q := by
  obtain ⟨s,w,n,tube,h,rfl⟩ := hq
  unfold TariffCard.height TariffCard.bar at h
  have c := t.weather.ordered.C_large
  have l : o.X.width o.card.C ≤ w + o.X.width n :=
    (t.weather.ready.x.mono (show o.card.C ≤ n - (|s|+1) by linarith [abs_nonneg s])).trans
      (tube.starts t.call.left.nonneg _)
  have pos : 3*(|s|+1) < n := by linarith [abs_nonneg s]
  obtain ⟨z,hz,l',r⟩ := tube.sandwich t.call.left.nonneg (by positivity) pos
  let b := (n - 3*(|s|+1))/2
  have le : o.X.width b ≤ o.X.width z - (w + o.X.width n) :=
    le_sub_iff_add_le'.mpr r
  have bw := t.weather.ready.x.white (show 0 < b by unfold b; linarith)
  have supp : a.site.X.supports (w + o.X.width n) := by
    intro i hi
    apply le_antisymm
    · rw [← o.X.supports z i hi]
      exact sub_nonneg.mp ((bw.nonneg i).trans (le i))
    · rw [← o.X.supports o.card.C i hi]
      exact l i
  refine ⟨whitens (t.weather.ready.x.white t.weather.ready.C) supp l, l,
    z, by linarith [abs_nonneg s], whitens bw ?_ le, ?_⟩
  · intro i hi
    rw [Pi.sub_apply,o.X.supports z i hi,supp i hi,sub_zero]
  · rw [show o.X.width z = o.X.width (z/2) + o.X.width (z/2) by rw [← Beam.width_add,add_halves]]
    exact add_le_add l' l'

lemma graft : a.site.X.Graft a.site.Y a.site.F := by
  refine ⟨?_,rfl⟩
  have g := t.weather.playing.good
  simp [g.left,g.right,g.sane.diff]

lemma snow {q} (h : a.site.X.White q) (l : o.X.width o.card.C ≤ q) :
    Snow a.site τ.a (q + o.Y.width v) := by
  refine snow_of_clear t.weather.playing.good t.weather.clear t.ok.1.1
    (t.graft.white_add h t.right.1) ?_ ?_
  · have m := (t.hot l).le.trans (le_add_of_nonneg_right (t.right.1.nonneg o.X.hub))
    rw [t.weather.i] at m
    exact_mod_cast m
  · have m := t.right.2.le.trans (le_add_of_nonneg_left (h.nonneg o.Y.hub))
    rw [t.weather.j] at m
    exact_mod_cast m

lemma rim {q} (hq : Target o q) :
    Snow a.site τ.a (q + o.Y.width v) ∧
    Rim a.site.X (a.twin.fx.extend o.X.ray) (o.Y.width v) (Snow a.site τ.a)
      (Plate.volume a.site.t a.site.X) (bid.damage δ) (2 ^ o.d * bid.damage δ) q := by
  obtain ⟨w,l,z,h,gap,dbl⟩ := t.crust hq
  have p := t.weather.ready.C.trans_le h
  have wz := t.weather.ready.x.white p
  refine ⟨t.snow w l,z,p,gap,t.snow wz (t.weather.ready.x.mono h),?_⟩
  rw [t.weather.degree,mul_comm _ (bid.damage δ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.weather.playing.good.pays wz.nonneg dbl)
    (mul_nonneg t.deal.good.c_pos.le (Real.rpow_nonneg t.small.1.le _))

end Page
end Persona
end OAI.NumberTheory.Langlands.LatticeModifications
