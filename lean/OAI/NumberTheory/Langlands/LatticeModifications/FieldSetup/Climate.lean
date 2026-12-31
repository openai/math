module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Drip
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Slice.Eat
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Harness
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Preparing annual conditions

Before scheduling, establish for each tray

* bounded brush ratios;
* trajectory envelope at plates;
* fog for tasting;
* lit film transfer.

This is combined with the annual engine service.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Analysis.Langlands

open Rates Engine Marks Pie Real Digit Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {p : Nat.Primes} {l : S.Scope p}
    {G : Garland a ss ι} {M : Marks a}

namespace Tray

structure Cooled (r : Tray G M) (l : S.Scope p) (F₀ : S.Metar)
    (v : PieSeason) (g : Offset S.n F) : Prop where
  faint : Hues.Faint (pot v.s 0.005) (r.colors g)
  safe {u} (hu : u ∈ Set.Ioc 0 v.u0)
    {X : G.Plates l} (hx : Garland.Mild X F₀ v.s u)
    (hg : r.Aligned X g) :
    Envelope v.R (depth v.s u) (pot v.s 0.040) (r.colors g) (r.inputs X)
  fog {u} (hu : u ∈ Set.Ioc 0 v.u0)
    {X : G.Plates l} (hx : Garland.Mild X F₀ v.s u) :
    Pan.Slice.Fog r.pan (r.output X) (cap v.s ^ 3 * u)

variable (r : Tray G M)


open Coil

private lemma limit (x : ℝ) :
    ∀ᶠ s in atTop, cap s ^ 3 * x ≤ pot s 0.020 := by
  apply Growth.atTopReal
  intro U _ hs
  growth unfold [cap, pot] [hs]


private lemma foggy :
    ∀ᶠ s in atTop, ∀ u > 0, pot s 0.020 * u ≤ logP p →
      ∀ {F₀ : S.Metar} {X : G.Plates l}, Garland.Mild X F₀ s u →
      Pan.Slice.Fog r.pan (r.output X) (cap s ^ 3 * u) := by
  have lim : ∀ᶠ s in atTop, ∀ i j, cap s ^ 3 *
      S.clock.speed (r.pan.dial i).color j ≤ pot s 0.020 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => limit _
  filter_upwards [limit (exp (-shutter)), lim] with s a b
  intro u hu hd F₀ X hx d h i
  refine ⟨h.1, ?_, fun j => Fr.ideal_anti ?_ ((r.mild_output hx).shallow j)⟩
  · refine (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right a hu.le).trans hd
  · have : 0 ≤ S.clock.speed (r.pan.dial i).color j := (S.clock.speed_pos ..).le
    refine (mul_le_mul_of_nonneg_right h.2 this).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (b i j) hu.le

open scoped Matrix.Norms.Operator

private lemma faint {H} (hH : IsCompact H) :
    ∀ᶠ s in atTop, ∀ g ∈ H, Hues.Faint (pot s 0.005) (r.colors g) := by
  have lim := tendsto_exp_atTop.comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.005))
  have le : ∀ᶠ s in atTop, ∀ i j, ∀ g ∈ H, ‖r.colors g i j‖ ≤ pot s 0.005 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨x,hx⟩ := (hH.image (r.continuous_colors i j).norm).bddAbove
    filter_upwards [lim.eventually (eventually_ge_atTop x)] with s hs g hg
    exact (hx (Set.mem_image_of_mem _ hg)).trans hs
  filter_upwards [le] with s hs g hg i j using hs i j g hg

private lemma safe [HaveRep]
    (hg : G.Good p) (hk : l.Kinematics)
    {B} (hB : ∀ i, ‖G.color i‖ + 1 ≤ B)
    {F₀ : S.Metar} {s R} (snow : l.Snow F₀ B s R)
    {u} (hu : 0 < u) (hd : pot s 0.020 * u ≤ logP p)
    {g} {X : G.Plates l} (hx : Garland.Mild X F₀ s u)
    (ha : r.Aligned X g) :
    Envelope R (depth s u) (pot s 0.040) (r.colors g) (r.inputs X) := by
  refine ⟨?_, ha.arch, fun i j q _ _ => congrArg _ (ha.away i j q), ?_⟩
  · intro i t _
    exact hk.sane (hx (r.tag i)).realized
      (hk.sorted (subset_closure (hg.ordered (r.tag i))) _).toReady _ _
  obtain ⟨m,h⟩ := snow
  refine ⟨(X (r.tag (Engine.left _))).rung _ (-m), (X (r.tag (Engine.left _))).rung _ m, ?_⟩
  intro i
  rw [ha.rung i, ha.rung i]
  obtain ⟨f,g,h⟩ := h u hu hd _ (hx (r.tag i)) (G.color (r.tag i))
    (by linarith [hB (r.tag i)]) (r.variant i) r.pan.k
  exact ⟨f,g, fun j hj => h j hj.2⟩

end Tray

namespace PieSeason

variable {A : Type}

structure Climate (r : A → Tray G M) (l : S.Scope p) (b D : ℕ) (K : ℝ)
    (F₀ : S.Metar) (H : Set (Offset S.n F))
    (v : PieSeason) (m : Micro) : Prop where
  big : Pie.Big b (zoom p D)
  loom : l.Loom D
  guard : 1 ≤ K
  one : 1 ≤ v.B
  room : K * v.B ≤ cap v.s
  small (u : ℝ) (hu : u ≤ v.u0) : pot v.s 0.020 * u ≤ logP p
  dawn : G.Dawn l F₀ v.s v.R v.ε
  cooled (g) (hg : g ∈ H) (i) : (r i).Cooled l F₀ v g
  service : ∃ B', K * v.B ≤ B' ∧ Service S.chassis p b D K v.R B' v.s m

private lemma limit {e K : ℝ} (he : 1 ≤ e) (hK : 1 ≤ K) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ s ^ e ∧ K * s ^ e ≤ cap s ∧
      K * s ^ e ≤ s ^ (e+1) ∧ 2 * pot s 0.040 ≤ body s := by
  apply Growth.atTopReal
  intro U _ hs
  simp only [eventually_and, cap, body, pot]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals growth [hs, he, hK]


lemma yearly_climate [Finite ι] [Finite A] [HaveRep] [HaveBridge]
    (engine : Engine.API) (hk : l.Kinematics) (hh : l.HeightLaws)
    {b D} (sz : l.MeterSize b D)
    (hg : G.Good p) (r : A → Tray G M) {K} (hK : 1 ≤ K)
    (F₀) {H} (hH : IsCompact H) :
    YearlyPies (Climate r l b D K F₀ H) := by
  intro e he
  obtain ⟨x,hx,service⟩ := engine S.chassis p b D sz.large K hK (e+1) (by linarith)
  obtain ⟨B,hB⟩ : ∃ B, ∀ i, ‖G.color i‖ + 1 ≤ B :=
    (eventually_all.mpr (fun _ => eventually_ge_atTop _)).exists
  refine ⟨x,hx, ?_⟩
  filter_upwards [service, limit he hK, Scope.eventually_snow hh F₀ B x,
    eventually_all.mpr (fun i => (r i).faint hH),
    eventually_all.mpr (fun i => (r i).foggy (l := l))] with s eng lim snow faint foggy
  obtain ⟨one,room,fits,body⟩ := lim
  obtain ⟨ε,hε,dawn⟩ := Garland.dawn hg hk snow hB body
  refine ⟨ε,hε,logP p / pot s 0.020, div_pos (logP_pos _) (pot_pos ..), ?_⟩
  have small (u) (h : u ≤ logP p / pot s 0.020) : pot s 0.020 * u ≤ logP p := by
    rw [mul_comm]; exact (le_div_iff₀ (pot_pos ..)).mp h

  filter_upwards [eng] with m svc
  refine ⟨Pie.Big.mk sz.large (by unfold zoom; positivity), l.loom sz.perm,
    hK, one, room, small, dawn, ?_, _, fits, svc⟩
  intro g mem i
  exact ⟨faint i g mem, fun hu => (r i).safe hg hk hB snow hu.1 (small _ hu.2),
    fun hu => foggy i _ hu.1 (small _ hu.2)⟩

end PieSeason
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
