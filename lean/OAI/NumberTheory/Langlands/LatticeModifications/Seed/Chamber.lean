module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox

/-! # Strict depth choices in a margin chamber -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

def Chamber (q : l.Quake) (s : Bool) (v : S.clock.Osc → ℝ) (u g : ℝ) : Prop :=
  0 < u ∧ 0 < g ∧ ∃ c, q.Toll c ∧
    q.shape.Clear (fun _ => s) p (p*c + u*g) (u • v)

lemma chamber (l : S.Scope p) {y : S.QuakeShape} {v}
    (hv : v ∈ y.cone (fun _ => s) p) {c : ℝ} (hc : 0 ≤ c) :
    ∃ g > (0 : ℝ), ∃ U ≥ (0 : ℝ), (y.Ordinary → U = 0) ∧
    ∀ (q : l.Quake), q.shape = y → q.Toll c →
    ∀ u > U, Chamber q s v u g := by
  obtain ⟨d,hd,h⟩ := (ClockData.mem_dropCone.mp hv).exists_gt
  refine ⟨d/2, by positivity, ?_⟩
  by_cases ord : y.Ordinary
  · refine ⟨0,le_rfl,fun _ => rfl, ?_⟩
    rintro q rfl _ u hu
    exact ⟨hu,by positivity,0, ⟨le_rfl,.inl ord⟩, (h.smul hu).mono_margin (by nlinarith)⟩
  · have hu : 0 ≤ 2 * ((p : ℝ) * c) / d := by positivity
    refine ⟨_,hu,fun h => (ord h).elim, ?_⟩
    rintro q rfl hq u hu'
    exact ⟨hu.trans_lt hu', by positivity, c,hq,
      (h.smul (hu.trans_lt hu')).mono_margin (by linarith [(div_lt_iff₀ hd).mp hu'])⟩

namespace Chamber

open ArithmeticGeometry.Langlands
open Scope.Quake Digit


variable {v d : S.clock.Osc → ℝ} {g : ℝ} (h : Chamber q s v u g)
  {X : q.Loupe (fun _ => s)}

include h

lemma pos : 0 < u*g := mul_pos h.1 h.2.1

lemma at_depth (api : q.Axis)
    (hd : d ∈ seats (u • v) (u*g)) (pitch : Pitched p d) :
    ∃ y, X.ExactDepth y d := by
  have pos := h.pos
  obtain ⟨c,hc,hv⟩ := h.2.2
  have hi i : d i ≤ (u • v) i + u*g/2 := hd.2 i
  have clear : q.shape.Clear (fun _ => s) p (p*c) d := by
    refine ⟨fun i => lt_of_lt_of_le (by linarith [hv.pos i]) (hd.1 i),?_,?_⟩
    · intro i j e k w
      linarith [hv.leg e k w, hd.1 ⟨.inl i,k⟩, hi ⟨.inl j,w⟩]
    · intro i j k w
      linarith [hv.cut i j k w, mul_le_mul_of_nonneg_left (hd.1 ⟨.inl i,k⟩)
        (show (0:ℝ) ≤ p by positivity), hi ⟨.inl j,w⟩]
  obtain ⟨W,rfl,b,chart⟩ := api.cover hc (le_refl 0) (by simp) X clear
  refine chart.exists_exactDepth b fun i => ?_
  obtain ⟨r,e⟩ := pitch i
  refine ⟨Tilt.scale p r, ?_⟩
  have hp : (0:ℝ) < p := by exact_mod_cast p.property.pos
  rw [Tilt.norm_scale,pRad,rpow_def_of_pos hp,mul_neg,e]

lemma box (api : q.Axis) {y} (hy : y ∈ X.shell (u • v)) (b) :
    Tags.String.Box (Tags.depth p (Grain p)) (fun _ => u*g)
      (X.center.string b) (y.string b) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast p.property.one_lt.le
  obtain ⟨c,hc,hv⟩ := h.2.2
  refine api.coarse hc (hv.mono_margin (le_add_of_nonneg_right h.pos.le)) hy b h.pos fun i => ?_
  linarith [hv.pos i,mul_le_mul_of_nonneg_right hp hc.1]

lemma tier (api : q.Axis) {Y : SeedPatch q s} {n}
    (snug : Y.Snug n n Set.univ)
    {y} (hy : y ∈ Y.room u v) : y.Tier n := by
  obtain ⟨mem,w,m,e⟩ := hy
  have hp : (1:ℝ) ≤ p := by exact_mod_cast p.property.one_lt.le
  exact ⟨by rw [← e]; exact snug.addr w m, fun b =>
    ((h.box api mem b).bounded_iff (Profile.Native.const hp h.pos)).mp (snug.center b)⟩

lemma see [HaveKinematics] (api : q.Axis) {y z}
    (hy : y ∈ X.shell (u • v)) (hz : z ∈ X.shell (u • v))
    {w} (e : y.label = (z.offset w).label)
    (ht : Ordered p q.shape s t) (j : m.Leaf) (r) :
    ∃ d > 0, ((y.site s).songs t m j r).See ((z.site s).songs t m j r)
      (S.move (S.chassis.summand m j r) w) d := by
  let D := S.dial t (S.chassis.variant m j r)
  have hd : D.Sorted p q.shape s := l.kinematics.sorted
    (subset_closure (show t ∈ {t | Ordered p q.shape s t} from ht)) _
  have small : ∀ᶠ d : ℝ in nhds 0,
      ∀ i, d * exp (S.chassis.shift m j r) * S.clock.speed D.color i < u*g :=
    eventually_all.mpr fun i =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using h.pos)
  obtain ⟨d,Hd,hpos⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (s := Set.Ioi 0)))).exists
  exact ⟨d,hpos,Site.see_box (x := y.site s) (y := z.site s)
    ((h.box api hy s).symm.trans (h.box api hz s))
    h.pos e hd hpos (fun _ => (Hd _).le) _⟩

end Chamber
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
