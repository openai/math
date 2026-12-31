module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feather
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Saddle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# Price at a summit stage

The grade used in peak geometry. A good chamber palette drives
a Mount at each stage; with the day geometry and our rent
invariants, the Mount is healthy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Supply Wall PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter _root_.Topology Peak
open ClockData ClockData.PeakWidth AG

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l} (a : Airspace s)

def arrange : (S.clock.Panel → ℝ) →ₗ[ℝ] (a.shape.Panel → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj (a.panel j)

def rows : (S.clock.Jump → ℝ) →ₗ[ℝ] (a.shape.Panel → ℝ) :=
  a.arrange.comp S.clock.span

lemma valid_rows (z) : a.shape.ValidWidth (a.rows z) ↔ s.band z :=
  ⟨fun h => h (), fun h ⟨⟩ => h⟩

variable {A : Ordnance a.shape} (X : A.PeakBody a.fan)

def grade : S.clock.PeakWidth →ₗ[ℝ] EPicR X.farm.special.gd :=
  (X.farm.hrz.comp (a.rows.comp total)) + ap.smulRight X.P.xi

lemma grade_apply (z) :
    a.grade X z = X.farm.hrz (a.rows (total z)) + ap z • X.P.xi := rfl

structure Height (r : PeakRent s) : Prop where
  rate : 0 < r.k
  horiz {v} : a.shape.ValidWidth v → X.farm.hrz v ∈ X.farm.special.gd.weak
  weak {z} : r.Wide z → a.grade X z ∈ X.farm.special.gd.weak
  access {z} : r.Wide z → ∃ d, a.grade X z - X.farm.cl d ∈ X.farm.special.gd.positive

variable {F : Face} (f : Feather s F) (d : F → ℚ)

def mount : Mount a.shape F :=
  ⟨⟨_, X.farm, (a.grade X).comp (f.pigment d)⟩, d⟩

lemma mount_nominal (v) :
    (a.mount X f d).Q.L ((a.mount X f d).nominal v) = a.grade X (f.paint v) := by
  change a.grade X (f.pigment (a.mount X f d).overhead ((a.mount X f d).nominal v)) =
    a.grade X (f.paint v)
  rw [f.pigment_nominal]

lemma mount_inlet (G : Face) (v) :
    (a.mount X f d).Q.L ((a.mount X f d).inlet G v) =
      X.farm.hrz (a.arrange (f.cover G v)) := by
  have h := a.mount_nominal X f d (G.extendTo F v,0)
  rw [grade_apply, Feather.paint_total, Feather.paint_ap, zero_smul, add_zero] at h
  exact h

variable {a X f d} {r : PeakRent s}

lemma Height.mount_good {n} (h : a.Height X r)
    (day : X.farm.Day n) (good : f.Good r d) :
    (a.mount X f d).Good := by
  refine ⟨⟨⟨.inr ()⟩, day.good, day.rows, ?_, ?_⟩, good.overhead⟩
  · intro w hw
    change a.grade X (f.pigment d w) ∈ _
    rcases (show 0 ≤ w (.inr ()) from hw _).lt_or_eq with hp | hp
    · exact h.weak (good.wide h.rate.le hw hp)
    rw [Feather.pigment_expand, ← hp, zero_smul, add_zero, grade_apply,
      Feather.paint_ap, zero_smul, add_zero, Feather.paint_total]
    rcases good.horiz (v := fun i => w (.inl i)) (fun _ => hw _) with e | g
    · rw [e,map_zero,map_zero]
      exact X.farm.special.gd.weak.zero_mem
    · exact h.horiz ((a.valid_rows _).mpr g)
  · exact h.access (good.wide h.rate.le (w := 1) (fun _ => zero_le_one) zero_lt_one)

/-! ### Ramps induced by transplant -/

variable {G : Face} (a X f) (P : Counter a.shape G)

/-- Compatibility condition for a donated stage. -/
structure Receives (t : P.M.Transplant X.farm) : Prop where
  source : P.Healthy
  ok : t.OK
  horiz (v) : X.farm.hrz (a.arrange (f.cover G v)) = EPicR.pull t.map (P.L v)

variable (d)

/-- The resulting ramp. -/
def ramp (t : P.M.Transplant X.farm) : P.Map (a.mount X f d).Q :=
  ⟨(a.mount X f d).inlet G, t.fee⟩

variable {a X f d P}

lemma Receives.isRamp {t} (h : a.Receives X f P t)
    (sub : G ⊆ F) (sees : X.farm.Sees) (g : (a.mount X f d).Good) :
    (a.mount X f d).IsRamp (a.ramp X f d P t) := by
  refine ⟨h.source, g, Counter.Map.good_transplant sees ?_ h.ok rfl ?_, sub, rfl⟩
  · intro w hw
    change 0 ≤ rx ((a.mount X f d).inlet G) w
    rw [Mount.rx_inlet]
    exact Mount.inlet_nonneg _ hw
  · intro w
    change (a.mount X f d).Q.L (rx ((a.mount X f d).inlet G) w) = _
    rw [Mount.rx_inlet, mount_inlet, h.horiz]
    rfl

variable {J : Face} {Q : Counter a.shape J}

def saddle (a : Airspace s) {A : Ordnance a.shape} (X : A.PeakBody a.fan)
    (f : Feather s F) (d : F → ℚ) (P : Counter a.shape G) (Q : Counter a.shape J)
    (t : P.M.Transplant X.farm) (u : Q.M.Transplant X.farm) :
    Saddle (a.mount X f d) P Q :=
  ⟨a.ramp X f d P t, a.ramp X f d Q u⟩

lemma Height.saddle_good {n} (h : a.Height X r) (day : X.farm.Day n)
    {hx : G → ℚ} {hy : J → ℚ} {C μ} (fit : f.Fit r hx hy C μ)
    {t u} (lt : a.Receives X f P t) (rt : a.Receives X f Q u) :
    (a.saddle X f (Feather.overhead F hx hy C) P Q t u).Good hx hy C := by
  have g := h.mount_good day fit.good
  refine ⟨lt.isRamp fit.left day.sees g, rt.isRamp fit.right day.sees g,
    fit.pos_x, fit.pos_y, fit.pos, fit.union, rfl, ?_⟩
  rw [← Mount.inlet_qr, ← Mount.inlet_qr, mount_inlet, mount_inlet, fit.aligned]

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
