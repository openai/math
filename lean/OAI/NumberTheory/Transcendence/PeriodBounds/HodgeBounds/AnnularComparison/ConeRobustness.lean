module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Amplification


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Filter _root_.Topology Matrix Real Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open scoped unitInterval Matrix.Norms.L2Operator

universe u

section Cone

variable {X : Type u} [MetricSpace X] [Space X]

/-- The two actions agree on the tangent cone; test on logs.
See `Cone` and `ConeTheory` for actual equality of isometries. -/
structure Unchanged (o : X) (u v : X → X) : Prop where
  iso : Isometry u
  iso' : Isometry v
  fixes : u o = o
  fixes' : v o = o
  test (x : X) : tangent o (u x) (v x) = 0

/-- Completed metric cone on rays of segments with limiting metric.
`vector x 1` is the log-vector. -/
structure Cone (o : X) where
  T : Type u
  [metric : MetricSpace T]
  complete : CompleteSpace T
  vector : X → ℝ → T
  dense : Dense {v | ∃ x s, 0 ≤ s ∧ v = vector x s}
  distance (x y : X) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun r =>
      dist (chord o x (Set.projIcc 0 1 zero_le_one (s*r)))
           (chord o y (Set.projIcc 0 1 zero_le_one (t*r))) / r)
      (𝓝[>] 0) (𝓝 (dist (vector x s) (vector y t)))
  log_dist (x y : X) : dist (vector x 1) (vector y 1) = tangent o x y
  action {u : X → X} (hu : Isometry u) (fu : u o = o) : T → T
  act_iso {u : X → X} (hu : Isometry u) (fu : u o = o) : Isometry (action hu fu)
  act_vector {u : X → X} (hu : Isometry u) (fu : u o = o)
      (x : X) (s : ℝ) (hs : 0 ≤ s) :
    action hu fu (vector x s) = vector (u x) s
  unchanged {u v : X → X} (h : Unchanged o u v) :
    action h.iso h.fixes = action h.iso' h.fixes'

end Cone

/-- Basics and global consequence of agreement on logs. -/
structure ConeTheory : Prop where
  time : (𝓝[>] (0 : I)).NeBot
  basics : TangentBasics.{u}
  model {X : Type u} [MetricSpace X] [Space X] (o : X) : Nonempty (Cone o)
  le {X : Type u} [MetricSpace X] [Space X] {o : X} {u v u' v' : X → X}
    (h : Unchanged o u v) (h' : Unchanged o u' v') (x y : X) :
    tangent o (v x) (v' y) ≤ dist (u x) (u' y)

/-- At charge scale. Closeness and unitarity of the second family. -/
structure Perturb (F : ThermalInput) (A : Safe F.C.mood)
    (u v : ∀ i, Matrix (A i) (A i) ℂ) (c : ℝ) : Prop where
  pos : 0 < c
  small : ∀ᶠ i in F.b.U, ‖u i - v i‖ ≤ exp (-c / F.b.t i)
  unit (i : F.ι) : star (v i) * v i = 1

/-- Lower-level perturbation lemma: a hatch exists, ideal action at origin
and strip equality (the latter at charge scale). -/
class Primed : Prop extends OperatorBounds where
  hatch {F : ThermalInput} {A : Safe F.C.mood} {u v : ∀ i, GL (A i) ℂ} {c : ℝ}
      (h : Perturb F A (fun i => (u i).val) (fun i => (v i).val) c) :
    (∃ g : A ⇝ A, ∀ i, g.mat i = (u i).val) ∧
    (∃ g : A ⇝ A, ∀ i, g.mat i = (v i).val)
  fixes {F : ThermalInput} {A : Safe F.C.mood} {v : A ⇝ A}
      (h : ∀ i, star (v.mat i) * v.mat i = 1) (kind : Kind) :
    v.act F.C (zoneO kind F.C A) = zoneO kind F.C A
  strip {F : ThermalInput} {A : Safe F.C.mood} {u v : A ⇝ A} {c : ℝ}
      (h : Perturb F A u.mat v.mat c) {kind : Kind} {x : Zone kind F.C A}
      {r : ℝ} (hr : 2*r < c) (hx : ShiftedLattice.Strip x (zoneO kind F.C A) r) :
    u.act F.C x = v.act F.C x

/-- Actual supply at the origin. -/
def supply [OperatorBounds] (F : ThermalInput) {D : Type 1} (r : D → Safe F.C.mood) :
    Stock (Hall F.C) D where
  reg := r
  pad d := hallO F.C (r d)

/-- Amplification criterion used for the actual supply. Also covers any
variant one might consider (for either kind of Zone): the finite placements
must cumulatively have dense image and the amplified action must be by
tensoring the gate with identity. -/
structure Amplifies [OperatorBounds] (F : ThermalInput) (A : Safe F.C.mood) (kind : Kind)
    {X : Type u} [MetricSpace X] [Space X] (o : X) (act : (A ⇝ A) → X → X) : Prop where
  isometry g : Isometry (act g)
  dense : Dense {x | ∃ (B : Safe F.C.mood) (put : Zone kind F.C (A ◇ B) → X),
    Isometry put ∧ put (zoneO kind F.C (A ◇ B)) = o ∧
    (∀ (g : A ⇝ A) y, put ((g ⨷ idG).act F.C y) = act g (put y)) ∧
    x ∈ Set.range put}

/-- Robustness on the cloud and after amplification.
Use together with `ConeTheory`. -/
structure Tough [OperatorBounds] : Prop where
  raw (F : ThermalInput) (A : Safe F.C.mood) (u v : ∀ i, Matrix (A i) (A i) ℂ)
    (det : ∀ i, ‖(u i).det‖ = 1)
    (h : ∀ i, star (v i) * v i = 1) (n : ℕ) (c : ℝ) (hc : 0 < c)
    (near : ∀ᶠ i in F.b.U, ‖u i - v i‖ ≤
      exp (-c / (√(2 ^ n * (F.B i : ℝ)))⁻¹)) :
    ∃ u' v' : A ⇝ A, u'.mat = u ∧ v'.mat = v ∧ ∃ c', Perturb F A u'.mat v'.mat c'
  zone {F : ThermalInput} {A : Safe F.C.mood} {u v : A ⇝ A} {c : ℝ}
    (h : Perturb F A u.mat v.mat c) (kind : Kind) :
    Unchanged (zoneO kind F.C A) (u.act F.C) (v.act F.C)
  amp {F : ThermalInput} {A : Safe F.C.mood} {u v : A ⇝ A} {c : ℝ}
    (h : Perturb F A u.mat v.mat c)
    {X : Type u} [MetricSpace X] [Space X] {o : X}
    {act : (A ⇝ A) → X → X} {kind : Kind} (ok : Amplifies F A kind o act) :
    Unchanged o (act u) (act v)
  actual (F : ThermalInput) (A : Safe F.C.mood) {D : Type 1}
    (r : D → Safe F.C.mood) (slots : D → Type 1) :
    Amplifies F A .good ((supply F r).base slots (hallO F.C A))
      ((supply F r).gate)

def Stone : Prop := Primed ∧ ∀ [OperatorBounds], Tough.{u}

/-! ## The two measurements are invariant under coordinate relabeling

Elementary, also in H. Independent of the robustness results.
-/

open Rect Equiv

class Relabel : Prop extends OperatorBounds where
  /-- There is a gate with the conjugated matrices. -/
  gate {ι : Type} {m : ValuedScale ι} {M E S : Safe m}
    (d : ∀ i, Perm (M i)) (u : ax M E S ⇝ ax M E S) :
    ∃ u' : ax M E S ⇝ ax M E S, ∀ i,
      (turn (d i)).pmat ℂ * u.mat i = u'.mat i * (turn (d i)).pmat ℂ
  /-- Relabel main, conjugating the measured operator and the test. -/
  same {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}
    {d : ∀ i, Perm (M i)} {u u' : ax M E S ⇝ ax M E S}
    (hu : ∀ i, (turn (d i)).pmat ℂ * u.mat i = u'.mat i * (turn (d i)).pmat ℂ)
    (x : Hall C E) (s : Hall C S) :
    let o := hallO C M
    run (AdmissibleGate.perm d) o = o ∧
    Rect.shift u o x s = Rect.shift u' o x s ∧
    ∀ {g g' : ∀ i, Perm (M i)}, (∀ i, d i * g i = g' i * d i) →
      ∀ xh xj : Hall C E,
        distance u g o x xh xj s = distance u' g' o x xh xj s

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
