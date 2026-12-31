module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.API
public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed
public import OAI.NumberTheory.Langlands.LatticeModifications.WittMap

/-!
# Intrinsic windows of variation

API. Through each point of a `Loupe` shell, we want to vary the
coordinates independently, to the small extra precision needed by
`Slope`'s local Window. We work with an arbitrary perfect spectral scalar
ring under the constants. The lift is to actual string families; for a
completed perfection of an affinoid algebra, we recover arcs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) {r : S.Reading}

/-- Perfect spectral scalars under the constants (through a depth-respecting
homomorphism of integer rings). -/
structure Arena (p : Nat.Primes) where
  B : Type
  [ring : NormedCommRing B]
  [ultra : IsUltrametricDist B]
  [spec : NormPowClass B]
  [one : NormOneClass B]
  [complete : CompleteSpace B]
  [char : CharP B p]
  [perf : PerfectRing B p]
  incl : unitBall (Grain p) →+* unitBall B
  bound : Witt.DepthBound p incl 1

attribute [instance] Arena.ring Arena.ultra Arena.spec Arena.one Arena.complete Arena.char Arena.perf

/-- Evaluation back at the tilt. -/
structure Arena.Point (A : Arena p) where
  eval : unitBall A.B →+* unitBall (Grain p)
  bound : Witt.DepthBound p eval 1
  comp : eval.comp A.incl = RingHom.id _

def arenaTag (A : Arena p) (j : S.clock.Panel) :=
  (q.tag j).map A.incl A.bound

def arenaTags (A : Arena p) (s : Bool) :=
  Tags.ofTag (q.profile s) l.perm fun j => q.arenaTag A ((q.arr s).panelEquiv j)

def arenaIncl (A : Arena p) (s : Bool) : Tags.Hom (q.tags s) (q.arenaTags A s) :=
  Tags.ofTagMap _ A.bound _

def arenaEval {A : Arena p} (x : A.Point) (s : Bool) :
    Tags.Hom (q.arenaTags A s) (q.tags s) :=
  Tags.wittHom _ x.bound fun _ =>
    congrArg (fun h => WittVector.map h (q.tag _).α) x.comp

/-- A family on both sides; on evaluations it pairs up and recovers `path`,
with label fixed and frames stable through some depth greater than `u`. -/
def Varies {A : Arena p} (path : A.Point → q.Pair) (y : q.Pair) (u : ℝ) : Prop :=
  (∀ x, (path x).label = y.label) ∧
  ∃ v, u < v ∧ ∀ s, ∃ f : (q.tags s).Framed, ∃ g : (q.arenaTags A s).Framed,
    f.string = y.string s ∧
    Tags.Framed.Box (Tags.depth p A.B) (fun _ ↦ v) (f.map (q.arenaIncl A s)) g ∧
    ∀ x, (g.map (q.arenaEval x s)).string = (path x).string s

/-- Axis pit; depths are absolute, membership ignores labels. -/
def pit (r : S.Reading) (m : ℝ) : Slope.Pit S.clock.Osc (q.Loupe r) q.Pair where
  D := {z | q.shape.Clear r p m z}
  open_D := ClockData.isOpen_drop
  convex_D := ClockData.convex_drop
  box := Loupe.shell
  anti X := X.antitone_shell.antitoneOn _
  nonempty X _ _ := ⟨_, X.center_mem _⟩

abbrev Cell (r : S.Reading) (m : ℝ) := (q.pit r m).Window (Grain p)

variable {q} {m : ℝ}

/-- Window arising from an intrinsic chart. -/
structure Chart (W : q.Cell r m) (u : ℝ) : Prop where
  strict (i) : ∃ x : Grain p, ‖x‖ = Real.exp (-W.lo i)
  zero : W.digit W.x.center = 0
  full : W.Full
  hits {y} (hy : y ∈ W.x.shell W.lo) (i) {t} (lo : W.lo i ≤ t) (hi : t ≤ W.hi i) :
    W.x.Hits y i t ↔ ‖W.digit y i‖ ≤ Real.exp (W.lo i - t)
  lift {y} (hy : y ∈ W.x.shell W.lo)
    (A : Arena p) (δ : S.clock.Osc → unitBall A.B) :
    ∃ path : A.Point → q.Pair, q.Varies path y u ∧
      (∀ x, path x ∈ W.step y (fun i => x.eval (δ i))) ∧
      (∀ x, (∀ i, x.eval (δ i) = 0) → path x = y)


/-- Axis API for one quake (both ordinary and adjacent). -/
structure Axis (q : l.Quake) : Prop extends q.Ahead where
  cover {c m u : ℝ} (hc : q.Toll c) (hu : 0 ≤ u) (hm : (p : ℝ) * c + u ≤ m)
    {r : S.Reading} (X : q.Loupe r) {z} (hz : q.shape.Clear r p m z) :
    ∃ W : q.Cell r m, W.x = X ∧ z ∈ W.band ∧ Chart W u

/-- API, quantified across setups. -/
def AxisAPI : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (q : l.Quake), q.Axis

namespace Chart

variable {u : ℝ} {W : q.Cell r m} (h : Chart W u)

include h in
lemma strict_step {z : S.clock.Osc → ℝ} (hs : ∀ i, ∃ x : Grain p, ‖x‖ = Real.exp (-z i)) (i) :
    ∃ x : Grain p, ‖x‖ = Real.exp (W.lo i - z i) := by
  obtain ⟨x,hx⟩ := h.strict i
  obtain ⟨y,hy⟩ := hs i
  refine ⟨y/x, ?_⟩
  rw [norm_div, hx, hy, ← Real.exp_sub]
  congr 1
  ring

include h in
lemma exactDepth {z} (hz : z ∈ W.band)
    {y} (hy : y ∈ W.x.shell z) (hd : ∀ i, ‖W.digit y i‖ = Real.exp (W.lo i - z i)) :
    W.x.ExactDepth y z := by
  refine ⟨hy, fun i t ht => ?_⟩
  by_contra! gt
  have hlo : y ∈ W.x.shell W.lo :=
    W.x.antitone_shell (fun j ↦ (hz j).1.le) hy
  have hmin := lt_min gt (hz i).2
  have := (h.hits hlo i ((hz i).1.trans hmin).le (min_le_right ..)).mp
    (ht.mono (min_le_left ..))
  rw [hd, Real.exp_le_exp, sub_le_sub_iff_left] at this
  exact hmin.not_ge this

include h in
lemma exists_exactDepth {z} (hz : z ∈ W.band)
    (hs : ∀ i, ∃ x : Grain p, ‖x‖ = Real.exp (-z i)) :
    ∃ y, W.x.ExactDepth y z := by
  choose a ha using h.strict_step hs
  obtain ⟨X,hX⟩ := h.full a (fun i => by
    rw [ha, Real.exp_le_one_iff, sub_nonpos]
    exact (hz i).1.le)
  have hb : W.lo ≤ W.hi := fun i => ((hz i).1.trans (hz i).2).le
  have hm : X.center ∈ (q.pit r m).box X W.hi := X.center_mem _
  rw [hX ⟨hb,le_rfl⟩] at hm
  have hd (i) : ‖W.digit X.center i‖ = Real.exp (W.lo i - z i) := by
    rw [← ha i]
    have lt := (hm.2 i).trans_lt (Real.exp_lt_exp.mpr (sub_lt_sub_left (hz i).2 _))
    rw [← ha i] at lt
    rw [← norm_neg (a i)]
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [norm_neg, ← sub_eq_add_neg]
    exact lt.trans_le (le_max_right ..)
  refine ⟨_,h.exactDepth hz ?_ hd⟩
  change X.center ∈ (q.pit r m).box W.x z
  rw [W.central ⟨fun i => (hz i).1.le, fun i => (hz i).2.le⟩]
  exact ⟨hm.1, fun i => (hd i).le⟩

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
