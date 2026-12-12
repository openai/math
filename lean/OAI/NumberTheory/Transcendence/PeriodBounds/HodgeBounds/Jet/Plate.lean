module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Short
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Loop
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Lift Metric
open scoped PowerSeries Matrix.Norms.L2Operator

/-- Scale endpoints. -/
structure Zoom where
  p : ℂ
  q : ℂ
  normalize : Bool

namespace Zoom

variable (z : Zoom)

def δ : ℂ := if z.normalize then 1 else z.q - z.p
def s : ℂ := if z.normalize then z.q - z.p else 1
def plot (w : ℂ) : ℂ := z.q + z.s * w
def radius (a : ℝ) : ℝ := if z.normalize then 4 else a

end Zoom

/-- Reading the frame on this marked disk and matching the expansions,
hence the gate used in `Lift.Patch.Readout`. For generality, feed
in the gate displacement `δ` too. -/
structure Plate {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    (L a H : ℝ) (z : Zoom)
    (f : ℂ → Matrix X V ℂ) (g : ℂ → Matrix V X ℂ)
    (δ : ℂ) (A : Matrix V X ℂ⟦X⟧) (B : Matrix X V ℂ⟦X⟧) : Prop where
  patch : Patch (max L 4) (z.radius a) H z.δ (f ∘ z.plot) (g ∘ z.plot)
  shift : δ = z.δ
  source : A = expansion (fun w => g (z.plot (w - z.δ)))
  target : B = expansion (f ∘ z.plot)

/-- Marked disk with room. -/
structure DiskPath {Y : Type} [TopologicalSpace Y]
    (p q : ℂ) (x y : Y) (a c : ℝ) (f : ℂ → Y) : Prop where
  short : 4 * dist p q ≤ a
  room : a < c
  cont : ContinuousOn f (ball q c)
  src : f p = x
  tgt : f q = y

open SurfaceMetric TopologicalSpace

def EdgePlate : Prop :=
  ∀ {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p} (b : Lift.Badge r)
    {K : Set (ℂ × ℝ)}, IsCompact K →
    (∀ za ∈ K, closedBall za.1 za.2 ⊆ (U : Set ℂ)) →
  ∃ H : ℝ, 0 < H ∧
    ∀ {x y : r.T} {a}, ((r.b y).val, a) ∈ K →
    ∀ {c} {f}, DiskPath (r.b x).val (r.b y).val x y a c f →
      (∀ w ∈ ball (r.b y).val c, (r.b (f w)).val = w) →
    ∀ {L : ℝ}, 0 < L → ∀ (n : Bool), (n = false → L⁻¹ ≤ a ∧ a ≤ L) →
    ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
      {ρ : deck r.b → Matrix X X ℂ} {F : r.T → Matrix X V ℂ} {G : r.T → Matrix V X ℂ},
      b.Covers ρ F G →
    let z : Zoom := ⟨(r.b x).val, (r.b y).val, n⟩
    Plate L a H z (F ∘ f) (G ∘ f) z.δ (ink r x z.s G) (ink r y z.s F)

def PacketPlate : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} [Finite I]
    {a : Hour V I} {m : Stage V}, a.AdmissibleStage m →
  ∀ {R : ℝ}, R < m.size →
  ∀ {M : ℝ}, 0 < M →
  ∀ (j : V.J) (N : ℕ) (fr : Kit (V.f j).C ((V.f j).levels N))
    {vary : Bool}, Ready _ _ fr a.b vary →
  ∃ H : ℝ, 0 < H ∧
    ∀ {i : I} (p : a.Choice i) {s : ℂ}, ‖s‖ ≤ R → (vary = false → s = 0) →
      let P := (V.f j).P
      ∀ {x y : P.Y} {r : ℝ}, ‖P.z y‖ ≤ M → r ≤ M →
      ∀ {f}, DiskPath (P.z x) (P.z y) x y r (r + M⁻¹) f →
        (∀ w ∈ ball (P.z y) (r + M⁻¹), P.co (f w) = (a.place p s, w)) →
      ∀ {L : ℝ}, 0 < L → ∀ (n : Bool), (n = false → L⁻¹ ≤ r ∧ r ≤ L) →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Equiv.Perm X),
        let t := (a.stop p).fr j N
        let z : Zoom := ⟨P.z x, P.z y, n⟩
        let tzoom : Zoom := ⟨t x (coord _ _), t y (coord _ _), n⟩
        tzoom = z ∧
        Plate L r H z
          (fun w => fr.row ρ (price p.σ (t (f w))))
          (fun w => fr.col ρ (price p.σ (t (f w))))
          tzoom.δ (fr.col ρ (cut _ _ p.σ (t x) tzoom.s))
          (fr.row ρ (cut _ _ p.σ (t y) tzoom.s))

lemma Edge.path {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p} {x y : r.T} {a} (h : Edge r x y a) :
    ∃ c f, DiskPath (r.b x).val (r.b y).val x y a c f ∧
      ∀ w ∈ ball (r.b y).val c, (r.b (f w)).val = w := by
  obtain ⟨d, c, room, f, cont, base, src, tgt⟩ := h
  exact ⟨c, f, ⟨d, room, cont, src, tgt⟩, base⟩

lemma Dash.path {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {M r : ℝ} {t : T} {x y : P.Y}
    (h : Dash P M r t x y) (hM : 0 < M) :
    ∃ f, DiskPath (P.z x) (P.z y) x y r (r + M⁻¹) f ∧
      ∀ w ∈ ball (P.z y) (r + M⁻¹), P.co (f w) = (t, w) := by
  obtain ⟨f, cont, base, src, tgt⟩ := h.paths
  exact ⟨f, ⟨h.dist_le, lt_add_of_pos_right _ (inv_pos.mpr hM), cont, src, tgt⟩, base⟩

namespace Zoom

variable (z : Zoom)

lemma plot_zero : z.plot 0 = z.q := by simp [plot]
lemma plot_src (w) : z.plot (w - z.δ) = z.p + z.s * w := by
  unfold plot s δ; split <;> ring

lemma dist_plot (w) : dist (z.plot w) z.q = ‖z.s‖ * ‖w‖ := by
  simp [dist_eq_norm, plot]

variable {z} {a : ℝ}

lemma maps (d : 4 * dist z.p z.q ≤ a) {w} (hw : ‖w‖ ≤ z.radius a) :
    z.plot w ∈ closedBall z.q a := by
  rw [mem_closedBall, dist_plot]
  apply (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
  unfold s radius
  split
  · rwa [← dist_eq_norm, dist_comm, mul_comm]
  · simp

lemma short (d : 4 * dist z.p z.q ≤ a) : ‖z.δ‖ ≤ z.radius a / 4 := by
  unfold δ radius
  split
  · simp
  · rw [← dist_eq_norm, dist_comm]; linarith

end Zoom

namespace DiskPath

variable {Y : Type} [TopologicalSpace Y]
    {p q : ℂ} {x y : Y} {a c : ℝ} {f : ℂ → Y}

lemma nonneg (h : DiskPath p q x y a c f) : 0 ≤ a :=
  (by positivity : 0 ≤ 4 * dist p q).trans h.short

lemma mem_src (h : DiskPath p q x y a c f) : p ∈ ball q c :=
  mem_ball.mpr (by linarith [h.short, h.nonneg, h.room])

lemma mem_tgt (h : DiskPath p q x y a c f) : q ∈ ball q c :=
  mem_ball_self (h.nonneg.trans_lt h.room)

end DiskPath

/-! ## Accuracy for a trivial representation

Both intermediate truncations already preserve the polynomial
once the frame is constant, on any path short or not.
-/

def ConstantDye : Prop :=
  ∀ {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} (r : Roof p)
    {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {A : Matrix V U ℂ} {B : Matrix U V ℂ},
    B * A = 1 →
    ∀ (x y : r.T) (d m : ℕ), d ≤ m →
    let F := fun _ : r.T => B
    let G := fun _ : r.T => A
    (∀ z, dye d (ink r x 1 G) z = A * hor U d z) ∧
    (∀ w, canvas r x 1 d F G w = hor U d (slip r x w)) ∧
    ∀ z, hor U m z * tack r x 1 d y 1 m F G = hor U d (slip r x y + z)
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Covers and markings

Additional dictionary for interpreting frame results on connected
covers. From holomorphic covers to roof syntax (and thus to algebraic
models). From algebraic points to coverings and markings; connectedness
and deck.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems SurfaceMetric Set TopologicalSpace

/-- Connected algebraically. -/
def Whole (T : Type) [CommRing T] : Prop :=
  Nontrivial T ∧ ∀ e : T, IsIdempotentElem e → e = 0 ∨ e = 1

structure Bearings : Prop where
  up {U : Opens ℂ} (hu : (U : Set ℂ)ᶜ.Finite)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : S → U} (hp : SurfaceMetric.Reg p) (hh : Hol p) (hf : ∀ w, (p ⁻¹' {w}).Finite) :
    Nonempty (Cap S) ∧ Finite (deck p)

  start {A G : Type} [CommRing A] [Group G]
    (C : PuncturedLineData A) (T : Torsor C.B G) (a : A →+* ℂ) :
    Nonempty (sea C T a)

  through {A G : Type} [CommRing A] [Group G] [Finite G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ} (x : sea C T a) :
    ∃ (U : Opens ℂ) (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (p : S → U) (r : Roof p) (e : Buoy C T a r), x ∈ range e.into

  course {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p}
    {A G : Type} [CommRing A] [Group G] [Finite G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ} (e : Buoy C T a r) :
    (∀ x ∈ range e.into, range e.into = connectedComponent x) ∧
    (ConnectedSpace (sea C T a) ↔ Function.Surjective e.into) ∧
    (Function.Surjective e.into ↔ Function.Surjective e.ι)

  connected {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    (C : PuncturedLineData k) (T : Torsor C.B G) (a : k →+* ℂ) :
    Whole T ↔ ConnectedSpace (sea C T a)

  island {A G : Type} [CommRing A] [Algebra ℚ A] [Group G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar}
    {z : Island C T b} (g : z.Good) :
    Whole z.F

  automorphisms {A G : Type} [CommRing A] [Group G] (a : A →+* ℂ)
    (C : PuncturedLineData A) (T : Torsor C.B G) (h : Whole T) :
    Function.Bijective T.act

/-- A connected regular finite covering as its own roof. -/
def asRoof {U : Opens ℂ}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : S → U} (hp : SurfaceMetric.Reg p) (hh : Hol p) (hf : ∀ w, (p ⁻¹' {w}).Finite)
    (c : Cap S) [Finite (deck p)] : Roof p where
  T := S
  conn := hp.connected
  q := id
  b := p
  q_hol := contMDiff_id
  q_reg := by
    refine ⟨hp.connected, Function.surjective_id, ?_, fun _ _ h => ⟨1,h⟩⟩
    -- as SurfaceMetric.KeelSchwarz plane_ready
    exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (show IsClosedMap (id : S → S) from (Homeomorph.refl S).isClosedMap)
        (fun x _ => finite_singleton x) (fun x _ => (Homeomorph.refl S).isLocalHomeomorph x))
  b_hol := hh
  b_reg := hp
  b_finite := hf
  comm _ := rfl
  cap := c
  ψ := MonoidHom.id _
  q_equiv _ _ := rfl
  ψ_surj := Function.surjective_id

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Loop estimates in scaled units

*Arithmetic estimates* L15719–24. `LoopScaling`: the two scaled bounds,
and a few clauses for interpreting hypotheses.
For example, to use `click`, the input is precisely the
short-step accuracy at a step written in aligned lifts (error
to identity). Then the conclusion applies in arbitrary axes.
Thus whenever each step has that accuracy —
or is a permutation step — use `Trail` with vertices the
successive products of those ideal permutations. In `wide`,
there is no ideal; just a bound for each step, in the
`Loud` syntax.

The forward and reverse words can be chosen independently. Only
for the short claim we of course require their ideals to be
inverse, as in H4d. Coordinates and geometries, parameters, etc.
can vary from step to step; the only condition for e.g. short accuracy
of the doubled gate is the accuracy of each step with the indicated
parameters (`K` at least the fixed-`k` constants).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights Equiv Filter
open scoped Matrix.Norms.L2Operator

/-- Log budget of a step. -/
def rate (K : ℝ) (d m : ℕ) : ℝ :=
  K * (1+d+m)

/-- Scaling `v` (e.g. lambda); for flexibility also allowing any
fixed multiple of it on log norms, so one may equally read
the log bounds in underlying units at fixed k and n.
`h` is a fixed positive amplitude. -/
structure LoopScaling : Prop where
  wide (l c₁ : ℕ) {K h f : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (hf : 0 ≤ f) :
    ∃ C : ℝ, ∀ v : ℝ, 0 < v → v < 1 →
      ∀ d : ℕ, v * d < 2*h →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        {A B : Matrix (X × Y) (X × Y) ℂ},
      Loud (rate K d (c₁*d)) l A → Loud (rate K d (c₁*d)) l B →
      let U := double A B
      |(v*f) * Real.log ‖U.val‖| ≤ C ∧
      |(v*f) * Real.log ‖(U⁻¹).val‖| ≤ C
  short (l : ℕ) {K h f : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (hf : 0 ≤ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, 0 < v → v < δ →
      ∀ d : ℕ, h ≤ v * d →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        {A B : Matrix (X × Y) (X × Y) ℂ} {p : Perm (X × Y)},
      Trail (Click K d) l 1 p A → Trail (Click K d) l 1 (p⁻¹) B →
      let U := double A B
      ‖U.val - (bidir p).pmat ℂ‖ ≤ Real.exp (-c/v) ∧
      ‖(U⁻¹).val - ((bidir p)⁻¹).pmat ℂ‖ ≤ Real.exp (-c/v) ∧
      |(v*f) * Real.log ‖U.val‖| ≤ ε ∧
      |(v*f) * Real.log ‖(U⁻¹).val‖| ≤ ε
  step {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (a b : X ≃ Y) {K k : ℝ} (le : k ≤ K) {d m : ℕ}
    {A : Matrix X X ℂ} (h : ‖A‖ ≤ Real.exp (rate k d m)) :
    ‖Matrix.reindex b a A‖ ≤ Real.exp (rate K d m)
  perm {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X)
    {K : ℝ} (hK : 0 ≤ K) (d m : ℕ) :
    ‖σ.pmat ℂ‖ ≤ Real.exp (rate K d m)
  click {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (a b : X ≃ Y) {K k d : ℝ} (le : k ≤ K)
    {A : Matrix X X ℂ} (h : ‖A - 1‖ ≤ k * Real.exp (-d)) (p : Perm Y) :
    Click K d p ((a.symm.trans b : Perm Y) * p) (Matrix.reindex b a A)
  cast {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X)
    {K : ℝ} (hK : 0 ≤ K) (d : ℝ) (p : Perm X) :
    Click K d p (σ * p) (σ.pmat ℂ)
  scale (n : ℕ) :
    ∃ f : ℝ, 0 ≤ f ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ B in atTop,
      0 < Lift.lambda n B ∧ Lift.lambda n B < δ ∧
      Lift.lambda n B * f = (√B)⁻¹

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

/-! ## Some elementary facts for the readings -/

open Set

/-- A compact family's radii lie in a common range. -/
lemma radius_range {K : Set (ℂ × ℝ)} (h : IsCompact K)
    (pos : ∀ p ∈ K, 0 < p.2) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K, L⁻¹ ≤ p.2 ∧ p.2 ≤ L := by
  obtain ⟨L,b⟩ := h.bddAbove_image <|
    continuous_snd.continuousOn.sup (continuous_snd.continuousOn.inv₀ (fun p m => (pos p m).ne'))
  have g : 0 < max L 1 := by positivity
  refine ⟨_,g, fun p m => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((b (mem_image_of_mem _ m)).trans (le_max_left _ 1))
  exact ⟨(inv_le_comm₀ g (pos p m)).mpr h₂, h₁⟩

/-- The bounded-endpoint hypothesis with clearance puts points in a compactum. -/
lemma room_compact (U : Set ℂ) (L : ℝ) {d : ℝ} (pos : 0 < d) :
    let K := {z | ‖z‖ ≤ L ∧ ∀ w ∉ U, d ≤ ‖z - w‖}
    IsCompact K ∧ K ⊆ U := by
  constructor
  · refine (isCompact_closedBall 0 L).of_isClosed_subset ?_
      (fun z hz => by simpa using hz.1)
    refine (isClosed_le continuous_norm continuous_const).inter ?_
    change IsClosed {z | ∀ w ∉ U, d ≤ ‖z - w‖}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  · intro z hz
    by_contra n
    exact (hz.2 z n).not_gt (by simpa)

/-- Window rescaling at fixed positive amplitude. -/
lemma window_iff (h : ℝ) {v : ℝ} (p : 0 < v) (d : ℕ) :
    (h / v ≤ d ∧ (d : ℝ) < 2*h/v) ↔ (h ≤ v*d ∧ v*d < 2*h) := by
  rw [div_le_iff₀ p, lt_div_iff₀ p, mul_comm _ v]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Lift

/-- For the clearance geometry of Cauchy transport.
Frame caps uniform over all placements and bounded stages. -/
def UniformBallast : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} [Finite I]
    {a : Hour V I} {m : Stage V}, a.AdmissibleStage m →
  ∀ {R : ℝ}, R < m.size →
  ∀ (j : V.J) (N : ℕ) (fr : Kit (V.f j).C ((V.f j).levels N)) (L : ℝ),
    ∃ H > (0:ℝ), ∀ {i : I} (p : a.Choice i) {s : ℂ}, ‖s‖ ≤ R →
      ∀ {z : HyperbolicMarking (V.f j).P (a.place p s)}
        (w : Wharf a p j N z fr) {x y : w.r.T},
        Seaway ((V.f j).P.U (a.place p s)) (w.r.b x) (w.r.b y) L →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Equiv.Perm X),
        Ballast w.r x y L H (w.e.row fr p.σ ρ) (w.e.col fr p.σ ρ)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
