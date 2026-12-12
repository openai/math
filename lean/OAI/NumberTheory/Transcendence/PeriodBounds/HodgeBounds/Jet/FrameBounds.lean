module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Change
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rig
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Packet
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks

/-!
# Using algebraic frames for archimedean steps

*Arithmetic estimates* H.4, K.3.1.

A `Buoy` marks a connected cover via a torsor.
For pure archimedean transport (H), can take an algebraic
model which identifies the cover with the entire
torsor on the punctured line. For arithmetic transport
the torsor is already given and we use a component of
the fiber. The same marking lets us relate the formulas for
steps — via algebraic Taylors or via frames on the
connected covering of the punctured line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open SurfaceMetric MarkedSystems TopologicalSpace Set Equiv

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {A G : Type} [CommRing A] [Group G]
  (C : PuncturedLineData A) (T : Torsor C.B G)

/-- Complex fiber as function space (with the evaluation topology). -/
def sea (a : A →+* ℂ) : Set (T → ℂ) :=
  {f | ∃ x : T →+* ℂ, x.comp (origin C T) = a ∧ ⇑x = f}

structure Buoy (a : A →+* ℂ) (r : Roof p) where
  ι : deck r.b →* G
  mono : Function.Injective ι
  eval : r.T → T →+* ℂ
  base (x) : (eval x).comp (origin C T) = a
  value (x) : eval x (coord C T) = r.b x
  line (z : ℂ) : z ∈ U ↔ ∀ h ∈ C.holes, z ≠ a h
  cont (t : T) : Continuous (fun x => eval x t)
  act (γ : deck r.b) (x : r.T) :
    T.push (ι γ) (eval x) = eval (γ.val x)

namespace Buoy
variable {C T} {a : A →+* ℂ} {r : Roof p} (e : Buoy C T a r)

def into (x : r.T) : sea C T a := ⟨_, e.eval x, e.base x, rfl⟩

/-- The marking identifies a component and deck group. Its translates cover. -/
structure Component : Prop where
  emb : Topology.IsEmbedding e.into
  conn : IsConnected (range e.into)
  clop : IsClopen (range e.into)
  stabilizer (g) (x) : T.push g (e.eval x) ∈ range e.eval ↔ g ∈ range e.ι
  board {x : T →+* ℂ} (hx : x.comp (origin C T) = a) :
    ∃ g y, x = T.push g (e.eval y)
  full (h : Function.Surjective e.ι) : Function.Surjective e.into

variable [Fintype G] (f : Kit C T) (σ : qbar →+* ℂ)

/-- Frame formulas. -/
def row {X : Type} [DecidableEq X] (ρ : G →* Perm X) (x : r.T) :
    Matrix X (f.I × X) ℂ :=
  f.row ρ (price σ (e.eval x))

def col {X : Type} [DecidableEq X] (ρ : G →* Perm X) (x : r.T) :
    Matrix (f.I × X) X ℂ :=
  f.col ρ (price σ (e.eval x))

/-- Dictionary: properties for all representations, using a single badge.
Also explicit agreement of formal and analytic Taylor coefficients. -/
structure Reads (b : Lift.Badge r) : Prop where
  live (x) : Live C T f σ (e.eval x)
  covers {X : Type} [DecidableEq X] [Fintype X] (ρ : G →* Perm X) :
    b.Covers (fun γ => (ρ (e.ι γ)).pmat ℂ) (e.row f σ ρ) (e.col f σ ρ)
  ink_row {X : Type} [DecidableEq X] (ρ : G →* Perm X) (x s) :
    Lift.ink r x s (e.row f σ ρ) =
      f.row ρ (cut C T σ (e.eval x) s)
  ink_col {X : Type} [DecidableEq X] (ρ : G →* Perm X) (x s) :
    Lift.ink r x s (e.col f σ ρ) =
      f.col ρ (cut C T σ (e.eval x) s)

variable {e f σ}

theorem Reads.step {b : Lift.Badge r} (h : e.Reads f σ b)
    {X : Type} [DecidableEq X] [Fintype X] (ρ : G →* Perm X) (x y) (n d m) :
    Jet.step C T f σ ρ (e.eval x) (e.eval y) n d m =
      Lift.step r d m n x y (e.row f σ ρ) (e.col f σ ρ) := by
  simp only [Jet.step, e.value, Lift.step, h.ink_row, h.ink_col]

end Buoy

/-- Deck-equivariant algebraic model of the given connected cover.
The dictionary shows `eval` induces a homeomorphism onto
complex points. -/
structure Harbor (r : Roof p) where
  cage : PuncturedLineData ℂ
  torsor : Torsor cage.B (deck r.b)
  e : Buoy cage torsor (.id _) r
  same : ∀ γ, e.ι γ = γ

/-- Regularity of a marked coordinate function: holomorphic on the
open and finite pole bound on the compactification. -/
def Kept (r : Roof p) (f : r.T → ℂ) : Prop :=
  Hol f ∧ ∃ P : ℕ,
    ∀ (c : Tile r.cap.X) (z), z ∈ c.source →
      let g := Function.extend r.cap.ι f (fun _ => 0) ∘ c
      MeromorphicAt g z ∧ ((-(P : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z

/-- Dictionary claims for complex coverings (and hence for
arithmetic torsors at embeddings). -/
structure Anchorage : Prop where
  component {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p}
    {A G : Type} [CommRing A] [Group G] [Finite G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ}
    (e : Buoy C T a r) : e.Component
  kept {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p}
    {A G : Type} [CommRing A] [Group G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ}
    (e : Buoy C T a r) (σ : qbar →+* ℂ) (l : List (qbar × T)) :
    Kept r (fun x => price σ (e.eval x) l)
  reads {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p}
    {A G : Type} [CommRing A] [Group G] [Fintype G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ}
    (e : Buoy C T a r) {f : Kit C T} {σ : qbar →+* ℂ}
    (h : ∀ x, Live C T f σ (e.eval x)) :
    ∃ b, e.Reads f σ b

/-- Existence of an algebraic model; can use *any* such model. -/
def Harbors : Prop :=
  ∀ {U : Opens ℂ}, (U : Set ℂ)ᶜ.Finite →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} (r : Roof p), Nonempty (Harbor r)

/-- Client-facing: one family of frames for all permutation representations.
In particular exists via Harbor + Square. -/
structure Pier (r : Roof p) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  badge : Lift.Badge r
  row {X : Type} [DecidableEq X] (ρ : deck r.b →* Perm X) (x : r.T) : Matrix X (I × X) ℂ
  col {X : Type} [DecidableEq X] (ρ : deck r.b →* Perm X) (x : r.T) : Matrix (I × X) X ℂ
  covers {X : Type} [DecidableEq X] [Fintype X] (ρ : deck r.b →* Perm X) :
    badge.Covers (fun γ => (ρ γ).pmat ℂ) (row ρ) (col ρ)

attribute [instance] Pier.finite Pier.dec

variable {r : Roof p}

lemma Harbor.surj (h : Anchorage) (M : Harbor r) :
    Function.Surjective M.e.into :=
  (h.component M.e).full fun γ => ⟨γ, M.same γ⟩

lemma Harbor.reads [Fintype (deck r.b)]
    (h : Anchorage) (M : Harbor r) (s : Square M.torsor) :
    ∃ b, M.e.Reads s.kit qbar.subtype b :=
  h.reads M.e fun _ => s.live ..

def Harbor.pier [Fintype (deck r.b)]
    (M : Harbor r) {s : Square M.torsor} {b}
    (reads : M.e.Reads s.kit qbar.subtype b) : Pier r where
  I := s.kit.I
  badge := b
  row := M.e.row s.kit qbar.subtype
  col := M.e.col s.kit qbar.subtype
  covers ρ := by simpa only [M.same] using reads.covers ρ

theorem pier_exists (h : Anchorage) (M : Harbors) (F : SquareFrame)
    (u : (U : Set ℂ)ᶜ.Finite) (r : Roof p) : Nonempty (Pier r) := by
  let := Fintype.ofFinite (deck r.b)
  obtain ⟨L⟩ := M u r
  obtain ⟨s⟩ := F (.id _) L.cage L.torsor
  obtain ⟨b, reads⟩ := L.reads h s
  exact ⟨L.pier reads⟩

/-! ## *Arithmetic estimates* H.8 -/

open Metric Filter
open scoped Matrix.Norms.L2Operator

/-- Lifts aligned on a disk. -/
def Edge (r : Roof p) (x y : r.T) (a : ℝ) : Prop :=
  4 * dist (r.b x).val (r.b y).val ≤ a ∧
    ∃ c > a, ∃ f : ℂ → r.T, ContinuousOn f (ball (r.b y).val c) ∧
      (∀ z ∈ ball (r.b y).val c, (r.b (f z)).val = z) ∧
      f (r.b x).val = x ∧ f (r.b y).val = y

/-- Accuracy at every compact family of disk patches, for all steps
covered by a badge. For the ordinary (non-normalized) step we use
radii between L⁻¹ and L. Only L matters for how large `c₁` has
to be. The prefactor can depend on frame bounds and patches. -/
def EdgeShort : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ᶠ c₁ : ℕ in atTop,
    ∀ {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {p : S → U} {r : Roof p} (b : Lift.Badge r)
      {K : Set (ℂ × ℝ)}, IsCompact K →
      (∀ za ∈ K, closedBall za.1 za.2 ⊆ (U : Set ℂ)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ {x y : r.T} {a}, ((r.b y).val, a) ∈ K → Edge r x y a →
      ∀ (n : Bool), (n = false → L⁻¹ ≤ a ∧ a ≤ L) →
      ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
        {ρ : deck r.b → Matrix X X ℂ} {F : r.T → Matrix X V ℂ} {G : r.T → Matrix V X ℂ},
        b.Covers ρ F G →
      ∀ (d : ℕ), ‖Lift.step r d (c₁*d) n x y F G - 1‖ ≤ C * Real.exp (-(d : ℝ))

/-- Step bounds for endpoints over compacta (L15719, L22293–94). -/
def PierBounds : Prop :=
  ∀ {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p} (b : Lift.Badge r)
    {K : Set ℂ}, IsCompact K → K ⊆ (U : Set ℂ) →
    ∃ C : ℝ, 0 < C ∧
      ∀ {x y : r.T}, (r.b x).val ∈ K → (r.b y).val ∈ K →
      ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
        {ρ : deck r.b → Matrix X X ℂ} {F : r.T → Matrix X V ℂ} {G : r.T → Matrix V X ℂ},
        b.Covers ρ F G →
      ∀ (n : Bool) (d m : ℕ), ‖Lift.step r d m n x y F G‖ ≤ Real.exp (C * (1+d+m))

/-- Applicability with arbitrary lift choices: can relabel
to align (then use Step+Change for general inputs). -/
def EdgeExists : Prop :=
  ∀ {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} (r : Roof p) (x y : r.T) {a : ℝ},
    4 * dist (r.b x).val (r.b y).val ≤ a →
    closedBall (r.b y).val a ⊆ (U : Set ℂ) →
    ∃ (y' : r.T) (γ : deck r.b), γ.val y' = y ∧ r.b y' = r.b y ∧ Edge r x y' a

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

/-! ## Packet bridge -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems SurfaceMetric Equiv Matrix

/-- Compatibility of the evaluation at a marking. -/
def StageLines : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type}
    {a : Hour V I} {m : Stage V}, a.AdmissibleStage m →
    ∀ {i : I} (p : a.Choice i) (j : V.J) (N : ℕ)
      {s : ℂ}, ‖s‖ < m.size → ∀ (v : Bool), (v = false → s = 0) →
      ∀ y, (V.f j).P.base y = a.place p s →
      LinesUp (V.f j).C ((V.f j).levels N) a.b v p.σ ((a.stop p).fr j N y)

variable [Digit] {V : Chapel} {I : Type}
    (a : Hour V I) {i : I} (p : a.Choice i) (j : V.J) (N : ℕ)
    {s : ℂ} (z : HyperbolicMarking (V.f j).P (a.place p s))
    (fr : Kit (V.f j).C ((V.f j).levels N))

structure Wharf where
  r : Roof z.p
  base : V.A →+* ℂ
  e : Buoy (V.f j).C ((V.f j).levels N) base r
  badge : Lift.Badge r
  read : e.Reads fr p.σ badge
  mark (x) : e.eval (r.q x) = (a.stop p).fr j N (z.loft.mark x)
  twist (γ) : e.ι (r.ψ γ) =
    GeneralLinearGroup.map (Int.castRingHom (DigitRing N)) (z.mon (V.f j).brass γ)

variable {a p j N z fr}

/-- Client-facing. -/
theorem Wharf.recipe (d : Wharf a p j N z fr)
    {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Perm X) :
    ∃ (F : d.r.T → Matrix X (fr.I × X) ℂ) (G : d.r.T → Matrix (fr.I × X) X ℂ),
      d.badge.Covers (fun γ => (ρ (d.e.ι γ)).pmat ℂ) F G ∧
      ∀ x y n t m,
        run a p j N fr ρ (z.loft.mark x) (z.loft.mark y) n t m =
          Lift.step d.r t m n (d.r.q x) (d.r.q y) F G := by
  refine ⟨_, _, d.read.covers ρ, fun x y n t m => ?_⟩
  rw [run, ← d.mark, ← d.mark]
  exact d.read.step ρ ..

def Wharves : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} {a : Hour V I} {m : Stage V},
    a.AdmissibleStage m →
    ∀ {i : I} (p : a.Choice i) (j : V.J) (N : ℕ)
      {s : ℂ}, ‖s‖ < m.size → ∀ {v : Bool}, (v = false → s = 0) →
    ∀ (z : HyperbolicMarking (V.f j).P (a.place p s))
      {fr : Kit (V.f j).C ((V.f j).levels N)},
      Ready _ _ fr a.b v →
      Nonempty (Wharf a p j N z fr)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
