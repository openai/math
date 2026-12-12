module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorBasics
public import OAI.Analysis.PermutationMatrix
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Group-algebra frame statements

Register actions and bounds, rectangular diagonal recipe,
invertible square frames on components, field of definition.
-/

/-!
# Frames on registers

A single group-algebra element acts by `beat`. Applying this to
the entries of F and F' gives a row and a column of blocks.
Equivariance, intertwiners (see also FrameProof), trivial augmentation, FF' = 1,
and bounds over ℂ and at a finite place; the bounds are in
terms of scalar coefficient bounds *only*, not dimensions or
multiplicities in the representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

section
variable {R G U : Type} [CommRing R] [Fintype G] [DecidableEq U]

/-- Apply a permutation representation (unbundled here)
to a group-algebra element. -/
def beat (ρ : G → Equiv.Perm U) (f : G → R) : Matrix U U R :=
  ∑ g, f g • (ρ g).pmat R

lemma beat_apply (ρ : G → Equiv.Perm U) (f : G → R) (u v : U) :
    beat ρ f u v = ∑ g, if ρ g v = u then f g else 0 := by
  simp [beat, Matrix.sum_apply, Equiv.pmat_apply', mul_ite, eq_comm]

variable {I : Type}

/-- Block projection. -/
def slot (R : Type) [CommRing R] (I U : Type) [DecidableEq I] [DecidableEq U] (i : I) :
    Matrix U (I × U) R := (1 : Matrix (I × U) (I × U) R).submatrix (Prod.mk i) id

lemma mul_slot [DecidableEq I] [Fintype U] (A : Matrix U U R) (i j : I) (u v : U) :
    (A * slot R I U i) u (j,v) = if i = j then A u v else 0 := by
  by_cases h : i = j <;> simp [slot, Matrix.mul_apply, Matrix.one_apply, h]

lemma slot_mul [DecidableEq I] [Fintype U] (A : Matrix U U R) (i j : I) (u v : U) :
    ((slot R I U i)ᵀ * A) (j,u) v = if i = j then A u v else 0 := by
  rw [← transpose_apply ((slot R I U i)ᵀ * A), transpose_mul, transpose_transpose, mul_slot, transpose_apply]

variable {k : Type} (f : Parts G k) (ρ : G → Equiv.Perm U) (ev : k → R)

lemma Parts.row_apply (u : U) (iv : f.I × U) :
    f.row ρ ev u iv = beat ρ (ev ∘ f.F iv.1) u iv.2 :=
  (beat_apply ..).symm

lemma Parts.col_apply (iu : f.I × U) (v : U) :
    f.col ρ ev iu v = beat ρ (ev ∘ f.F' iu.1) iu.2 v :=
  (beat_apply ..).symm

lemma Parts.row_blocks [Fintype U] :
    f.row ρ ev = ∑ i, beat ρ (ev ∘ f.F i) * slot R _ _ i := by
  ext u ⟨i,v⟩
  simp [Matrix.sum_apply, mul_slot, Parts.row_apply]

lemma Parts.col_blocks [Fintype U] :
    f.col ρ ev = ∑ i, (slot R _ _ i)ᵀ * beat ρ (ev ∘ f.F' i) := by
  ext ⟨i,u⟩ v
  simp [Matrix.sum_apply, slot_mul, Parts.col_apply]

end

/-- Register bounds. Nonarch applies to each scalar matrix entry;
`beat` is exactly one block entry in a row or column of blocks.
Arch also the entire rectangular matrix. -/
structure Meter : Prop where
  finite {K G U : Type} [NormedField K] [IsUltrametricDist K] [Fintype G] [DecidableEq U]
    (ρ : G → Equiv.Perm U) (f : G → K) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ g, ‖f g‖ ≤ c) (u v : U) : ‖beat ρ f u v‖ ≤ c
  arch {G U : Type} [Fintype G] [Fintype U] [DecidableEq U]
    (ρ : G → Equiv.Perm U) (f : G → ℂ) :
    ‖beat ρ f‖ ≤ ∑ g, ‖f g‖
  blocks {G U k : Type} [Fintype G] [Fintype U] [DecidableEq U]
    (f : Parts G k) (ρ : G → Equiv.Perm U) (ev : k → ℂ) :
    ‖f.row ρ ev‖ ≤ (∑ i, ∑ g, ‖ev (f.F i g)‖) ∧
    ‖f.col ρ ev‖ ≤ (∑ i, ∑ g, ‖ev (f.F' i g)‖)
  isometric {U : Type} [Fintype U] [DecidableEq U] (p : Equiv.Perm U) :
      (p.pmat ℂ)ᴴ * p.pmat ℂ = 1

/-- FF'=1, and constant frame for the trivial representation. -/
structure Keys : Prop where
  mul {R G k U : Type} [CommRing R] [Group G] [Fintype G] [Fintype U] [DecidableEq U]
    {f : Parts G k} {ev : k → R}
    (h : f.Sound ev) (ρ : G →* Equiv.Perm U) :
    f.row ρ ev * f.col ρ ev = 1
  trivial {R G k U : Type} [CommRing R] [Group G] [Fintype G] [Fintype U] [DecidableEq U]
    {f : Parts G k} {ev : k → R} (h : f.Sound ev) :
    f.row (fun _ => 1 : G → Equiv.Perm U) ev = slot R _ _ f.mark ∧
    f.col (fun _ => 1 : G → Equiv.Perm U) ev = (slot R _ _ f.mark)ᵀ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# The diagonal recipe for rectangular frames

*Arithmetic estimates* K.3.1, *p-adic Schanuel* "Frames and radii". In `parts`, for index i and g,
use the row coefficient X i g from the diagonal (column: Y i g⁻¹),
modify by the trivial idempotent (demean in g), and append an
entry (constant coefficient |G|⁻¹).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems
open scoped TensorProduct

variable {A G : Type} [CommRing A] [Group G] [Fintype G]

/-- A sum-of-tensors decomposition of the diagonal idempotent. -/
structure Diagonal (T : Torsor A G) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  a : I → T
  b : I → T
  norm : (∑ i, a i * b i) = 1
  support (s : T) :
    ((1 : T) ⊗ₜ[A] s - s ⊗ₜ[A] (1 : T)) * (∑ i, a i ⊗ₜ[A] b i) = 0

attribute [instance] Diagonal.fin Diagonal.dec

namespace Diagonal

variable [Algebra ℚ A] {T : Torsor A G} (d : Diagonal T)

/-- Inverse cardinal. -/
def inv (T : Torsor A G) : T :=
  algebraMap A T (algebraMap ℚ A (Fintype.card G : ℚ)⁻¹)

def X (i : d.I) (g : G) : T := T.act g (d.a i)

def Y (i : d.I) (g : G) : T := inv T * T.act g (d.b i)

def extend (f : d.I → G → T) : Option d.I → G → T
  | none, _ => inv T
  | some i, g => f i g - inv T * ∑ h, f i h

def parts : Parts G T where
  I := Option d.I
  mark := none
  F := d.extend d.X
  F' j g := d.extend d.Y j g⁻¹

open Classical in
structure Laws : Prop where
  /-- Cancellation from the diagonal on pairs of translates. -/
  overlap (g h : G) : ∑ i, T.act g (d.a i) * T.act h (d.b i) = if g = h then 1 else 0
  /-- FF'=1 for the direct formula (prior to augmentation correction). -/
  before (k : G) : ∑ i, ∑ g, d.X i g * d.Y i (k⁻¹ * g) = if k = 1 then 1 else 0
  sound : d.parts.Sound id
  deck (g : G) : d.parts.Deck g id (T.act g⁻¹)

variable {C : PuncturedLineData A} {F : Torsor C.B G}

def kit (d : Diagonal F) : Kit C F :=
  d.parts.map (fun x ↦ [(1, x)])

end Diagonal

/-- The literal recipe and frame laws; and their use in arithmetic kits.
The countability hypothesis is for interpreting the `Torsor` property. -/
structure DiagonalFrame : Prop where
  diag {A G : Type} [CommRing A] [Group G] (T : Torsor A G) : Nonempty (Diagonal T)
  laws {A G : Type} [CommRing A] [Algebra ℚ A] [Countable A] [Group G] [Fintype G]
    {T : Torsor A G} (d : Diagonal T) : d.Laws
  ready {A G : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Group G] [Fintype G]
    {C : PuncturedLineData A} {T : Torsor C.B G} (d : Diagonal T) (b : A →+* qbar) :
    Ready C T d.kit b true

lemma DiagonalFrame.exists_kit [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (h : DiagonalFrame) (C : PuncturedLineData A) (T : Torsor C.B G) :
    ∃ f : Kit C T, (∃ d : Diagonal T, d.kit = f) ∧ ∀ b, Ready C T f b true := by
  obtain ⟨d⟩ := h.diag T
  exact ⟨_, ⟨d, rfl⟩, h.ready d⟩

namespace Parts

variable {k R S : Type} [Semiring R] [Semiring S]
variable {f : Parts G k}

lemma Sound.map {ev : k → R} (h : f.Sound ev) (φ : R →+* S) :
    f.Sound (φ ∘ ev) where
  prod i := by
    classical
    simpa only [Function.comp_apply, map_sum, map_mul, apply_ite φ, map_one, map_zero] using
      congrArg φ (h.prod i)
  aug i := by
    simpa only [Function.comp_apply, map_sum, apply_ite φ, map_one, map_zero] using
      congrArg φ (h.aug i)
  aug' i := by
    simpa only [Function.comp_apply, map_sum, apply_ite φ, map_one, map_zero] using
      congrArg φ (h.aug' i)

omit [Fintype G] [Semiring R] [Semiring S] in
lemma Deck.map {g} {a b : k → R} (h : f.Deck g a b) (φ : R → S) :
    f.Deck g (φ ∘ a) (φ ∘ b) :=
  ⟨fun i j ↦ congrArg φ (h.row i j), fun i j ↦ congrArg φ (h.col i j)⟩

lemma map_sound_iff {I : Type} (v : k → I) (ev : I → R) :
    (f.map v).Sound ev ↔ f.Sound (ev ∘ v) :=
  ⟨fun h ↦ ⟨h.prod, h.aug, h.aug'⟩, fun h ↦ ⟨h.prod, h.aug, h.aug'⟩⟩

omit [Fintype G] [Semiring R] in
lemma map_deck_iff {I : Type} (v : k → I) (g) (a b : I → R) :
    (f.map v).Deck g a b ↔ f.Deck g (a ∘ v) (b ∘ v) :=
  ⟨fun h ↦ ⟨h.row, h.col⟩, fun h ↦ ⟨h.row, h.col⟩⟩

end Parts

lemma Diagonal.Laws.ready [Algebra ℚ A] {C : PuncturedLineData A} {T : Torsor C.B G}
    {d : Diagonal T} (h : d.Laws) (b : A →+* qbar) :
    Ready C T d.kit b true := by
  intro R _ σ x _
  have ev (y : T →+* R) : price σ y ∘ (fun u ↦ [(1, u)]) = y := by
    ext; simp [price]
  simp only [Diagonal.kit, Parts.map_sound_iff, Parts.map_deck_iff, ev]
  exact ⟨h.sound.map x, fun g ↦ (h.deck g).map x⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Square frames and geometric components

*Arithmetic estimates* H.4, H.6 (in particular L15983–90).
Work at a fiber of a family of torsors.
`Island` gives the arithmetic interpretation of component:
clopen idempotent on the qbar fiber, connected after complex
evaluation, and itself a finite étale torsor for the stabilizer.
`Island.Carries` uses square regular frames *on* that component,
in the common Kit syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems

variable {A G R : Type} [CommRing A] [Group G] [CommRing R]

open Classical in
/-- Group-algebra frame, square case. Coordinates are regular
functions in the coordinate ring itself. -/
structure Square {A : Type} [CommRing A] {G : Type} [Group G] [Fintype G]
    (T : Torsor A G) where
  F : G → T
  F' : G → T
  prod (h : G) : ∑ g, F g * F' (g⁻¹ * h) = if h = 1 then 1 else 0
  prod' (h : G) : ∑ g, F' g * F (g⁻¹ * h) = if h = 1 then 1 else 0
  aug : ∑ g, F g = 1
  aug' : ∑ g, F' g = 1
  deck (g h : G) : T.act g⁻¹ (F h) = F (g⁻¹ * h)
  deck' (g h : G) : T.act g⁻¹ (F' h) = F' (h * g)

/-- Regular square frames exist in characteristic zero over
algebraically closed constants admitting a complex embedding.
(The embedding is for interpreting the `Torsor` hypothesis.) -/
def SquareFrame : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k],
    (k →+* ℂ) → ∀ (C : PuncturedLineData k) {G : Type} [Group G] [Fintype G]
    (T : Torsor C.B G), Nonempty (Square T)

variable (C : PuncturedLineData A) (T : Torsor C.B G) (b : A →+* qbar)

structure Island where
  H : Subgroup G
  [fin : Fintype H]
  lamp : List (qbar × T)
  F : Torsor (C.map b).B H
  inc : T →+* F

attribute [instance] Island.fin

namespace Island

variable {C T b} (z : Island C T b)

/-- Regular function at the fiber (an explicit finite
linear combination, intended idempotent) evaluated at x. -/
def test (σ : qbar →+* R) (x : T →+* R) : R :=
  price σ x z.lamp

/-- Belongs to the component. -/
def On (σ : qbar →+* R) (x : T →+* R) : Prop :=
  z.test σ x = 1

/-- Scalar inclusion. -/
def root : qbar →+* z.F :=
  origin (C.map b) z.F

variable [Algebra ℚ A]

/-- Complex point set of the fiber. Function topology. -/
def sky (C : PuncturedLineData A) (T : Torsor C.B G) (b : A →+* qbar)
    (σ : qbar →+* ℂ) : Set (T → ℂ) :=
  {f | ∃ x : T →+* ℂ, ⇑x = f ∧ LinesUp C T b false σ x}

def spot (σ : qbar →+* ℂ) : Set (sky C T b σ) :=
  {x | price σ x.val z.lamp = 1}

/-- Component conditions. In particular inc realizes the slice:
its source point (universal point valued in z.F) lies on,
and every point on (over any ring) factors uniquely through it. -/
structure Good : Prop where
  base (r : C.B) :
    z.inc (algebraMap C.B T r) =
      algebraMap (C.map b).B z.F (C.mapB b r)
  deck (g : z.H) (u : T) : z.F.act g (z.inc u) = z.inc (T.act g u)
  lit : z.On z.root z.inc
  factors {R : Type} [CommRing R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) (light : z.On σ x) :
      ∃! y : z.F →+* R, y.comp z.root = σ ∧ y.comp z.inc = x
  idem {R : Type} [CommRing R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) : IsIdempotentElem (z.test σ x)
  span (r : z.F) : ∃ l, price z.root z.inc l = r
  stay {R : Type} [CommRing R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) (g : z.H) :
      z.test σ (T.push g x) = z.test σ x
  out {R : Type} [CommRing R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) {g} (hg : g ∉ z.H) :
      z.test σ (T.push g x) * z.test σ x = 0
  board {R : Type} [CommRing R] [IsDomain R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) : ∃ g, z.On σ (T.push g x)
  arch (σ : qbar →+* ℂ) : IsConnected (z.spot σ) ∧ IsClopen (z.spot σ)

variable [Fintype G]

/-- Kit implementing the chosen square frame. -/
structure Flies (s : Square z.F) (f : Kit C T) : Prop where
  ready : Ready C T f b false
  single : Subsingleton f.I
  on (g : z.H) :
    price z.root z.inc (f.F f.mark g) = s.F g ∧
    price z.root z.inc (f.F' f.mark g) = s.F' g
  off {g} (h : g ∉ z.H) :
    price z.root z.inc (f.F f.mark g) = 0 ∧
    price z.root z.inc (f.F' f.mark g) = 0

/-- Valid component choice and square frame. -/
def Carries (f : Kit C T) : Prop :=
  z.Good ∧ ∃ s, z.Flies s f

end Island

structure Islands : Prop where
  through {A : Type} [CommRing A] [Algebra ℚ A] (C : PuncturedLineData A)
    {G : Type} [Group G] [Fintype G] (T : Torsor C.B G) (b : A →+* qbar)
    {R : Type} [CommRing R] [IsDomain R] {σ : qbar →+* R} {x : T →+* R}
    (hx : LinesUp C T b false σ x) :
    ∃ z : Island C T b, z.Good ∧ z.On σ x
  induce {A : Type} [CommRing A] [Algebra ℚ A] {C : PuncturedLineData A}
    {G : Type} [Group G] [Fintype G] {T : Torsor C.B G} {b : A →+* qbar}
    {z : Island C T b} (hz : z.Good) (s : Square z.F) :
    ∃ f, z.Flies s f

lemma Islands.exists_kit [Algebra ℚ A] [Fintype G] [IsDomain R]
    (hi : Islands) (hs : SquareFrame)
    {σ : qbar →+* R} {x : T →+* R} (hx : LinesUp C T b false σ x) :
    ∃ f, Ready C T f b false ∧ ∃ z : Island C T b, z.On σ x ∧ z.Carries f := by
  obtain ⟨z, hz, hx⟩ := hi.through C T b hx
  obtain ⟨s⟩ := hs qbar.subtype (C.map b) z.F
  obtain ⟨f, h⟩ := hi.induce hz s
  exact ⟨f, h.ready, z, hx, hz, s, h⟩

lemma Islands.exists_good [Algebra ℚ A] [Fintype G] (hi : Islands) :
    ∃ z : Island C T b, z.Good := by
  let σ := qbar.subtype
  obtain ⟨x⟩ := T.nonempty (σ.comp (b.comp C.retraction))
  have hx : LinesUp C T b false σ x.toRingHom := by
    intro a _
    simp [origin]
  obtain ⟨z, h, -⟩ := hi.through _ _ _ hx
  exact ⟨z, h⟩

namespace Island

variable {C T b} {z : Island C T b} {σ : qbar →+* R} {x : T →+* R}

lemma On.map {S : Type} [CommRing S] (h : z.On σ x) (φ : R →+* S) :
    z.On (φ.comp σ) (φ.comp x) := by
  rw [On, test, RingHom.coe_comp, ← price_map, show price σ x z.lamp = 1 from h, map_one]

variable [Algebra ℚ A]

lemma Good.line (g : z.Good) : LinesUp C T b false z.root z.inc := by
  intro u _
  rw [origin, RingHom.comp_apply, g.base, C.mapB_base]; rfl

open PowerSeries in
lemma Good.slide_on (g : z.Good) (hx : LinesUp C T b false σ x) (h : z.On σ x)
    (δ : R) : z.On (PowerSeries.C.comp σ) (slide C T x δ) := by
  have h' : IsUnit (z.test (PowerSeries.C.comp σ) (slide C T x δ)) := by
    rw [isUnit_iff_constantCoeff, test, price_map, ← RingHom.comp_assoc, constantCoeff_comp_C,
      RingHom.id_comp, show constantCoeff ∘ slide C T x δ = x from funext fun _ ↦ constant_slide ..,
      show price σ x z.lamp = 1 from h]
    exact isUnit_one
  exact h'.mul_left_cancel ((g.idem (hx.slide δ)).trans (mul_one _).symm)

lemma Good.push_iff [Nontrivial R] (g : z.Good) (hx : LinesUp C T b false σ x)
    (h : z.On σ x) (u : G) : z.On σ (T.push u x) ↔ u ∈ z.H := by
  unfold On at *
  refine ⟨fun h' ↦ ?_, fun hu ↦ (g.stay hx ⟨u, hu⟩).trans h⟩
  by_contra hu
  have := g.out hx hu
  rw [h', h, one_mul] at this
  exact one_ne_zero this

lemma Good.coord (g : z.Good) : z.inc (Jet.coord C T) = Jet.coord (C.map b) z.F := by
  rw [Jet.coord, g.base, C.mapB_w]; rfl

lemma Good.slide_inc (g : z.Good) (y : z.F →+* R) (δ : R) :
    (slide (C.map b) z.F y δ).comp z.inc = slide C T (y.comp z.inc) δ := by
  apply IsSlide.eq_slide
  constructor
  · exact fun _ ↦ constant_slide ..
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, g.line _ (by simp)]
    exact slide_origin ..
  · rw [RingHom.comp_apply, RingHom.comp_apply, g.coord, slide_coord]

variable [Fintype G] {s : Square z.F} {f : Kit C T}

/-- Evaluation on the slice. -/
lemma Flies.restrict (h : z.Flies s f) (y : z.F →+* R)
    (i : f.I) (g : z.H) :
    price (y.comp z.root) (y.comp z.inc) (f.F i g) = y (s.F g) ∧
    price (y.comp z.root) (y.comp z.inc) (f.F' i g) = y (s.F' g) := by
  let := h.single
  rw [Subsingleton.elim i f.mark, RingHom.coe_comp, ← price_map, ← price_map,
      (h.on g).1, (h.on g).2]
  exact ⟨rfl, rfl⟩

lemma Flies.support (h : z.Flies s f) (y : z.F →+* R)
    (i : f.I) {g} (hg : g ∉ z.H) :
    price (y.comp z.root) (y.comp z.inc) (f.F i g) = 0 ∧
    price (y.comp z.root) (y.comp z.inc) (f.F' i g) = 0 := by
  let := h.single
  rw [Subsingleton.elim i f.mark, RingHom.coe_comp, ← price_map, ← price_map,
      (h.off hg).1, (h.off hg).2, map_zero]
  exact ⟨rfl, rfl⟩

end Island

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Fields of definition

A finite extension suffices for the chosen component and deck action
and frame, and to split the group algebra (*Arithmetic estimates* H4a, H6b).
* Component on a fiber of the full affine torsor: a defining
  equation (lamp = 1). Descends visibly: a `List` recipe in the
  coordinate functions, with algebraic number coefficients. We
  also give an explicit law over fields containing them — idempotent,
  preserved by the stabilizer — corroborating field of definition
  for the deck action (full group action restricted).
* Frame: similarly recipes, so defined over a finite extension.
* Splitting as algebra, explicitly over fields meeting a finite demand.

Coordinate ring of the component: restriction to lamp = 1.
We know this is the right component because we check on qbar base
change (`Island.Good`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems

variable {A G K : Type} [CommRing A] [Group G] [Field K]

open scoped MonoidAlgebra

/-- Matrix product splitting of finite group algebra. -/
def Split (G K : Type) [Group G] [Field K] : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
    Nonempty (K[G] ≃ₐ[K] (∀ i, Matrix (Fin (d i)) (Fin (d i)) K))

def low {I R : Type} [CommRing R]
    (σ : K →+* R) (x : I → R) (l : List (K × I)) : R :=
  (l.map fun p => σ p.1 * x p.2).sum

variable {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar}

/-- Defining equation lifted down, still idempotent and preserved
by the deck subgroup (on points of the fiber over any algebra). -/
def Island.Over (z : Island C T b) (φ : K →+* qbar) : Prop :=
  ∃ l : List (K × T), l.map (Prod.map φ id) = z.lamp ∧
    ∀ b' : A →+* K, φ.comp b' = b →
    ∀ {R : Type} [CommRing R] (σ : K →+* R) (x : T →+* R),
    x.comp (origin C T) = σ.comp b' →
    IsIdempotentElem (low σ x l) ∧
      ∀ g : z.H, low σ (T.push g x) l = low σ x l

structure Treasury : Prop where
  split (G : Type) [Group G] [Finite G] :
    ∃ s : Finset qbar, ∀ {K : Type} [Field K] (φ : K →+* qbar),
      (∀ a ∈ s, a ∈ Set.range φ) → Split G K
  over {A G : Type} [CommRing A] [Algebra ℚ A] [Group G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar} {z : Island C T b}
    (g : z.Good) {K : Type} [Field K] (φ : K →+* qbar)
    (h : ∀ p ∈ z.lamp, p.1 ∈ Set.range φ) : z.Over φ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end
