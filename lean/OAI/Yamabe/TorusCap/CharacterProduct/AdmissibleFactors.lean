module

public import OAI.Yamabe.TorusCap.WallGuard
public import OAI.Yamabe.Degree.ComplexDegree
public import OAI.Yamabe.TorusCap.DivisorCharacter
public import OAI.Yamabe.Degree.FiniteRows
public import OAI.Yamabe.TorusCap.CharacterProduct.Elementary
import OAI.Yamabe.Degree.IsolatingZeros
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.Degree.FamilyContinuity

/-!
Scalar observables for the boundary modes associated to a string of weights.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem WallGuard.isolatedFamilyAt {T : Set X} (hd : WallGuard a T A)
    {P : Type} [TopologicalSpace P] {f : P → X → Y}
    (he : ∀ p, Equivariant a b (f p)) (hc : Continuous (Function.uncurry f))
    (ht : ∀ p x, f p x = 0 → x ∈ T) (p : P) :
    IsolatedFamilyAt a f (fun q => zeros (f q) A) p := by
  have hz : (fun q => zeros (f q) A) = (fun q => zeros (f q) (A ∩ T)) := by
    funext q
    exact Set.Subset.antisymm
      (fun x hx => ⟨⟨hx.1, ht q x hx.2⟩, hx.2⟩)
      (fun _ hx => ⟨hx.1.1, hx.2⟩)
  rw [hz]
  refine isolatedFamilyAt_zeros (K := fun _ => A ∩ T) he hc hd.stable hd.free
    (UpperCompact.const p hd.compact) ?_
  intro x hx _
  filter_upwards [continuousAt_snd.eventually (hd.isol x hx)] with w hw
  intro h
  exact ⟨hw (ht _ _ h), ht _ _ h⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem WallGuard.isolatedLocus {T : Set X} (hd : WallGuard a T A)
    (hg : FredholmEquation a b f i)
    (ht : ∀ x, f x = 0 → x ∈ T) :
    IsolatedLocus a f (zeros f A) :=
  (hd.isolatedFamilyAt (f := fun _ => f) (fun _ => hg.equiv)
    (hg.sm.continuous.comp continuous_snd) (fun _ => ht) (0 : ℝ)).toIsolatedLocus

namespace CharacterProduct

structure DegreeProblem (a : AffineAction G X) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] where
  representation : SmoothRepresentation G Y
  equation : X → Y
  constraintSet : Set X
  region : Set X
  exists_index : ∃ i, FredholmEquation a representation equation i
  guard : WallGuard a constraintSet region
  jg : ComplexStructure (Lie G)
  jx : ComplexStructure X
  jy : ComplexStructure Y
  symbol : EssentiallyComplexSymbol a equation jg jx jy

namespace DegreeProblem

variable (F : DegreeProblem a Y)

/-- Forces the constraint. -/
def ContainsZeros : Prop := ∀ x, F.equation x = 0 → x ∈ F.constraintSet

def absoluteDegree? : ℤ :=
  complexDegree a F.representation F.equation (zeros F.equation F.region) F.jg F.jx F.jy

omit [CompleteSpace X] in
theorem isolatedLocus (ht : F.ContainsZeros) : IsolatedLocus a F.equation
    (zeros F.equation F.region) :=
  F.guard.isolatedLocus F.exists_index.choose_spec ht

theorem natAbs (ht : F.ContainsZeros) :
    F.absoluteDegree?.natAbs = (absDegree? a F.representation F.equation (zeros F.equation F.region)).getD 0 :=
  complexDegree_natAbs (F.isolatedLocus ht) F.symbol

theorem post {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    {b' : SmoothRepresentation G Y'} {f' : X → Y'} {j' : ComplexStructure Y'}
    (ht : F.ContainsZeros) (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (F.representation.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (F.equation x) = f' x) (hj : ∀ y, e (F.jy y) = j' (e y)) :
    F.absoluteDegree? = complexDegree a b' f' (zeros f' F.region) F.jg F.jx j' :=
  complexDegree_zeros_post F.exists_index.choose_spec (F.isolatedLocus ht) e he hf F.symbol hj

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]
variable (j : ComplexStructure V)

def row (c : SmoothRepresentation G V) (r : X → V) (he : Equivariant a c r) (hs : ContDiff ℝ ∞ r) :
    DegreeProblem a (Y × V) where
  representation := F.representation.prod c
  equation x := (F.equation x, r x)
  constraintSet := F.constraintSet
  region := F.region
  exists_index := ⟨_, F.exists_index.choose_spec.add_row he hs⟩
  guard := F.guard
  jg := F.jg
  jx := F.jx
  jy := F.jy.prod j
  symbol := F.symbol.row F.exists_index.choose_spec.sm hs j

theorem row_test (c : SmoothRepresentation G V) (r : X → V)
    (he : Equivariant a c r) (hs : ContDiff ℝ ∞ r)
    (h : ∀ x, F.equation x = 0 → r x = 0 → x ∈ F.constraintSet) :
    (F.row j c r he hs).ContainsZeros :=
  fun x hx => h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

/-- Degree after appending rows, not bundling smoothness/equivariance proofs. -/
def rowDeg (c : SmoothRepresentation G V) (r : X → V) : ℤ :=
  let f := fun x => (F.equation x, r x)
  complexDegree a (F.representation.prod c) f (zeros f F.region) F.jg F.jx (F.jy.prod j)

theorem row_family {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {c : SmoothRepresentation G V} (r : P → X → V)
    (he : ∀ p, Equivariant a c (r p))
    (hs : ∀ p x, SmoothFamilyAt r p x)
    (ht : ∀ p x, F.equation x = 0 → r p x = 0 → x ∈ F.constraintSet)
    (p q : P) :
    F.rowDeg j c (r p) = F.rowDeg j c (r q) := by
  let g (t : P) (x : X) := (F.equation x, r t x)
  obtain ⟨i, hi⟩ := F.exists_index
  have sm (t : P) : ContDiff ℝ ∞ (r t) :=
    contDiff_iff_contDiffAt.mpr fun x => (hs t x).1
  have hg (t : P) : ∃ i', FredholmEquation a (F.representation.prod c) (g t) i' :=
    ⟨_, hi.add_row (he t) (sm t)⟩
  have hc (t : P) (x : X) : SmoothFamilyAt g t x := by
    have h₁ : SmoothFamilyNear (fun _ => F.equation) t x :=
      .const_param t (Eventually.of_forall fun _ => hi.sm.contDiffAt)
    have h₂ : SmoothFamilyNear r t x := Eventually.of_forall fun _ => hs _ _
    exact (h₁.prodMk h₂).point
  exact complexDegree_family hg hc
    (F.guard.isolatedFamilyAt (fun t => (hg t).choose_spec.equiv)
      (continuous_iff_continuousAt.mpr fun _ => (hc _ _).2.1)
      fun t x hx => ht t x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
    (fun t => F.symbol.row hi.sm (sm t) j) p q

/-- For a linear homotopy of added rows: as long as we have valid tests on the
whole segment, the degrees match. -/
theorem row_segment {c : SmoothRepresentation G V} (r s : X → V)
    (er : Equivariant a c r) (sr : ContDiff ℝ ∞ r)
    (es : Equivariant a c s) (ss : ContDiff ℝ ∞ s)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      F.equation x = 0 → (1 - t) • r x + t • s x = 0 → x ∈ F.constraintSet) :
    F.rowDeg j c r = F.rowDeg j c s := by
  let m (t : ℝ) (x : X) := (1 - t) • r x + t • s x
  have e (t : ℝ) : Equivariant a c (m t) := by
    intro g x
    dsimp only [m]
    rw [er g x, es g x, map_add, map_smul, map_smul]
  have sm : ContDiff ℝ ∞ (Function.uncurry m) :=
    ((contDiff_const.sub contDiff_fst).smul (sr.comp contDiff_snd)).add
      (contDiff_fst.smul (ss.comp contDiff_snd))
  have hc (t : ℝ) (x : X) : SmoothFamilyAt m t x := .of_contDiffAt sm.contDiffAt
  have h := F.row_family j (fun t : unitInterval => m t) (fun t => e t)
    (fun t x => (hc t x).comp_param continuous_subtype_val.continuousAt)
    (fun t => ht t t.property) 0 1
  change F.rowDeg j c (m 0) = F.rowDeg j c (m 1) at h
  rw [← show m 0 = r by funext x; simp [m],
      ← show m 1 = s by funext x; simp [m]]
  exact h

end
end DegreeProblem

/-- Row transforming by a character. Give the row a complex structure. -/
structure Line (a : AffineAction G X) where
  χ : G →G Circle
  r : X → ℂ
  sm : ContDiff ℝ ∞ r
  act : ∀ g x, r (a.act g x) = ↑(χ g) * r x
  j : ComplexStructure ℂ
  unit : j = ComplexStructure.I ∨ j = -ComplexStructure.I

def Line.rep (z : Line a) := characterRepresentation z.χ

omit [LieGroup G] [CompleteSpace X] in
theorem Line.lin (z : Line a) (g : G) (w : ℂ) :
    z.rep.lin g w = ↑(z.χ g) * w :=
  characterRepresentation_lin ..

omit [LieGroup G] [CompleteSpace X] in
theorem Line.equiv (z : Line a) : Equivariant a z.rep z.r := by
  intro g x
  rw [z.lin, z.act]

def DegreeProblem.line (F : DegreeProblem a Y) (z : Line a) : DegreeProblem a (Y × ℂ) :=
  F.row z.j z.rep z.r z.equiv z.sm

theorem DegreeProblem.line_test (F : DegreeProblem a Y) (z : Line a)
    (h : ∀ x, F.equation x = 0 → z.r x = 0 → x ∈ F.constraintSet) :
    (F.line z).ContainsZeros :=
  F.row_test _ _ _ _ _ h

variable {n : ℕ}

def band (d : Fin n → Line a) (x : X) : Fin n → ℂ :=
  fun j => (d j).r x

omit [LieGroup G] [CompleteSpace X] in
theorem band_smooth (d : Fin n → Line a) : ContDiff ℝ ∞ (band d) :=
  contDiff_pi.mpr fun j => (d j).sm

def bandStructure (d : Fin n → Line a) : ComplexStructure (Fin n → ℂ) :=
  ComplexStructure.pi (fun i => (d i).j)

def bandRep (d : Fin n → Line a) : SmoothRepresentation G (Fin n → ℂ) :=
  diagonalRepresentation (fun j => (d j).χ)

omit [LieGroup G] [CompleteSpace X] in
theorem bandRep_lin (d : Fin n → Line a) (g : G) (w : Fin n → ℂ) (j : Fin n) :
    (bandRep d).lin g w j = ↑((d j).χ g) * w j :=
  diagonalRepresentation_lin ..

omit [LieGroup G] [CompleteSpace X] in
theorem band_equiv (d : Fin n → Line a) : Equivariant a (bandRep d) (band d) := by
  intro g x
  funext j
  rw [bandRep_lin]
  exact (d j).act ..

namespace DegreeProblem

variable (F : DegreeProblem a Y)

def slot (d : Fin n → Line a) : DegreeProblem a (Y × (Fin n → ℂ)) :=
  F.row (bandStructure d) (bandRep d) (band d) (band_equiv d) (band_smooth d)

/-- Problem from a slot and an additional line. -/
def close (d : Fin n → Line a) (z : Line a) : DegreeProblem a (Target Y n) :=
  (F.slot d).line z

theorem close_test (d : Fin n → Line a) (z : Line a)
    (h : ∀ x, F.equation x = 0 → band d x = 0 → z.r x = 0 → x ∈ F.constraintSet) :
    (F.close d z).ContainsZeros :=
  (F.slot d).line_test z fun x hx =>
    h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

theorem close_lin (d : Fin n → Line a) (z : Line a) (g : G) (w : Target Y n) :
    (F.close d z).representation.lin g w =
    ((F.representation.lin g w.1.1, (bandRep d).lin g w.1.2), z.rep.lin g w.2) :=
  rfl

theorem close_jy (d : Fin n → Line a) (z : Line a) (w : Target Y n) :
    (F.close d z).jy w =
    ((F.jy w.1.1, fun i => (d i).j (w.1.2 i)), z.j w.2) :=
  rfl

/-- Swap last row across an edge of the string, preserving degree. -/
theorem deg_swap (d d' : Fin n → Line a) (j : Fin n)
    (h : ∀ i, i ≠ j → d i = d' i)
    (ht : (F.close d (d' j)).ContainsZeros) :
    (F.close d (d' j)).absoluteDegree? = (F.close d' (d j)).absoluteDegree? := by
  apply (F.close d (d' j)).post (b' := (F.close d' (d j)).representation)
    (f' := (F.close d' (d j)).equation) (j' := (F.close d' (d j)).jy) ht (swap j)
  · intro g w
    rw [close_lin, close_lin]
    apply swap_eq
    · rfl
    · intro i hi
      dsimp only
      rw [bandRep_lin, bandRep_lin, h i hi, swap_coord j w hi]
    · dsimp only
      rw [Line.lin, bandRep_lin, swap_coord_j]
    · dsimp only
      rw [bandRep_lin, Line.lin, swap_last]
  · intro x
    refine swap_eq j _ _ rfl (fun i hi => ?_) rfl rfl
    change (d i).r x = (d' i).r x
    rw [h i hi]
  · intro w
    rw [close_jy, close_jy]
    refine swap_eq j _ _ rfl (fun i hi => ?_) ?_ rfl
    · dsimp only
      rw [h i hi, swap_coord j w hi]
    · dsimp only
      rw [swap_coord_j]

end DegreeProblem
end CharacterProduct
end Yamabe.TorusCap

end

end

end OAI
