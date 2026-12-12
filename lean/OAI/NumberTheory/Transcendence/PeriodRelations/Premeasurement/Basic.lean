module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShines
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Scene for a geometric measurement

We lift the geometric **premeasurement** construction of `One/M` to
general subfields of ℂ and families. This supports Paper 2 (absolute or
relative over an extra parameter), Paper 3 (algorithms).

This file: scene (similar to `MumfordTate.M.Stage` but
without compactified/logarithmic data, over more general base, and not
yet anchored); Betti cohomology; monodromy; source of a distinguished
class from the cusp. For the flag conditions of a measurement and the
main generic existence interface see `Test`, `Existence`.

Code based on the old modules especially `One/M/Mark/Shines`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial MumfordTate.M Betti Curves

/-! ## Lines and probes -/

variable {A : Type} [CommRing A]
section
variable (s : A →+* ℂ)

/-- Complex point on affine line. -/
abbrev point (z : ℂ) : (Sp A[X]).pt ℂ :=
  Sp.pt (eval₂RingHom s z)

open Analytic in
lemma holAt_point (z : ℂ) :
    HolAt (point s) z := by
  let := s.toAlgebra
  exact Sp.regAt_pt_iff.mpr (regAt_pi'.mpr <| Filter.Eventually.of_forall fun _ p =>
    holAt_of_analyticAt (analyticAt_id.aeval_polynomial p))

lemma continuous_point : Continuous (point s) :=
  continuous_iff_continuousAt.mpr fun z => (holAt_point s z).continuousAt

/-- Probe by the standard parameter on a region. -/
def probe (U : Set ℂ) : C(U, (Sp A[X]).pt ℂ) :=
  ⟨fun z => point s z, (continuous_point s).comp continuous_subtype_val⟩

lemma probe_apply (U : Set ℂ) (z) : probe s U z = point s z := rfl

lemma point_eval (z : A) :
    (Sp.map (evalRingHom z)).pt (Sp.pt s) = point s (s z) := by
  rw [point, Sp.map_pt, Sp.toRingHom_pt]
  congr 1
  exact Polynomial.ringHom_ext (by simp) (by simp)

/-! ## Betti marking at the center fiber -/

section Spark

lemma support_zero (Y : SFT (Sp A[X])) (x : Y.pt (point s 0)) :
    x.1.support ∈ zeroFiber Y := by
  change X ∈ (Y.π x.1.support).asIdeal
  rw [← Scheme.pt.support_pt, x.2]
  apply not_not.mp
  intro e
  exact (Sp.complex_support_mem (point s 0) X).mp e (by simp [point])

def anCenter : SFT.anFunctor (point s 0) ⟶ centerSpace A :=
  toCenter (F := 𝟭 _) (anSupport _) (support_zero s)

variable {ι : Type} {F : Cube ι ⥤ SFT (Sp A[X])} {r : ℕ} (b : Beacon F r)

def anShell : CubeShell r (F ⋙ SFT.anFunctor (point s 0)) :=
  b.center.pullback (Functor.whiskerLeft F (anCenter s))

lemma anShell_face (i) :
    (anShell s b).shell.face i = {x | x.1.support ∈ b.face i} := rfl

variable [LinearOrder ι] [Fintype ι]
variable {R T : Type} [CommRing R] [CommRing T]
variable {U V : Set ℂ}

def Spark (x : (Cube.cell F).HB (point s 0) R r) : Prop :=
  (anShell s b).IsMark (cochains R) (constClass Unit (1 : R))
    (onCube F (via (SFT.anFunctor (point s 0)) R) r x)

/-- A class on a region specializing to the spark. -/
def Shines (hU : 0 ∈ U) (x : (Cube.cell F).probeB (probe s U) R r) : Prop :=
  Spark s b ((Cube.cell F).evB R r (probe s U) ⟨0, hU⟩ rfl x)

variable {s b}

lemma Spark.post {x : (Cube.cell F).HB (point s 0) R r}
    (h : Spark s b x) (f : R →+* T) :
    Spark s b ((Cube.cell F).postS (SFT.anFunctor (point s 0)) r f.toAddMonoidHom x) := by
  unfold Spark at h ⊢
  rw [Cell.postS_apply, onCube_nat]
  let u : Cx.NatX (cochains R) (cochains T) := viaPost (𝟭 _) f.toAddMonoidHom
  have hu : (Shell.atSpace u Unit).H 0 (constClass Unit (1 : R)) =
      constClass Unit (1 : T) := by
    change (Betti.post Unit f.toAddMonoidHom).H 0 _ = _
    rw [post_constClass]
    exact congrArg (constClass Unit) (map_one f)
  exact h.post u hu

variable {hU : 0 ∈ U} {x : (Cube.cell F).probeB (probe s U) R r}

lemma Shines.post (h : Shines s b hU x) (f : R →+* T) :
    Shines s b hU ((Cube.cell F).postS (SFT.anProbe (probe s U)) r f.toAddMonoidHom x) := by
  unfold Shines
  rw [← Cell.postS_evB]
  exact Spark.post h f

lemma Shines.res (h : Shines s b hU x) (hV : 0 ∈ V) (i : V ⊆ U) :
    Shines s b hV ((Cube.cell F).resB R r (probe s V) (probe s U)
      (ContinuousMap.inclusion i) (fun _ => rfl) x) := by
  unfold Shines
  erw [Cell.evB_resB]
  exact h

end Spark
end

/-! ## Scene -/

/-- Base geometry of measurement. Cube of projective schemes on the
line, smooth off finitely many fibers; beacon at zero. -/
structure Scene (n r : ℕ) (A : Type) [CommRing A] where
  F : Cube (Fin n) ⥤ SchFT A[X]
  beacon : Beacon F r
  d : A[X]
  coeff_zero : d.coeff 0 = 0
  coeff_one : d.coeff 1 = 1
  sep : d.Separable
  leading : IsUnit d.leadingCoeff
  projective (j) : IsProjective (F.obj j).π
  smoothAt (j) (x : (F.obj j).X) :
    d ∉ ((F.obj j).π x).asIdeal → (F.obj j).π.SmoothAt x

namespace Scene
variable {n r : ℕ} (S : Scene n r A) (s : A →+* ℂ)

lemma ne [Nontrivial A] : S.d ≠ 0 := by
  intro h
  have := S.coeff_one
  simp [h] at this

/-- A scene over a field has an associated line. -/
abbrev line {k : Type} [Field k] (S : Scene n r k) : Line k := ⟨S.d, S.ne⟩

-- Control argument order: scene then embedding.
abbrev poles (S : Scene n r A) (s : A →+* ℂ) : Finset ℂ :=
  (S.d.map s).roots.toFinset

abbrev plane (S : Scene n r A) (s : A →+* ℂ) : Set ℂ :=
  Curves.U (S.poles s)

lemma mem_poles (S : Scene n r A) (s : A →+* ℂ) (z : ℂ) :
    z ∈ S.poles s ↔ S.d.eval₂ s z = 0 := by
  have ne : S.d.map s ≠ 0 := by
    intro h
    have : (S.d.map s).coeff 1 = 1 := by simp [S.coeff_one]
    simp [h] at this
  simp [poles, mem_roots ne, IsRoot, eval_map]

lemma zero_mem : 0 ∈ S.poles s := by
  rw [mem_poles, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map, S.coeff_zero, map_zero]

lemma mem_plane (z : ℂ) :
    z ∈ S.plane s ↔ S.d.eval₂ s z ≠ 0 :=
  not_congr (S.mem_poles s z)

variable {s}

lemma on_plane (z : S.plane s) : S.d.eval₂ s (z : ℂ) ≠ 0 := (S.mem_plane s _).mp z.prop

lemma not_zero (z : S.plane s) : (z : ℂ) ≠ 0 := fun h => z.prop (h.symm ▸ S.zero_mem s)

variable (s)

abbrev cell : Cell (SchFT A[X]) := Cube.cell S.F

/-- Stiffness on the punctured line. -/
lemma stiff [StiffGeometry] :
    S.cell.Stiff (SFT.anOver _) (probe s (S.plane s)) := by
  apply Cell.stiff_of_smoothAt
  · intro i
    have : IsProjective (S.cell.X i).π := S.projective i
    exact IsProjective.isProper _
  · rintro i x ⟨z, hz⟩
    apply S.smoothAt
    change S.d ∉ ((S.cell.X i).π x.support).asIdeal
    rw [← Scheme.pt.support_pt, ← hz]
    refine (Sp.complex_support_mem _ _).mpr ?_
    simpa [probe_apply, point] using S.on_plane z

/-- Betti cohomology at any point. -/
abbrev B (z : ℂ) (R : Type) [AddCommGroup R] :=
  S.cell.HB (point s z) R r

abbrev Over (U : Set ℂ) (R : Type) [AddCommGroup R] :=
  S.cell.probeB (probe s U) R r

abbrev eval (R : Type) [CommRing R] {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    S.Over s U R →ₗ[R] S.B s z R :=
  S.cell.evB R r (probe s U) ⟨z, hz⟩ rfl

variable [StiffGeometry] (R : Type) [CommRing R]

/-- Transport on ordinary plane. -/
abbrev tr {z w : S.plane s} (p : πpath z w) :
    S.B s z R ≃ₗ[R] S.B s w R :=
  (S.stiff s).tr R r p

/-- The class continues the spark along some path from a disk. -/
def FromCusp (z : S.plane s) (v : S.B s z ℤ) : Prop :=
  ∃ ε : ℝ, ∃ hε : (0 : ℂ) ∈ Metric.closedBall 0 ε,
  ∃ y : S.Over s (Metric.closedBall 0 ε) ℤ, Shines s S.beacon hε y ∧
  ∃ w : S.plane s, ∃ hw : (w : ℂ) ∈ Metric.closedBall 0 ε, ∃ p : πpath w z,
    S.tr s ℤ p (S.eval s ℤ hw y) = v

variable {s} {z w u : S.plane s}

@[simp] lemma tr_refl :
    S.tr s R (.refl z) = .refl .. :=
  Cell.Stiff.tr_refl ..

lemma tr_trans (p : πpath z w) (q : πpath w u) :
    S.tr s R (p.trans q) = (S.tr s R p).trans (S.tr s R q) :=
  Cell.Stiff.tr_trans ..

lemma tr_symm (p : πpath z w) :
    S.tr s R p.symm = (S.tr s R p).symm :=
  Cell.Stiff.tr_symm ..

lemma fromCusp_eval {ε : ℝ} {hε : (0 : ℂ) ∈ Metric.closedBall 0 ε}
    {y : S.Over s (Metric.closedBall 0 ε) ℤ}
    (hy : Shines s S.beacon hε y) (hz : (z : ℂ) ∈ Metric.closedBall 0 ε) :
    S.FromCusp s z (S.eval s ℤ hz y) :=
  ⟨ε, hε, y, hy, z, hz, .refl _, by rw [tr_refl]; rfl⟩

lemma FromCusp.tr {S : Scene n r A} {z w : S.plane s} {v : S.B s z ℤ}
    (h : S.FromCusp s z v) (p : πpath z w) :
    S.FromCusp s w (S.tr s ℤ p v) := by
  rcases h with ⟨ε, hε, y, hy, w', hw', q, rfl⟩
  exact ⟨ε, hε, y, hy, w', hw', q.trans p, by rw [tr_trans]; rfl⟩

end Scene
end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
