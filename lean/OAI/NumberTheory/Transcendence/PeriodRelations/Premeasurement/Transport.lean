module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.PolygonalPaths
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import all OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions

/-!
# Family of seats along a path of parameters

For screening, we consider paths in the space of all ordinary points
("field"). Above a path in the base, a "trail" is a continuous section
of that space. A "ribbon" is a continuously varying vertical path
(class) between trails.

Trails give cohomological transport. Ribbons form commuting squares,
as we deduce using `Tame.Linked.move`. We codify matching seats on
endpoints of trails and compatibility with coordinates and monodromy,
and that the codes match (eventually).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial Topology
open MumfordTate.M Betti Curves Tame Module
open scoped unitInterval

variable {n r : ℕ} {B : Type} [CommRing B]

abbrev Plaque (B : Type) [CommRing B] := (Sp B).pt ℂ

lemma continuous_eval {T : Type} [TopologicalSpace T] (p : T → Plaque B) (z : T → ℂ)
    (hp : Continuous p) (hz : Continuous z) (f : B[X]) :
    Continuous (fun t => f.eval₂ (p t).toRingHom (z t)) := by
  simp only [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  exact continuous_finsetSum _ fun _ _ => (Sp.continuous_toRingHom hp _).mul (hz.pow _)

lemma continuous_field {T : Type} [TopologicalSpace T] (p : T → Plaque B) (z : T → ℂ)
    (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun t => point (p t).toRingHom (z t)) :=
  Sp.continuous_pt (continuous_eval p z hp hz)

namespace Scene
variable (S : Scene n r B)

abbrev MapPlane (b : Plaque B) := S.plane b.toRingHom

abbrev fieldSet : Set (Plaque B × ℂ) :=
  {q | q.2 ∈ S.MapPlane q.1}

abbrev FieldPts := ↥(S.fieldSet)

abbrev lineProbe : C(S.FieldPts, Plaque B[X]) :=
  ⟨_, continuous_field _ _ continuous_subtype_val.fst continuous_subtype_val.snd⟩

lemma field_stiff [StiffGeometry] :
    S.cell.Stiff (SFT.anOver _) S.lineProbe := by
  apply Cell.stiff_of_smoothAt
  · intro i
    have : IsProjective (S.cell.X i).π := S.projective i
    exact IsProjective.isProper _
  · rintro i x ⟨q,hq⟩
    apply S.smoothAt
    change S.d ∉ ((S.cell.X i).π x.support).asIdeal
    rw [← Scheme.pt.support_pt, ← hq]
    refine (Sp.complex_support_mem _ _).mpr ?_
    change (point _ _).toRingHom _ ≠ _
    rw [point,Sp.toRingHom_pt]
    exact (S.mem_plane ..).mp q.prop

abbrev ride (b : Plaque B) : C(S.MapPlane b, S.FieldPts) :=
  ⟨fun z => ⟨(b,z),z.prop⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

lemma field_tr_ride [StiffGeometry] (b : Plaque B) (R : Type) [CommRing R]
    {z w : S.MapPlane b} (p : πpath z w) :
    S.field_stiff.tr R r (p.map (S.ride b)) = S.tr b.toRingHom R p :=
  S.field_stiff.tr_map R r (S.ride b) p

end Scene

structure Trail (S : Scene n r B) (b : C(I,Plaque B)) where
  z (t : I) : S.MapPlane (b t)
  cont : Continuous fun t => (z t : ℂ)

namespace Trail

variable {S : Scene n r B} {b : C(I,Plaque B)}
variable (x : Trail S b)
variable {R : Type} [CommRing R]

abbrev Coh (t : I) (R : Type) [CommRing R] := S.B (b t).toRingHom (x.z t) R

abbrev path : C(I,S.FieldPts) :=
  ⟨fun t => S.ride _ (x.z t),(b.continuous.prodMk x.cont).subtype_mk _⟩

structure Ribbon (x y : Trail S b) where
  p (t : I) : Path (x.z t) (y.z t)
  cont : Continuous fun ts : I × I => (p ts.1 ts.2 : ℂ)

variable [StiffGeometry]

abbrev go (R : Type) [CommRing R] : x.Coh 0 R ≃ₗ[R] x.Coh 1 R :=
  S.field_stiff.tr R r (u := x.path 0) (v := x.path 1) (.mk (⟨x.path, rfl, rfl⟩ : Path (x.path 0) (x.path 1)))

lemma linked_iff (v : x.Coh 0 R) (w : x.Coh 1 R) :
    Linked S.cell (fun t => point (b t).toRingHom (x.z t)) R r v w ↔ x.go R v = w :=
  Linked.stiff_iff S.lineProbe S.field_stiff x.path v w

lemma coeff_go {T : Type} [CommRing T] [Algebra R T] (v : x.Coh 0 R) :
    S.coeff _ _ R T (x.go R v) = x.go T (S.coeff _ _ R T v) := by
  rw [Scene.coeff, Cell.castB_apply, Scene.coeff, Cell.castB_apply]
  exact S.field_stiff.postS_tr R _ _ (.mk (⟨x.path,rfl,rfl⟩ : Path (x.path 0) (x.path 1))) v

variable {x} {y : Trail S b}

abbrev Ribbon.cl (u : Ribbon x y) (t) : πpath (x.z t) (y.z t) := .mk (u.p t)

lemma Ribbon.map_go (u : Ribbon x y) (v : x.Coh 0 R) :
    y.go R (S.tr _ R (u.cl 0) v) = S.tr _ R (u.cl 1) (x.go R v) := by
  apply (y.linked_iff ..).mp
  rw [← S.field_tr_ride,← S.field_tr_ride]
  let p (t : I) : Path (x.path t) (y.path t) := (u.p t).map (S.ride _).continuous
  exact Linked.move S.field_stiff p (((b.continuous.comp continuous_fst).prodMk
    u.cont).subtype_mk _) ((x.linked_iff ..).mpr rfl)

/-! ## Seats -/

variable {P : Shape}

abbrev Chair (x : Trail S b) (P : Shape) (t : I) := Seat S P _ (x.z t)

def Matches (x : Trail S b) (D : x.Chair P 0) (E : x.Chair P 1) : Prop :=
  ∀ i, E.basis i = x.go ℚ (D.basis i)

lemma matching (x : Trail S b) (D : x.Chair P 0) : ∃ E, x.Matches D E := by
  let f := D.basis.map (x.go ℚ)
  refine ⟨⟨f,?_⟩, D.basis.map_apply (x.go ℚ)⟩
  refine Seat.transportBasis D.integral _ ((x.go ℚ).toLinearMap.restrictScalars ℤ)
    x.coeff_go ?_ (D.basis.map_apply _)
  rw [(x.go ℤ).surjective.range_eq,Submodule.span_univ]

lemma matched (x : Trail S b) (E : x.Chair P 1) : ∃ D, x.Matches D E := by
  let f := E.basis.map (x.go ℚ).symm
  have hf (i) : f i = (x.go ℚ).symm (E.basis i) := E.basis.map_apply _ i
  refine ⟨⟨f,?_⟩, fun i => (x.go ℚ).symm_apply_eq.mp (hf i).symm⟩
  refine Seat.transportBasis E.integral (x.go ℤ).symm
    ((x.go ℚ).symm.toLinearMap.restrictScalars ℤ) ?_ ?_ hf
  · intro v
    apply (x.go ℚ).injective
    change _ = x.go ℚ ((x.go ℚ).symm _)
    erw [← x.coeff_go, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    congr 1
  · rw [(x.go ℤ).symm.surjective.range_eq,Submodule.span_univ]

namespace Matches

variable {D : x.Chair P 0} {E : x.Chair P 1}

lemma basis (h : x.Matches D E) : E.basis = D.basis.map (x.go ℚ) :=
  DFunLike.ext _ _ fun i => (h i).trans (D.basis.map_apply _ i).symm

lemma coords (h : x.Matches D E) (v) : E.coords (x.go ℤ v) = D.coords v :=
  Seat.mapCoords D.integral _ _ ((x.go ℚ).toLinearMap.restrictScalars ℤ) x.coeff_go h v

lemma tr (h : x.Matches D E) (u : Ribbon x y) :
    y.Matches (D.tr (u.cl 0)) (E.tr (u.cl 1)) := by
  intro i
  rw [Seat.tr_basis_apply, Seat.tr_basis_apply, h, u.map_go]

lemma monQ (h : x.Matches D E) (u : Ribbon x x) :
    D.monQ (u.cl 0) = E.monQ (u.cl 1) := by
  apply Units.ext
  rw [← Seat.tr_toMatrix,← Seat.tr_toMatrix,h.basis,(h.tr u).basis]
  ext i j
  rw [Basis.toMatrix_apply, Basis.toMatrix_apply]
  simp

lemma mon (h : x.Matches D E) (u : Ribbon x x) :
    D.mon (u.cl 0) = E.mon (u.cl 1) := by
  rw [E.eq_mon_iff,D.map_mon,h.monQ u]

end Matches

end Trail

/-! ## Codes -/

open Trail

namespace Rig

variable (Q : Rig n r B) {j : Type} (F : Q.Mark j)
variable {P : Shape}

abbrev hop (b : C(I,Plaque B)) : Trail Q.toScene b where
  z _ := Q.spot _
  cont := Sp.continuous_toRingHom b.continuous Q.a

lemma code_inj {s : B →+* ℂ} {D E : Q.Spot s P} (h : Q.code F D = Q.code F E) :
    D = E := by
  refine Seat.ext (DFunLike.ext _ _ fun i => (Q.toScene.atFiber s Q.a rfl ℚ).injective ?_)
  rw [← D.atBasis_apply Q.a rfl, ← E.atBasis_apply Q.a rfl]
  refine (F.b (Sp.pt s)).repr.injective (Finsupp.ext fun k => ?_)
  rw [← Basis.toMatrix_apply,← Basis.toMatrix_apply]
  exact congrArg (fun M => M k i) h

variable [StiffGeometry]

def Keeps (b : C(I,Plaque B)) : Prop :=
  ∀ {P : Shape} {D : (Q.hop b).Chair P 0} {E : (Q.hop b).Chair P 1},
    (Q.hop b).Matches D E → Q.code F D = Q.code F E

variable [Tameness] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Finite j]

lemma eventually_keeps :
    ∀ᶠ p in paths (Plaque B), ∃ hp : Continuous p, Q.Keeps F ⟨p,hp⟩ := by
  let w (s : Plaque B) := Sp.pt s.toRingHom
  have id (s) : w s = s := Sp.pt_toRingHom _
  have hw : Geo.SA ∅ w := Geo.SA.self.congr fun s => (id s).symm
  filter_upwards [eventually_continuous (Plaque B),
    (Tame.tendsto hw).eventually F.toBFrame.linked_iff] with p hp g
  let b : C(I,Plaque B) := ⟨p,hp⟩
  refine ⟨hp,?_⟩
  intro P D E h
  ext k i
  rw [code, code, Basis.toMatrix_apply, Basis.toMatrix_apply]
  refine congrArg (· k) ((g _ _).mp ?_)
  rw [Seat.atBasis_apply, Seat.atBasis_apply]
  exact (((Q.hop b).linked_iff ..).mpr (h i).symm).along
    (Q.toScene.cell.bc (Sp.map (evalRingHom Q.a))) (hp.congr fun t => (id _).symm)
      (fun t => point_eval ..)

end Rig

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
