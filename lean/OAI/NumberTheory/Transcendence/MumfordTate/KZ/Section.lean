module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Variety
public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Geo.Betti.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.Plots

/-!
# The Betti simplex cycle

A section on the face diagram: each simplex parametrizes the relevant
base face, and lifts it by the given solution. These are smooth
simplices by the implicit function theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open CategoryTheory AlgebraicGeometry Betti Analytic
open scoped ContDiff

variable {n m k : ℕ}

abbrev emb : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

namespace Eqns

variable (p : Eqns n m) {s : (Sp ℚ).pt ℂ}

/-- Reading coordinates or other regular functions at a point. -/
def read (t : p.space.pt s) : p.Coord →ₐ[ℚ] ℂ :=
  t.val.toRingHom.toRatAlgHom

@[simp] lemma read_point {xx : Fin n → ℂ} {yy : Fin m → ℂ} (h : p.Sol xx yy)
    (s : (Sp ℚ).pt ℂ) : p.read (h.point s) = h.lift := by
  change (Sp.pt _).toRingHom.toRatAlgHom = _
  rw [Sp.toRingHom_pt]
  rfl

lemma smoothOn_coords {D : Set (BoxSpace k)} (hD : IsOpen D)
    (t : BoxSpace k → p.space.pt s)
    (hx : ∀ i, ContDiffOn ℝ ∞ (fun w => p.read (t w) (p.x i)) D)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun w => p.read (t w) (p.y i)) D) :
    SmoothOn t D := by
  have hp (q : EqPoly n m) :
      ContDiffOn ℝ ∞ (fun w => p.read (t w) (p.quotLoc q)) D := by
    simp_rw [p.map_quotLoc]
    refine ((PolyImplicit.contDiff_aeval q).restrict_scalars ℝ).comp_contDiffOn
      (contDiffOn_pi.mpr ?_)
    rintro (i|i)
    · exact hx i
    · exact hy i
  have ha (a : p.Coord) : ContDiffOn ℝ ∞ (fun w => p.read (t w) a) D := by
    obtain ⟨l, q, hq⟩ := p.fraction a
    have hn (w) : p.read (t w) (p.quotLoc p.J) ^ l ≠ 0 :=
      pow_ne_zero _ (p.unit_J.map _).ne_zero
    refine ((hp q).mul (((hp p.J).pow l).inv (fun w _ => hn w))).congr (fun w _ => ?_)
    change _ = _ * (_ ^ l)⁻¹
    rw [← div_eq_mul_inv, eq_div_iff (hn w), ← hq, map_mul, map_pow]
  intro w hw
  refine regAt_subtype.mpr (Sp.regAt_point_iff.mpr (regAt_pi'.mpr ?_))
  filter_upwards [hD.mem_nhds hw] with u hu a
  apply SmoothNear.smoothAt
  filter_upwards [hD.mem_nhds hu] with v hv
  exact (ha a).contDiffAt (hD.mem_nhds hv)

lemma pt_ext {u v : p.space.pt s}
    (hx : ∀ i, p.read u (p.x i) = p.read v (p.x i))
    (hy : ∀ i, p.read u (p.y i) = p.read v (p.y i)) : u = v :=
  Subtype.ext (Sp.ptEquiv.injective (congrArg AlgHom.toRingHom (p.hom_ext hx hy)))

lemma Maps.read_arrow {p : Eqns n m} {q : Eqns k m} {f : PolyMap n k}
    (h : p.Maps q f) (u : p.space.pt s) :
    q.read (h.arrow.pt u) = (p.read u).comp h.comap := by
  change ((Scheme.Hom.pt (Sp.map _) u.val).toRingHom).toRatAlgHom = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

end Eqns

namespace Leaf.Good

variable {l : Leaf n} (h : l.Good) (s : (Sp ℚ).pt ℂ)

include h in
lemma exists_simplex :
    ∃ z : C(simplex n, l.p.space.pt s), SmoothSimplex z ∧
      (∀ b i, l.p.read (z b) (l.p.x i) = times b i) ∧
      (∀ b i, l.p.read (z b) (l.p.y i) = l.y (times b) i) := by
  obtain ⟨g, eg, U, ho, hsub, hg, hsol⟩ := PolyImplicit.exists_extend
    (isCompact_ordered n) h.1 (fun x hx => (l.p.sol_real ..).mp (h.2 x hx))
  have sol (x) (hx : x ∈ U) := ((l.p.sol_real ..).mpr (hsol x hx)).map emb
  classical
  let t₀ := (sol _ (hsub (times_mem (vertex 0)))).point s
  let t x := if hx : x ∈ U then (sol x hx).point s else t₀
  have ex x (hx : x ∈ U) i : l.p.read (t x) (l.p.x i) = x i := by
    rw [show t x = _ from dite_eq_left hx, l.p.read_point, Eqns.Sol.lift_x]
    rfl
  have ey x (hx : x ∈ U) i : l.p.read (t x) (l.p.y i) = g x i := by
    rw [show t x = _ from dite_eq_left hx, l.p.read_point, Eqns.Sol.lift_y]
    rfl
  have ht : SmoothOn t U := by
    refine l.p.smoothOn_coords ho t (fun i => ?_) (fun i => ?_)
    · have : ContDiff ℝ ∞ (fun x : BoxSpace n => (x i : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_apply ..)
      exact this.contDiffOn.congr (fun x hx => ex x hx i)
    · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_pi.mp (hg.of_le (by simp)) i)).congr (fun x hx => ey x hx i)
  refine ⟨ofTimes t (ht.mono hsub), smooth_ofTimes ..,
    fun b => ex _ (hsub (times_mem b)), fun b i => ?_⟩
  rw [eg (times_mem b)]
  exact ey _ (hsub (times_mem b)) i

def sing : C(simplex n, l.p.space.pt s) := (h.exists_simplex s).choose

lemma smooth : SmoothSimplex (h.sing s) := (h.exists_simplex s).choose_spec.1

lemma read_x b i : l.p.read (h.sing s b) (l.p.x i) = times b i :=
  (h.exists_simplex s).choose_spec.2.1 b i

lemma read_y b i : l.p.read (h.sing s b) (l.p.y i) = l.y (times b) i :=
  (h.exists_simplex s).choose_spec.2.2 b i

lemma sing_facet (i : FaceIdx n (k+1)) (a : Fin (k+2)) (b : simplex k) :
    (l.p.mapsFacet i a).arrow.pt ((h.onFace (i.facet a)).sing s b) =
      (h.onFace i).sing s (face a b) := by
  have ht : (PolyMap.face a.succAbove).atX (times b) = times (face a b) :=
    PolyMap.face_times ..
  apply (l.p.onFace i).pt_ext
  · intro j
    erw [Eqns.Maps.read_arrow, AlgHom.comp_apply]
    erw [Eqns.Maps.comap, Eqns.Sol.lift_x]
    refine Eq.trans ?_ ((h.onFace i).read_x ..).symm
    let r := (l.p.onFace (i.facet a)).read ((h.onFace (i.facet a)).sing s b)
    have hr : r ∘ (l.p.onFace (i.facet a)).x = emb ∘ times b :=
      funext ((h.onFace (i.facet a)).read_x s b)
    change (r ∘ (PolyMap.face a.succAbove).atX _) j = _
    rw [PolyMap.map_atX, hr, ← PolyMap.map_atX, ht]
    rfl
  · intro j
    erw [Eqns.Maps.read_arrow, AlgHom.comp_apply, Eqns.Maps.comap, Eqns.Sol.lift_y]
    refine ((h.onFace _).read_y ..).trans (Eq.trans ?_ ((h.onFace i).read_y ..).symm)
    rw [l.y_facet, ht]

def sect : l.p.diagram.Section (singDiagram (SFT.anFunctor s)) where
  atSimplex i := (h.onFace i).sing s
  compat i a := ContinuousMap.ext (h.sing_facet s i a)

/-- Evaluation on Betti cohomology; normalize by the sign of the top face. -/
def periodFunctional (R : Type) [CommRing R] : l.p.diagram.cell.HB s R 0 →ₗ[R] R :=
  FaceData.weight n • (h.sect s).evalHL R

lemma periodFunctional_apply {R : Type} [CommRing R] (c : l.p.diagram.cell.HB s R 0) :
    h.periodFunctional s R c = FaceData.weight n • (h.sect s).evalH c := by
  simp [periodFunctional]

lemma periodFunctional_post {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (c : l.p.diagram.cell.HB s R 0) :
    h.periodFunctional s S ((l.p.diagram.cell.cohNat (viaPost (SFT.anFunctor s) f)).H 0 c)
      = f (h.periodFunctional s R c) := by
  rw [periodFunctional_apply, periodFunctional_apply, map_zsmul]
  exact congrArg _ ((h.sect s).evalH_post f c)

end Leaf.Good
end OAI.NumberTheory.Transcendence.Rect
