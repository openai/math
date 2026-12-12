module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LisseCohomology
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-! # Betti compatibility for lisse étale cell cohomology -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry Cell Curves

variable {S : Scheme.{0}}

/-- Connectivity along contractible probes, in the Stiff sense
(only needs the compact Hausdorff + collapse case). -/
abbrev BettiStiff (X : Cell (SFT S)) : Prop :=
  X.Stiff (SFT.anOver S) (.id _)

/-- Étale realization properties including comparison compatibility. -/
structure CompatibleCohomology (X : Cell (SFT S)) : Prop extends LisseCohomology X where
  solid : BettiStiff X
  walk [ArtinKit] (m : ℕ) [NeZero m] (i : ℤ)
    {x y : S.pt ℂ} (p : πpath x y) (a) :
    X.relEB (ZMod m) i y ((Arch.path (.id _) p).tr (toLisseCohomology.lisse m i) a) =
      solid.tr (ZMod m) i p (X.relEB (ZMod m) i x a)

class CohomologyTheory : Prop where
  sound {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (X : Cell (SchFT A)) (solid : BettiStiff X) : CompatibleCohomology X

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell Arch

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)} {u : T ⟶ S}

theorem BettiStiff.pull (b : BettiStiff A) {f : Along B A u} (hf : f.IsCart) : BettiStiff B :=
  let c : C(T.pt ℂ, S.pt ℂ) := ⟨_,u.continuous_pt⟩
  (hf.stiff_iff (d := c) (fun _ => rfl)).mpr (b.comp c)

/-- Betti comparison on geometric fibers with finite coefficients. -/
lemma bijective_relEB [ArtinKit] (i : ℤ) (M : ℕ) [NeZero M] (x : S.pt ℂ) :
    Function.Bijective (A.relEB (ZMod M) i x) :=
  (Equiv.bijective _).comp (ArtinKit.EB ..)

/-- Natural map on fibers and comparison. -/
theorem relEB_fiber [ArtinKit] (f : Along B A u) (R : Type) [Ring R] (i : ℤ)
    (t : T.pt ℂ) (a : A.relHet R i (toGeomPt (u.pt t))) :
    B.relEB R i t (f.fiberHet R i (toGeomPt t) a) = f.pullB R i rfl (A.relEB R i (u.pt t) a) := by
  let g := f.onFiber (toGeomPt t)
  let idC := Sp.pt (RingHom.id ℂ)
  refine (relEB_eq ..).mpr ?_
  refine (g.EB_pullHet R i (Scheme.pt.pt_id idC) a).trans ?_
  have e := (relEB_eq (s := u.pt t) a _).mp rfl
  exact (congrArg (g.pullB R i (Scheme.pt.pt_id idC)) e).trans
    (Along.pullB_square R i _ _ _ _ (Category.id_comp _) (f.onFiber_base _) _)

theorem LisseCohomology.tr_fiber (h : LisseCohomology A) (k : LisseCohomology B)
    (m : ℕ) [NeZero m] (i : ℤ) (f : Along B A u) {x y : T.GeomPt} (p : EtPath x y) (a) :
    p.tr (k.lisse m i) (f.fiberHet (ZMod m) i x a) =
      f.fiberHet (ZMod m) i y (((EtSite.map u).sendPath p).tr (h.lisse m i) a) := by
  rw [Geom.sendPath_tr]
  exact p.tr_map _ (k.lisse m i) (h.map m i k.toFiberGerms f) _

/-- Base change, including path compatibility for arbitrary paths on the new base. -/
theorem CompatibleCohomology.change (h : CompatibleCohomology A) {f : Along B A u} (hf : f.IsCart) : CompatibleCohomology B := by
  have b := h.solid.pull hf
  have k := h.pull hf
  refine ⟨k,b,?_⟩
  intro _ m _ i x y p z
  obtain ⟨a,rfl⟩ := (hf.bijective_fiberHet (ZMod m) i (toGeomPt x)).surjective z
  erw [h.tr_fiber k, relEB_fiber, relEB_fiber]
  let c : C(T.pt ℂ, S.pt ℂ) := ⟨_,u.continuous_pt⟩
  have e := (sendPath_path (.id _) p u).trans (path_map c (.id _) p).symm
  erw [e,h.walk,h.solid.tr_map]
  exact f.pullB_tr (ZMod m) i b (h.solid.comp c) (fun _ => rfl) p _

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
