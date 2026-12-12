module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
public import OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths.Fibers

/-!
# Route classification and continuity

Adapted from OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Tracks (`track_cont`, inlining here
to keep dependencies small). And wrapper of AffinePaths.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry Site EtSite Arch Curves

attribute [local instance] etaleAnFacts

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

namespace EtalePathAction

open CommAlgCat

public theorem paths {x y : R →+* ℂ}
    (t : ∀ B : FiniteEtale.{0} R, Sol x B ≃ Sol y B)
    (h : ∀ {B D : FiniteEtale.{0} R} (f : B →ₐ[R] D) (s : Sol x D),
      t B (s.comp f) = (t D s).comp f) :
    ∃! p : Line x y, ∀ B, sol p = t B := by
  apply (existsUnique_congr _).mp (OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths.paths (seat x) (seat y)
    (fun B => (read x).trans ((t B).trans (read y).symm))
    (fun f s => congrArg (read y).symm (h f (read x s))))
  intro p
  refine forall_congr' fun B => ?_
  constructor
  · intro e
    refine Equiv.ext fun s => ?_
    obtain ⟨s,rfl⟩ := (read x).surjective s
    rw [sol_read, e]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  · intro e
    refine Equiv.ext fun s => (read y).injective ?_
    rw [← sol_read, e]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

public lemma line_ext {x y : R →+* ℂ} (p q : Line x y)
    (h : ∀ B : FiniteEtale.{0} R, sol (A := B) p = sol q) :
    p = q :=
  (paths (fun _ => sol q) fun f s => sol_comp _ s f).unique h (fun _ => rfl)

end EtalePathAction

variable {T : Type} [TopologicalSpace T] {A : Type} [CommRing A]

variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A] in
-- Port OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Tracks.track_cont.
private lemma track_cont (f : C(T, (Sp R).pt ℂ)) [LocallyPathConnectedSpace T]
    (s : ∀ x, Sol (toGeomPt (f x)).rv A)
    (hs : ∀ x y (p : πpath x y), (path f p).trSol (s x) = s y)
    (a : A) :
    Continuous (fun x => (s x a : ℂ)) := by
  have hg : ((via f).pullSheets (sol R A)).Global s := by
    refine (lisse_sol.pull (via f)).isLocal.global_of_tr (fun x y p => ?_)
    specialize hs x y p
    rw [FPath.trSol, path_tr] at hs
    exact hs
  have hl : ((via f).over (affine R A)).Global
      (fun x => (via f x).liftSol.symm (s x)) := by
    rw [← Geom.pull_chart]
    have hm : (sol R A).Map ((EtSite (Sp R)).chart (affine R A))
        (fun x => x.liftSol.symm) :=
      Sheets.map_reindex_symm ..
    exact ((via f).pull_map hm).global hg
  have hc : Continuous (fun x : (⊤ : TopologicalSpace.Opens T) =>
      Sp.pt (s x).toRingHom) :=
    via_good.mp (hl (⊤ : TopologicalSpace.Opens T))
  exact (Sp.continuous_pt_iff.mp hc a).comp
    (continuous_id.subtype_mk (fun _ => (show _ ∈ (⊤ : TopologicalSpace.Opens T) from trivial)))

public theorem Hall.sail_continuous {H : Hall}
    [Algebra H.A A] [Algebra.Etale H.A A] [Module.Finite H.A A]
    [LocallyPathConnectedSpace T]
    (g : C(T, H.Pt)) (s : ∀ t, Sol (g t).toRingHom A)
    (hs : ∀ x y (p : πpath x y), (H.sail (p.map g)).sol (s x) = s y)
    (a : A) : Continuous fun t => s t a :=
  track_cont (H.seat.comp g) (fun t => (EtalePathAction.read _).symm (s t)) (fun x y p => by
    rw [← Arch.path_map]
    exact congrArg (EtalePathAction.read _).symm (hs x y p)) a

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
