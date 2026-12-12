module

import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.Geo.An.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.LocalSystem
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.CuspBand
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Analytic tracks of solutions

Some general lemmas on the action of topological paths on the solution sets
of finite étale algebras. Continuity of solutions can be tested by agreement
with this transport. Consequently:

* agreement along a path is equivalent to the existence of a continuous lift;
* solutions over a holomorphic disk agreeing with transport are holomorphic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open AlgebraicGeometry Site EtSite Arch Curves
open scoped unitInterval

variable [EtaleAnFacts] {T : Type} [TopologicalSpace T]
  {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  [ConnectedSpace (PrimeSpectrum R)] [Algebra.Etale R A] [Module.Finite R A]

/-- A solution over a complex point. -/
abbrev TrackPt (A : Type) [CommRing A] [Algebra R A] (x : (Sp R).pt ℂ) :=
  Sol (toGeomPt x).rv A

variable (f : C(T, (Sp R).pt ℂ))

lemma track_cont [LocallyPathConnectedSpace T]
    (s : ∀ x, TrackPt A (f x))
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

variable {x y : T}

/-- Solutions related by a continuous lift along a path. -/
def Track (p : Path x y) (s : TrackPt A (f x)) (t : TrackPt A (f y)) : Prop :=
  ∃ u : ∀ i, TrackPt A (f (p i)),
    ∀ a : A, Continuous (fun i => (u i a : ℂ)) ∧ (u 0 a : ℂ) = s a ∧ (u 1 a : ℂ) = t a

lemma track_iff (p : Path x y) (s : TrackPt A (f x)) (t : TrackPt A (f y)) :
    Track f p s t ↔ (path f (.mk p)).trSol s = t := by
  rcases p with ⟨g,rfl,rfl⟩
  change Track (f.comp g) Path.id s t ↔
    (path f (.mk (Path.id.map g.continuous))).trSol s = t
  rw [Path.Homotopic.Quotient.mk_map, path_map]
  constructor
  · rintro ⟨u,hu⟩
    rw [← DFunLike.ext (u 0) s (fun a => (hu a).2.1),
      ← DFunLike.ext (u 1) t (fun a => (hu a).2.2)]
    exact path_trSol _ _ u (fun a => (hu a).1)
  · rintro rfl
    have : ContractibleSpace I :=
      (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
    have : LocallyPathConnectedSpace I :=
      (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
    let p (i : I) : πpath 0 i := .mk (PathConnectedSpace.somePath _ _)
    let u (i : I) := (path (f.comp g) (p i)).trSol s
    refine ⟨u, fun a => ⟨track_cont _ u ?_ a, ?_, ?_⟩⟩
    · intro i j q
      unfold u
      rw [show p j = (p i).trans q from Subsingleton.elim .., path_trans,
        FPath.trSol_trans]; rfl
    · unfold u
      rw [show p 0 = .refl _ from Subsingleton.elim .., path_refl, FPath.trSol_refl]; rfl
    · unfold u
      rw [show p 1 = .mk Path.id from Subsingleton.elim ..]
      rfl

open Analytic

lemma track_hol [LocallyPathConnectedSpace T] [Plots T]
    (s : ∀ x, TrackPt A (f x))
    (hs : ∀ x y (p : πpath x y), (path f p).trSol (s x) = s y)
    (hf : HolAt f x) (a : A) :
    HolAt (fun x => (s x a : ℂ)) x := by
  let g : T → (Sp A).pt ℂ := fun x => Sp.pt (s x).toRingHom
  have hc : Continuous g := Sp.continuous_pt_iff.mpr (track_cont f s hs)
  have hg : HolAt g x := by
    let d := Sp.map (algebraMap R A)
    have : Etale d := EtSite.etale_iff.mpr inferInstance
    have e : d.pt ∘ g = f := by
      funext y
      rw [Function.comp_apply]
      change (Sp.map (algebraMap R A)).pt (Sp.pt _) = _
      rw [Sp.map_pt, Sp.toRingHom_pt]
      refine (congrArg Sp.pt (DFunLike.ext _ _ ((s y).commutes))).trans ?_
      exact Sp.pt_toRingHom _
    apply ((d.holIsoAt_pt (g x)).holImmersionAt.regAt_comp_iff hc.continuousAt).mp
    rw [e]
    exact hf
  exact (Sp.regAt_pt_iff.mp hg).apply a

open LaurentSeries
open scoped LaurentSeries

variable {U : Set ℂ}
variable {f : C(U, (Sp R).pt ℂ)}
variable {d : ℝ}

/-- A solution followed in a band. Extended arbitrarily outside. -/
structure Follows (s : ∀ x, TrackPt A (f x)) (d : ℝ) : Prop where
  tr : ∀ {x y : U} {p : Path x y}, Below p d → (path f (.mk p)).trSol (s x) = s y

variable {s : ∀ x, TrackPt A (f x)}

lemma Follows.analytic (hs : Follows s d) (b : Band U d) (hf : ∀ x, HolAt f x)
    (a : A) (g : ℂ → ℂ) (hg : ∀ x : U, g x = (s x a : ℂ)) :
    AnalyticOnNhd ℂ g (punctured d) := by
  have : LocallyPathConnectedSpace (punctured d) := isOpen_punctured.locallyPathConnectedSpace
  let i : C(punctured d, U) := .inclusion (fun _ hx => b.mem hx.1 hx.2)
  have hi (x) : HolAt i x := regAt_subtype.mpr regAt_subtype_val
  suffices h : ∀ x : punctured d, HolAt (fun y : punctured d => (s (i y) a : ℂ)) x by
    intro z hz
    apply holAt_iff.mp
    apply (HolIsoAt.subtype_val (p := (⟨z,hz⟩ : punctured d))
      (isOpen_punctured.mem_nhds hz)).regAt_comp_iff.mp
    exact (h _).congr (.of_forall (fun x => (hg (i x)).symm))
  intro x
  refine track_hol (f.comp i) (fun y => s (i y)) ?_ ((hf _).comp (hi x)) a
  intro y z q
  induction q using Path.Homotopic.Quotient.ind with | mk p =>
  rw [← path_map, ← Path.Homotopic.Quotient.mk_map]
  exact hs.tr (fun t => (p t).prop.2)

lemma Follows.series (hs : Follows s d) (b : Band U d) (hf : ∀ x, HolAt f x)
    (a : A) {L : ℂ⸨X⸩} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : U, ‖(x : ℂ)‖ < δ → ‖(x : ℂ)‖ < d → HasSumAt L x (s x a : ℂ))
    (x : U) (hx : ‖(x : ℂ)‖ < d) :
    HasSumAt L x (s x a : ℂ) := by
  classical
  let g := fun z : ℂ => if hz : z ∈ U then (s ⟨z,hz⟩ a : ℂ) else 0
  have hg (z : U) : g z = (s z a : ℂ) := dite_eq_left z.prop
  have h0 : AtZero L g := by
    have hd := (norm_nonneg _).trans_lt hx
    filter_upwards [punctured_mem hd,punctured_mem hδ] with z hz hz'
    rw [← Subtype.coe_mk z (b.mem hz.1 hz.2), hg]
    exact h _ hz'.2 hz.2
  rw [← hg]
  exact h0.represents ((hs.analytic b hf a g hg).differentiableOn) (b.nz x) hx

open Premeasurement

omit [EtaleAnFacts] in
lemma hol_pano {n r : ℕ} {k : Type} [Field k] (S : Scene n r k)
    (t : k →+* ℂ) (x : S.plane t) :
    HolAt (pano S t) x := by
  apply (((gate S).holIsoAt_pt _).holImmersionAt.regAt_comp_iff
    (pano S t).continuous.continuousAt).mp
  rw [show (gate S).pt ∘ pano S t = point t ∘ Subtype.val by ext1; exact coord_gate ..]
  exact (holAt_point t _).comp regAt_subtype_val

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
