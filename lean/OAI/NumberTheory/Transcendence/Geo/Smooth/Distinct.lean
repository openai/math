module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink

import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# Avoiding collisions of values by shrinking

For a generically étale morphism, we want to distinguish points in
fibers by a function, after shrinking the base. An infinitesimal
sufficient condition is that if two sheets give equal values at
a point then they give *different* derivatives against some tangent
direction at that point.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

variable {X Y : Scheme.{u}} [NoetherianSpace X] [NoetherianSpace Y]

/-- Can shrink to avoid the boundary of `D` on the étale locus. -/
lemma shrink_locally (f : X ⟶ Y) {D : Set X} (hD : IsOpen D) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧
      ∀ x, f x ∈ V → f.EtaleAt x → x ∈ closure D → x ∈ D := by
  let E : X.Opens := ⟨{x | f.EtaleAt x}, isOpen_iff_mem_nhds.mpr fun _ ↦ EtaleAt.eventually⟩
  have : AlgebraicGeometry.Etale (E.ι ≫ f) :=
    etale_iff_forall_etaleAt.mpr fun x ↦ (E.ι.etaleAt x).comp x.property
  let U : X.Opens := ⟨D ∪ (closure D)ᶜ, hD.union isClosed_closure.isOpen_compl⟩
  have hd : Dense (U : Set X) := by
    intro x
    by_cases h : x ∈ closure D
    · exact closure_mono Set.subset_union_left h
    · exact subset_closure (Or.inr h)
  have : NoetherianSpace E.toScheme := inferInstanceAs (NoetherianSpace (E : Set X))
  obtain ⟨V, hv, h⟩ := (E.ι ≫ f).shrink_quasiFinite (E.ι ⁻¹ᵁ U)
    (hd.preimage E.ι.isOpenEmbedding.isOpenMap) (NoetherianSpace.isCompact _)
    (fun x _ ↦ (etaleAt _ x).quasiFiniteAt)
  refine ⟨V, hv, fun x hx e cl ↦ ?_⟩
  let x' : E.toScheme := ⟨x, e⟩
  exact (show x ∈ D ∨ x ∉ closure D from h (x := x') hx).resolve_right (not_not.mpr cl)

lemma shrink_critical (f : X ⟶ Y) (g : X.Raw) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧
      ∀ {S : Scheme.{u}} (a : X ⟶ S) {k : Type u} [Field k] (p : X.pt k),
        f p.support ∈ V → f.EtaleAt p.support → a.SmoothAt p.support →
        X.RegAt p.support g → p.eval g = 0 → a.Critical p g := by
  obtain ⟨V, hv, h⟩ := f.shrink_locally (X.unitOpen g).isOpen
  refine ⟨V, hv, ?_⟩
  intro S a k _ p hp he hs reg h0
  by_contra hn
  have c := (hs.coord_unit_iff p g).mpr hn
  exact (p.eval_eq_zero_iff _).mp h0 (reg.mem_unitOpen.mp
    (h _ hp he (reg.mem_closure_unitOpen (c.mem_nonZeroDivisors ()))))

end Scheme.Hom

namespace SFT

open Scheme.Hom Scheme.pt
variable {S : Scheme.{u}} {k : Type u} [Field k]

/-- `vx` lifts the tangent vector `vy`. -/
def Hom.LiftsTangent {X Y : SFT S} (f : X ⟶ Y) {x : X.X.pt k} {y : Y.X.pt k}
    (vx : X.π.Tangent x) (vy : Y.π.Tangent y) : Prop :=
  ∀ s : Y.X.Raw, vx.raw (f.hom.rawMap s) = vy.raw s

lemma Hom.shrink_collision [IsNoetherian S] {X Y : SFT S} (f : X ⟶ Y) (g : X.X.Raw) :
    ∃ V : Y.X.Opens, Dense (V : Set Y.X) ∧
      ∀ {K : Type u} [Field K] (b : Y.X.pt K) (x y : X.X.pt K),
        b.support ∈ V → Y.π.SmoothAt b.support →
        f.hom.pt x = b → f.hom.pt y = b →
        f.hom.EtaleAt x.support → f.hom.EtaleAt y.support →
        X.X.RegAt x.support g → X.X.RegAt y.support g →
        x.eval g = y.eval g →
        ∀ v : Y.π.Tangent b,
          ∃ (w : X.π.Tangent x) (w' : X.π.Tangent y),
            f.LiftsTangent w v ∧ f.LiftsTangent w' v ∧ w.raw g = w'.raw g := by
  obtain ⟨T, p, q, sq⟩ : ∃ (T : SFT S) (p q : T ⟶ X),
      IsPullback p.hom q.hom f.hom f.hom :=
    ⟨_, _, _, pullback_hom f f⟩
  let a := p ≫ f
  let h := p.hom.rawMap g - q.hom.rawMap g
  obtain ⟨V, hv, shrink⟩ := a.hom.shrink_critical h
  refine ⟨V, hv, ?_⟩
  intro K _ b x y hb hs ex ey etx ety rx ry eq v
  let t := sq.ptLift x y (ex.trans ey.symm)
  have px : p.hom.pt t = x := sq.ptLift_fst ..
  have qy : q.hom.pt t = y := sq.ptLift_snd ..
  have ab : a.hom.pt t = b := by unfold a; rw [comp_hom, Scheme.pt.pt_comp, px, ex]
  have px' : p.hom t.support = x.support := congrArg support px
  have qy' : q.hom t.support = y.support := congrArg support qy
  have ab' : a.hom t.support = b.support := congrArg support ab
  rw [← px'] at etx rx
  rw [← qy'] at ety ry
  rw [← ab'] at hs hb
  have et : a.hom.EtaleAt t.support := (ety.baseChange sq.flip).comp etx
  have crit : T.π.Critical t h := by
    apply shrink T.π t hb et
    · rw [← a.over]
      exact et.smoothAt.comp hs
    · exact (rx.map _ _).sub (ry.map _ _)
    · rw [show h = _ - _ from rfl, map_sub, ← eval_pt, ← eval_pt, px, qy, eq, sub_self]
  obtain ⟨u, rfl⟩ := (et.bijective_relD a.over ab).2 v
  refine ⟨p.hom.relD p.over px u, q.hom.relD q.over qy u, ?_, ?_, ?_⟩
  · intro s
    simp only [relD_raw, ← RingHom.comp_apply, ← comp_rawMap]
    rfl
  · intro s
    simp only [relD_raw, ← RingHom.comp_apply, ← comp_rawMap]
    rw [← sq.w]
    rfl
  · rw [relD_raw, relD_raw]
    exact sub_eq_zero.mp (by rw [← Tangent.raw_sub]; exact crit u)

end SFT
end AlgebraicGeometry
