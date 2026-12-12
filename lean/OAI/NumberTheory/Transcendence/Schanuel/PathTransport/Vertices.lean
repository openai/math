module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Transport
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Galois

/-!
# Vertices

Sites together with slopes for a straight arc. Basic behaviors on
varying in a neighborhood of a given vertex, also evaluating a
nearby scalar.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Filter Topology

/-- Arc data. -/
abbrev Vertex (p : Pole) (ι : Type) := Holonomy.Site p ι × (Coord ι → ℂ)

namespace Vertex

variable {p : Pole} {ι : Type} (x : Vertex p ι) (z0 : ℂ)

noncomputable abbrev site : Holonomy.Site p ι := x.1
noncomputable abbrev slope : Coord ι → ℂ := x.2
noncomputable abbrev z : Coord ι → ℂ := x.site.z

/-- Coordinate pair (z, slope). -/
def state := (x.z, x.slope)

/-- Correspondence through σ. -/
def Rel (σ : Gal(ℂ/ℚ)) (x y : Vertex p ι) : Prop :=
  Holonomy.Site.Rel σ x.site y.site ∧ ∀ i, σ (x.slope i) = y.slope i

/-- Arc evaluation (for small z0). -/
def eval : Holonomy.Site p ι := x.site.ray x.slope z0

/-- Safe-to-evaluate. -/
def Sees : Prop := x.site.Sees (x.z + z0 • x.slope)

@[simp] theorem eval_zero : x.eval 0 = x.site := Holonomy.Site.ray_zero ..

@[simp] theorem sees_zero : x.Sees 0 := by simp [Sees,z]

@[fun_prop] theorem continuous_z : Continuous (z (p := p) (ι := ι)) :=
  Holonomy.Site.continuous_z.comp continuous_fst

theorem continuous_state : Continuous (state (p := p) (ι := ι)) :=
  continuous_z.prodMk continuous_snd

variable {x z0}

theorem Sees.atDot (h : x.Sees z0) (i) :
    (x.site i).Sees (x.z i + z0 * x.slope i) := h i

theorem eval_apply (x : Vertex p ι) (s) (i) :
    x.eval s i = (x.site i).go (x.z i + s * x.slope i) := rfl

theorem Sees.z_eval (h : x.Sees z0) :
    (x.eval z0).z = x.z + z0 • x.slope := Holonomy.Site.z_go h

theorem arc_data :
    Continuous (fun a : Vertex p ι × ℂ =>
      (a.1.site, a.1.z + a.2 • a.1.slope)) :=
  continuous_fst.fst.prodMk
    ((continuous_z.comp continuous_fst).add (continuous_snd.smul continuous_fst.snd))

theorem Sees.cont (h : x.Sees z0) :
    ContinuousAt (fun a : Vertex p ι × ℂ => a.1.eval a.2) (x,z0) :=
  (Holonomy.Site.continuousAt_go h).comp (x := (x,z0))
    (f := fun a : Vertex p ι × ℂ => (a.1.site,a.1.z + a.2 • a.1.slope))
    arc_data.continuousAt

theorem tendsto_eval {A : Type*} {f : Filter A} {X : A → Vertex p ι} {s : A → ℂ}
    (hx : Tendsto X f (𝓝 x)) (hs : Tendsto s f (𝓝 0)) :
    Tendsto (fun i => (X i).eval (s i)) f (𝓝 x.site) := by
  rw [← x.eval_zero]
  exact x.sees_zero.cont.tendsto.comp (hx.prodMk_nhds hs)

variable [Fintype ι]

theorem Sees.nhds (h : x.Sees z0) :
    ∀ᶠ a : Vertex p ι × ℂ in 𝓝 (x,z0), a.1.Sees a.2 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun a : Vertex p ι × ℂ =>
      (a.1.site i, (a.1.z + a.2 • a.1.slope) i)) :=
    ((continuous_apply i).comp arc_data.fst).prodMk ((continuous_apply i).comp arc_data.snd)
  exact (hc.continuousAt (x := (x,z0))).eventually (Dot.sees_open.eventually_mem (h i))

theorem Sees.dist_eval {y : Vertex p ι} (hx : x.Sees z0) (hy : y.Sees z0)
    (hs : ‖z0‖ ≤ 1) :
    dist (x.eval z0).z (y.eval z0).z ≤ 2 * dist x.state y.state := by
  rw [hx.z_eval, hy.z_eval, two_mul]
  apply (dist_add_add_le ..).trans
  refine add_le_add (le_max_left ..) ?_
  apply le_trans _ (show dist x.slope y.slope ≤ dist x.state y.state from le_max_right ..)
  rw [dist_smul₀]
  exact mul_le_of_le_one_left dist_nonneg hs

end Vertex

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
