module
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fuse
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! # Full fan geometry for axes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Lab XP

namespace Glint
variable (F : Face)

/-- Axis zero and face rays. -/
def rays (v : Qty) : Option F → Qty := duo (F.rays) v

def dimensions (s : ℕ → ℕ) : Option F → ℕ := duo (F.degrees s) (F.light s)

abbrev lot (s : ℕ → ℕ) (v : Qty) : Daylot (Option F) := ⟨rays F v,dimensions F s⟩

abbrev base (v) := (lot F 0 v).stencil F

lemma rayPack (i : F) : F.pack (F.rays i) = Euler.axis i := by
  rw [← F.extend_axis,F.pack_extend]

lemma axisSpec (i : F) :
    only ℚ (Euler.axis i) = Euler.axis (some i) := by
  classical
  funext j
  cases j <;> simp [Euler.axis_eq_single,Pi.single_apply]

def park (x : Qty) := only ℚ (F.pack x)

lemma project (v) : (base F v).mat.comp (only ℚ) = LinearMap.id :=
  Euler.linearMap_ext fun i => by
    rw [LinearMap.comp_apply,axisSpec,Stencil.mat_axis]
    exact rayPack F i

lemma park_label (x v) : (base F v).label (park F x) = F.pack x := by
  rw [Stencil.label,park,← LinearMap.comp_apply,project]
  exact zero_add _

lemma full (v) : (base F v).Full := by
  intro x
  exact ⟨only ℚ x,by rw [← LinearMap.comp_apply,project];rfl⟩



lemma enters {v} (h : F.White v) : (base F v).route.Enters (orthant _) F.cone := by
  apply (full F v).enters_of_dir
  intro i
  refine orthant_nn.mpr (fun j => ?_)
  have nn : 0 ≤ rays F v i := by
    cases i with
    | none => exact h.nonneg
    | some i => exact (F.sun_rays i).nonneg
  change (0 : ℝ) ≤ ↑(rays F v i j)
  exact_mod_cast nn j

lemma covers (v) : (base F v).Covers F.cone := by
  rw [(full F v).covers_iff]
  intro x hx
  apply pos_of_nn_nhds
  refine Filter.mem_of_superset hx.mem fun y hy => ?_
  let := Fintype.ofFinite F
  rw [← Euler.sum_smul_axis y]
  apply NN.sum
  intro i _
  refine NN.smul ?_ ((orthant_pos.mp hy i).le)
  have d := Stencil.safe_iff.mp (full F v).enters.toSafe (some i)
  change (base F v).cone.NN (qr (F.pack (F.rays i))) at d
  simpa [rayPack] using d

lemma ok {v} (n : F.Nonempty) (h : F.White v) (s) : (lot F s v).Ok F s where
  sun
    | some i => F.sun_rays i
    | none => Fee.sunray n (colorless_live h (a := 1) one_pos)
  height
    | some i => F.degrees_eq s i
    | none => Fee.height (colorless_live h (a := 1) one_pos) s

lemma park_paid {c : Option F → Fee}
    (hc : ∀ i, c (some i) = colorless (F.rays i)) (x : Qty) (b : ℚ) :
    (Fee.shifted F b c).label (park F x) = duo (F.pack x) b := by
  have H : (Fee.shifted F b c).mat.comp (only ℚ) = only ℚ :=
    Euler.linearMap_ext fun i => by
      rw [LinearMap.comp_apply,axisSpec,Stencil.mat_axis]
      change Fee.label F (c _) = _
      rw [hc]
      exact (congrArg (only ℚ) (rayPack F i)).trans (axisSpec F i)
  rw [Stencil.label,park,← LinearMap.comp_apply,H]
  change duo (F.pack 0) b + duo _ 0 = _
  rw [duo_add,map_zero,zero_add,add_zero]

section
variable {σ : Type} [Finite σ] {s : Stencil σ F} {t : Stencil σ (Option F)}

/-- Paired stencils. -/
structure White (s : Stencil σ F) (t : Stencil σ (Option F)) : Prop where
  origin : t.origin = only ℚ s.origin
  dir (i : σ) : t.dir i = only ℚ (s.dir i)

variable {F}

lemma White.vec (h : White F s t) : t.mat = (only ℚ).comp s.mat :=
  Euler.linearMap_ext fun i => by simp [h.dir]

lemma White.label (h : White F s t) (q) : t.label q = only ℚ (s.label q) := by
  rw [Stencil.label,Stencil.label,h.origin,h.vec,LinearMap.comp_apply,map_add]

lemma White.route (h : White F s t) (z) : t.route z = railPath F (s.route z) := by
  rw [Stencil.route_apply,Stencil.route_apply,h.origin,h.vec,railPath,Route.ofRat_apply,
    map_sub,cx_rc,rx_qr]
  exact congrArg (· - _) (congrArg (fun p : Route σ (Option F) => p z)
    (Route.ofRat_comp (only ℚ) s.mat))

end

lemma white (v) : White F (base F v) (Fee.shifted F 0 (colorless ∘ rays F v)) where
  origin := congrArg (only ℚ) (map_zero F.pack)
  dir _ := rfl

end Glint

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
