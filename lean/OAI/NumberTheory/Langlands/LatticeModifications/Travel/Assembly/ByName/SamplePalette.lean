module

public import OAI.NumberTheory.Langlands.LatticeModifications.PrismPalette
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore

/-!
# Connectedness for unary assemblies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {Leg I K : Type} {J : K → Type} {c : ClockData Leg} {u : UFrame I} {v : ∀ k, UFrame (J k)}

namespace Travel.Assembly

variable [Fintype Leg] {w : UFrame K} {N : Type*} {N' : K → Type*}
variable {R : Realm u (Palette c u) N} {R' : ∀ k, Realm (v k) (Palette c (v k)) (N' k)}
variable {S : Assembly R w R'}

/-- Pairs match by namewise compatibility of their colors. -/
structure ByName (S : Assembly R w R') (slot : ℕ)
    (P : (I → c.Color) → Prop) (P' : ∀ k, (J k → c.Color) → Prop)
    (W : ∀ k, (I → c.Color) → (J k → c.Color) → Prop) : Prop where
  left {x} : R.pal x ↔ x.Pal slot P
  right : ∀ᶠ k in w.f, ∀ ⦃x⦄, (R' k).pal x ↔ x.Pal slot (P' k)
  weld {x x'} : S.weld x x' ↔ ∀ᶠ k in w.f, Ramp.Weld (W k) x.toRamp (x' k).toRamp

namespace ByName

variable {slot : ℕ} {P : (I → c.Color) → Prop} {P' : ∀ k, (J k → c.Color) → Prop}
variable {W : ∀ k, (I → c.Color) → (J k → c.Color) → Prop} (h : S.ByName slot P P' W)
variable {x y : Palette c u} {x' y' : ∀ k, Palette c (v k)}
include h

lemma patch (hx : S.Match x x') (hy : S.Match y y') :
    S.Match (x.patch y) (fun k => (x' k).patch (y' k)) := by
  refine ⟨h.left.mpr ((h.left.mp hx.left).patch (h.left.mp hy.left)), ?_,
    fun k => congrArg₂ (· ∪ ·) (hx.shape k) (hy.shape k), h.weld.mpr ?_⟩
  · filter_upwards [h.right, hx.right, hy.right] with _ p a b
    exact p.mpr ((p.mp a).patch (p.mp b))
  · filter_upwards [h.weld.mp hx.weld, h.weld.mp hy.weld] with k a b
    exact a.patch b (hx.shape k)

lemma rename (hx : S.Match x x') (n) :
    S.Match (x.rename n) (fun k => (x' k).rename n) := by
  refine ⟨h.left.mpr ((h.left.mp hx.left).rename n), ?_,
    fun k => congrArg (Finset.map _) (hx.shape k), h.weld.mpr ?_⟩
  · filter_upwards [h.right, hx.right] with _ p a
    exact p.mpr ((p.mp a).rename n)
  · exact (h.weld.mp hx.weld).mono (fun _ a => a.rename n)

lemma connected : S.Connected := by
  intro x x' y y' hx hy
  obtain ⟨n, hd⟩ := x.toRamp.rename_disjoint (shape x ∪ shape y)
  have ha := h.rename hx n
  change Disjoint (shape (x.rename n)) _ at hd
  rw [Finset.disjoint_union_right] at hd
  refine ⟨_, _, _, _, _, _, ha, h.patch ha hx, h.patch ha hy,
    Ramp.le_patch_right hd.1, Ramp.le_patch, Ramp.le_patch_right hd.2, Ramp.le_patch,
    .of_forall (fun k => Ramp.le_patch_right ?_), .of_forall (fun _ => Ramp.le_patch),
    .of_forall (fun k => Ramp.le_patch_right ?_), .of_forall (fun _ => Ramp.le_patch)⟩
  · exact (congrArg₂ Disjoint (ha.shape k) (hx.shape k)).mp hd.1
  · exact (congrArg₂ Disjoint (ha.shape k) (hy.shape k)).mp hd.2

end ByName

end Travel.Assembly

end OAI.NumberTheory.Langlands.LatticeModifications
