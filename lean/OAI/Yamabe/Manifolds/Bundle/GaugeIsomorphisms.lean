module
public import OAI.Yamabe.Manifolds.SmoothVariants
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-! # Rotation/adjoint projections and Gauge API -/

public section

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X Y : Type}

section

@[simp] theorem rotationBundle_one : (1 : Bundle X SpinGaugeGroup).rotationBundle = 1 := push_one SpinGaugeGroup.rot

theorem rotationBundle_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).rotationBundle = B.rotationBundle.pull f := rfl

@[simp] theorem adjointGaugeBundle_one : (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle = 1 := push_one SpinGaugeGroup.adj

theorem adjointGaugeBundle_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).adjointGaugeBundle = B.adjointGaugeBundle.pull f := rfl

variable [TopologicalSpace X] [Space X]
  {B C : Bundle X SpinGaugeGroup} {n : ℕ∞} {u : X → SpinGaugeGroup} {s : Set X} {x : X}

@[aos]
theorem RegularWithin.rotationBundle (h : B.RegularWithin n s x) :
    B.rotationBundle.RegularWithin n s x :=
  h.push SpinGaugeGroup.rot

@[aos]
theorem SmoothBundleMapWithin.rotationBundle (h : B.SmoothBundleMapWithin C n u s x) :
    B.rotationBundle.SmoothBundleMapWithin C.rotationBundle n (SpinGaugeGroup.rot ∘ u) s x :=
  h.push SpinGaugeGroup.rot

@[aos]
theorem RegularWithin.adjointGaugeBundle (h : B.RegularWithin n s x) :
    B.adjointGaugeBundle.RegularWithin n s x :=
  h.push SpinGaugeGroup.adj

@[aos]
theorem SmoothBundleMapWithin.adjointGaugeBundle (h : B.SmoothBundleMapWithin C n u s x) :
    B.adjointGaugeBundle.SmoothBundleMapWithin C.adjointGaugeBundle n (SpinGaugeGroup.adj ∘ u) s x :=
  h.push SpinGaugeGroup.adj

end

/-! ## Gauge isomorphisms -/

variable [TopologicalSpace X] [Space X]
  {B C D : Bundle X SpinGaugeGroup} {m n : ℕ∞} {u v : X → SpinGaugeGroup} {s t : Set X}

theorem Gauge.gaugeOn (hu : B.Gauge C n u) : B.GaugeOn C n u s :=
  ⟨hu.smoothBundleMap.smoothBundleMapOn, fun x _ => hu.rotationBundle x⟩

@[simp] theorem gaugeOn_univ : B.GaugeOn C n u Set.univ ↔ B.Gauge C n u := by
  simp [GaugeOn, Gauge]

theorem Gauge.of_le (hu : B.Gauge C n u) (hm : m ≤ n) : B.Gauge C m u :=
  ⟨hu.smoothBundleMap.of_le hm, hu.rotationBundle⟩

theorem GaugeOn.of_le (hu : B.GaugeOn C n u s) (hm : m ≤ n) : B.GaugeOn C m u s :=
  ⟨hu.smoothBundleMapOn.of_le hm, hu.rotationBundle⟩

theorem GaugeOn.mono (hu : B.GaugeOn C n u s) (ht : t ⊆ s) : B.GaugeOn C n u t :=
  ⟨hu.smoothBundleMapOn.mono ht, fun x hx => hu.rotationBundle x (ht hx)⟩

theorem GaugeOn.congr (hu : B.GaugeOn C n u s) (hv : ∀ x ∈ s, v x = u x) :
    B.GaugeOn C n v s :=
  ⟨hu.smoothBundleMapOn.congr hv, fun x hx => by rw [hv x hx, hu.rotationBundle x hx]⟩

theorem Gauge.one : B.Gauge B n (fun _ => 1) :=
  ⟨smoothBundleMap_one, fun _ => map_one _⟩

theorem GaugeOn.one : B.GaugeOn B n (fun _ => 1) s :=
  Gauge.one.gaugeOn

theorem Gauge.mul (hu : C.Gauge D n u) (hv : B.Gauge C n v) :
    B.Gauge D n (fun x => u x * v x) :=
  ⟨hu.smoothBundleMap.mul hv.smoothBundleMap, fun x => by simp [hu.rotationBundle, hv.rotationBundle]⟩

theorem GaugeOn.mul (hu : C.GaugeOn D n u s) (hv : B.GaugeOn C n v s) :
    B.GaugeOn D n (fun x => u x * v x) s :=
  ⟨hu.smoothBundleMapOn.mul hv.smoothBundleMapOn, fun x hx => by simp [hu.rotationBundle x hx, hv.rotationBundle x hx]⟩

theorem Gauge.inv (hu : B.Gauge C n u) :
    C.Gauge B n (fun x => (u x)⁻¹) :=
  ⟨hu.smoothBundleMap.inv, fun x => by simp [hu.rotationBundle]⟩

theorem GaugeOn.inv (hu : B.GaugeOn C n u s) :
    C.GaugeOn B n (fun x => (u x)⁻¹) s :=
  ⟨hu.smoothBundleMapOn.inv, fun x hx => by simp [hu.rotationBundle x hx]⟩

theorem Gauge.rotationBundle_comp (hu : B.Gauge C n u) : SpinGaugeGroup.rot ∘ u = fun _ => 1 :=
  funext hu.rotationBundle

variable [TopologicalSpace Y] [Space Y] {f : Y → X} {r : Set Y}

theorem GaugeOn.pull (hu : B.GaugeOn C n u s) (hf : SmoothOn n f r) (hs : Set.MapsTo f r s) :
    (B.pull f).GaugeOn (C.pull f) n (u ∘ f) r :=
  ⟨hu.smoothBundleMapOn.pull hf hs, fun _y hy => hu.rotationBundle _ (hs hy)⟩

theorem Gauge.pull_smoothOn (hu : B.Gauge C n u) (hf : SmoothOn n f r) :
    (B.pull f).GaugeOn (C.pull f) n (u ∘ f) r :=
  ⟨hu.smoothBundleMap.pull_smoothOn hf, fun y _ => hu.rotationBundle (f y)⟩

theorem Gauge.pull (hu : B.Gauge C n u) (hf : Smooth n f) :
    (B.pull f).Gauge (C.pull f) n (u ∘ f) :=
  ⟨hu.smoothBundleMap.pull hf, fun y => hu.rotationBundle (f y)⟩

end Yamabe.Manifolds.Bundle

end

end OAI
