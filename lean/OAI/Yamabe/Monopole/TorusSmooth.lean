module
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.GaugeGroup

namespace OAI

/-!
# Smooth diagonal inclusion and smooth centralizer groups
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole
open Manifolds

namespace DiagonalTorus

def liftG : DiagonalTorus →G CoveringGaugeGroup :=
  ⟨lift, by
    change Smooth ⊤ (fun d : DiagonalTorus => CoveringGaugeGroup.mk (fun i => Sp1.diagG (d i.castSucc)) (d 3))
    exact CoveringGaugeGroup.smooth_iff.mpr ⟨fun i => Sp1.diagG.smooth.comp (smooth_apply i.castSucc), smooth_apply 3⟩⟩

@[simp] theorem liftG_apply (d : DiagonalTorus) : liftG d = lift d := rfl

def gauG : DiagonalTorus →G GaugeGroup := GaugeGroup.proj.comp liftG

@[simp] theorem gauG_apply (d : DiagonalTorus) : gauG d = gauge d := rfl

def pairingG (w : Fin 4 → ℤ) : DiagonalTorus →G Circle :=
  ⟨pairing w, by
    change Smooth ⊤ (fun d => pairing w d)
    simp only [pairing_apply, Fin.prod_univ_four]
    repeat' apply Smooth.gmul
    all_goals exact (smooth_apply _).gzpow _⟩

@[simp] theorem pairingG_apply (w) (d : DiagonalTorus) : pairingG w d = pairing w d := rfl

end DiagonalTorus

/-- Smooth subgroup `Centralizer s`; wrapped to pin its Lie coordinates. -/
def CentralizerGroup (s : Finset (Fin 3)) : Type := Centralizer s

namespace CentralizerGroup

section
variable (s : Finset (Fin 3))
instance : Group (CentralizerGroup s) := show Group (Centralizer s) from inferInstance
instance : MetricSpace (CentralizerGroup s) := show MetricSpace (Centralizer s) from inferInstance
instance : IsTopologicalGroup (CentralizerGroup s) :=
    show IsTopologicalGroup (Centralizer s) from inferInstance
instance : CompactSpace (CentralizerGroup s) := show CompactSpace (Centralizer s) from inferInstance
instance : PathConnectedSpace (CentralizerGroup s) :=
    show PathConnectedSpace (Centralizer s) from inferInstance
instance : Space (CentralizerGroup s) := show Space (Centralizer s) from inferInstance
end

variable {s s' : Finset (Fin 3)} (x y : CentralizerGroup s)

@[coe] def val : GaugeGroup := x.1

instance : CoeOut (CentralizerGroup s) GaugeGroup := ⟨val⟩

@[ext] theorem ext {x y : CentralizerGroup s} (e : (x : GaugeGroup) = y) : x = y :=
  Subtype.ext e

theorem val_injective : Function.Injective (val (s := s)) := fun _ _ => ext

@[simp] theorem val_inj : (x : GaugeGroup) = y ↔ x = y := val_injective.eq_iff

@[simp] theorem val_mem : (x : GaugeGroup) ∈ Centralizer s := x.2

def mk (g : GaugeGroup) (h : g ∈ Centralizer s) : CentralizerGroup s := ⟨g,h⟩

@[simp] theorem val_mk (g : GaugeGroup) (h : g ∈ Centralizer s) : (mk g h : GaugeGroup) = g := rfl

@[simp] theorem mk_val : mk x x.val_mem = x := rfl

@[simp] theorem val_one : ((1 : CentralizerGroup s) : GaugeGroup) = 1 := rfl
@[simp] theorem val_mul : ((x * y : CentralizerGroup s) : GaugeGroup) = (x : GaugeGroup) * y := rfl
@[simp] theorem val_inv : ((x⁻¹ : CentralizerGroup s) : GaugeGroup) = (x : GaugeGroup)⁻¹ := rfl
@[simp] theorem val_div : ((x / y : CentralizerGroup s) : GaugeGroup) = (x : GaugeGroup) / y := rfl
@[simp] theorem val_pow (n : ℕ) : ((x ^ n : CentralizerGroup s) : GaugeGroup) = (x : GaugeGroup)^n := rfl
@[simp] theorem val_zpow (n : ℤ) : ((x ^ n : CentralizerGroup s) : GaugeGroup) = (x : GaugeGroup)^n := rfl

theorem isometry_val : Isometry (val (s := s)) := fun _ _ => rfl

section
variable {X : Type*} [TopologicalSpace X] [Space X] {f : X → CentralizerGroup s}

theorem sw_iff {n r p} : SmoothWithin n f r p ↔ SmoothWithin n (fun q => (f q : GaugeGroup)) r p :=
  smoothWithin_subtype_iff

theorem smooth_iff {n} : Smooth n f ↔ Smooth n (fun q => (f q : GaugeGroup)) :=
  forall_congr' fun _ => sw_iff

end

theorem smooth_val : Smooth ⊤ (val (s := s)) :=
  (smooth_iff (f := id)).mp smooth_id

instance : SmoothGroup (CentralizerGroup s) where
  smooth_mul := smooth_iff.mpr ((smooth_val.comp smooth_fst).gmul (smooth_val.comp smooth_snd))
  smooth_inv := smooth_iff.mpr smooth_val.ginv

/-- Inclusion in the effective gauge group. -/
def sub (s) : CentralizerGroup s →G GaugeGroup :=
  ⟨(Centralizer s).subtype, smooth_val⟩

@[simp] theorem sub_apply : sub s x = (x : GaugeGroup) := rfl

def lift {X : Type*} [Group X] [TopologicalSpace X] [Space X]
    (f : X →G GaugeGroup) (h : ∀ p, f p ∈ Centralizer s) : X →G CentralizerGroup s :=
  ⟨f.toMonoidHom.codRestrict (Centralizer s) h, smooth_iff.mpr f.smooth⟩

@[simp] theorem val_lift {X : Type*} [Group X] [TopologicalSpace X] [Space X]
    (f : X →G GaugeGroup) (h : ∀ p, f p ∈ Centralizer s) (p : X) :
    (lift f h p : GaugeGroup) = f p := rfl

/-- Inclusion when enlarging the centralizer. -/
def incl (h : s ⊆ s') : CentralizerGroup s →G CentralizerGroup s' :=
  lift (sub s) fun x => Centralizer.mono h x.val_mem

@[simp] theorem val_incl (h : s ⊆ s') : (incl h x : GaugeGroup) = x := rfl

/-- Diagonal map. -/
def diag (s) : DiagonalTorus →G CentralizerGroup s :=
    lift DiagonalTorus.gauG (fun d => DiagonalTorus.gauge_mem d s)

@[simp] theorem val_diag (d : DiagonalTorus) : (diag s d : GaugeGroup) = DiagonalTorus.gauge d := rfl

theorem diag_surjective : Function.Surjective (diag ∅) := by
  intro x
  have h := x.val_mem
  rw [Centralizer.empty] at h
  rcases h with ⟨d,e⟩
  exact ⟨d, ext e⟩

theorem conj_diag : ∃ d, IsConj x (diag s d) := by
  rcases Centralizer.conj_diag x.val_mem with ⟨d,k,hk,e⟩
  refine ⟨d, IsConj.symm ?_⟩
  exact isConj_iff.mpr ⟨mk k hk, ext e⟩

instance : CommGroup (CentralizerGroup ∅) where
  __ := (inferInstance : Group (CentralizerGroup ∅))
  mul_comm x y := by
    rcases diag_surjective x with ⟨a,rfl⟩
    rcases diag_surjective y with ⟨b,rfl⟩
    rw [← map_mul, ← map_mul, mul_comm a]

end CentralizerGroup
end Yamabe.Monopole

end

end OAI
