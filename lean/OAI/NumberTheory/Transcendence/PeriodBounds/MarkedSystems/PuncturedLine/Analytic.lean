module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.Geo.An.Sol
import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-!
# Coordinates on a cage

For *Arithmetic estimates*. The map from points on the cage to pairs (base
point, coordinate w) is an open embedding and analytic chart.

Adaptation/credits: especially Curves.SolMaps and Curves.Cover.Analytic,
PeriodRelations.Adelic.Relative.Functoriality, Geo/An.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Analytic _root_.Topology Polynomial

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {T : Type*}

-- Localizing: coordinatewise closure criterion (used for continuity
-- and analyticity). No Sol topology needed here.
lemma family_localize (S : Submonoid A) [IsLocalization S B] (u : T → B →+* ℂ)
    (P : (T → ℂ) → Prop)
    (hdiv : ∀ f g, P f → P g → (∀ t, g t ≠ 0) → P (fun t => f t / g t))
    (ha : ∀ a, P (fun t => u t (algebraMap A B a))) (b : B) :
    P (fun t => u t b) := by
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj S b
  have ne t := ((IsLocalization.map_units B s).map (u t)).ne_zero
  have e t : u t b = u t (algebraMap A B a) / u t (algebraMap A B s) :=
    (eq_div_iff (ne t)).mpr (by rw [← map_mul, h])
  rw [funext e]
  exact hdiv _ _ (ha a) (ha s) ne

end

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A[X] B] {T : Type*}

lemma family_poly_localize (S : Submonoid A[X]) [IsLocalization S B] (u : T → B →+* ℂ)
    (P : (T → ℂ) → Prop)
    (hadd : ∀ f g, P f → P g → P (fun t => f t + g t))
    (hmul : ∀ f g, P f → P g → P (fun t => f t * g t))
    (hdiv : ∀ f g, P f → P g → (∀ t, g t ≠ 0) → P (fun t => f t / g t))
    (ha : ∀ a, P (fun t => u t (algebraMap A[X] B (C a))))
    (hx : P (fun t => u t (algebraMap A[X] B X))) (b : B) :
    P (fun t => u t b) := by
  refine family_localize S u P hdiv (fun a => ?_) b
  induction a using Polynomial.induction_on with
  | C c => exact ha _
  | add p q ih jh => simp only [map_add]; exact hadd _ _ ih jh
  | monomial a n ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul]
    simp only [map_mul] at ih
    exact hmul _ _ ih hx

end

namespace PuncturedLineData

variable {A : Type} [CommRing A] (C : PuncturedLineData A) {T : Type*} [TopologicalSpace T]

lemma continuous_family (u : T → C.B →+* ℂ)
    (ha : ∀ a, Continuous (fun t => u t (algebraMap A C.B a)))
    (hw : Continuous (fun t => u t C.w)) (b : C.B) :
    Continuous (fun t => u t b) := by
  refine family_poly_localize (Submonoid.powers C.divisor) u Continuous
    (fun _ _ => Continuous.add) (fun _ _ => Continuous.mul)
    (fun _ _ => Continuous.div) (fun a => ?_) hw b
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact ha a

lemma regAt_family [Plots T] (u : T → C.B →+* ℂ) {t : T} {k : Reg}
    (ha : ∀ a, RegAt k (fun s => u s (algebraMap A C.B a)) t)
    (hw : RegAt k (fun s => u s C.w) t) (b : C.B) :
    RegAt k (fun s => u s b) t := by
  refine family_poly_localize (Submonoid.powers C.divisor) u (fun f => RegAt k f t)
    (fun _ _ => RegAt.add) (fun _ _ => RegAt.mul)
    (fun _ _ h g ne => h.div g (ne t)) (fun a => ?_) hw b
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact ha a

end PuncturedLineData

namespace Cage

variable {H : Hall} (C : Cage H)

def coords (x : C.W.Pt) : H.Pt × ℂ := (C.baseHom.pt x, x C.w)

def region : Set (H.Pt × ℂ) := {p | ∀ i ∈ C.holes, p.2 ≠ p.1 i}

lemma coords_mem (x : C.W.Pt) : C.coords x ∈ C.region := C.pt_clear x

@[simp] lemma coords_pt (x : H.Pt) (z : ℂ) (h) :
    C.coords (C.pt x z h) = (x, z) := by simp [coords]

lemma coords_range : Set.range C.coords = C.region := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr C.coords_mem) ?_
  rintro ⟨x,z⟩ h
  exact ⟨_, C.coords_pt x z h⟩

lemma isOpen_region : IsOpen C.region := by
  simp only [region, Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    isOpen_ne_fun continuous_snd ((Sol.continuous_apply _).comp continuous_fst)

lemma regAt_coords {k} (x : C.W.Pt) : RegAt k C.coords x := by
  have h : RegAt k C.baseHom.pt x :=
    Sol.regAt_iff.mpr <| .of_forall fun _ a => Sol.regAt_apply _ (C.baseHom.ψ a)
  exact h.prodMk (Sol.regAt_apply x C.w)

lemma holAt_coords (x : C.W.Pt) : HolAt C.coords x := C.regAt_coords x

@[fun_prop] lemma continuous_coords : Continuous C.coords :=
  continuous_iff_continuousAt.mpr fun x => (C.holAt_coords x).continuousAt

variable {T : Type*} [TopologicalSpace T]

lemma regAt_iff_coords [Plots T] {u : T → C.W.Pt} {k t} :
    RegAt k u t ↔ RegAt k (fun s => C.coords (u s)) t := by
  refine ⟨fun h => (C.regAt_coords _).comp h, fun h => Sol.regAt_iff.mpr ?_⟩
  filter_upwards [Sol.regAt_iff.mp h.fst, h.snd.eventually] with s hs hz
  exact C.regAt_family (fun t => (u t).toRingHom) hs hz

lemma holAt_iff_coords [Plots T] {u : T → C.W.Pt} {t} :
    HolAt u t ↔ HolAt (fun s => C.coords (u s)) t := C.regAt_iff_coords

def coordsHomeo : C.W.Pt ≃ₜ C.region where
  toFun x := ⟨_, C.coords_mem x⟩
  invFun p := C.pt p.val.1 p.val.2 p.property
  left_inv := C.pt_self
  right_inv p := Subtype.ext (C.coords_pt _ _ _)
  continuous_toFun := C.continuous_coords.subtype_mk _
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun p => RegAt.continuousAt (k := .hol)
      (C.regAt_iff_coords.mpr ?_)
    change RegAt .hol (fun q : C.region => C.coords (C.pt q.val.1 q.val.2 q.property)) p
    rw [show (fun q : C.region => C.coords (C.pt q.val.1 q.val.2 q.property)) = Subtype.val from funext fun q => C.coords_pt q.val.1 q.val.2 q.property]
    exact regAt_subtype_val

lemma isOpenEmbedding_coords : IsOpenEmbedding C.coords :=
  C.isOpen_region.isOpenEmbedding_subtypeVal.comp C.coordsHomeo.isOpenEmbedding

lemma continuous_iff_coords {u : T → C.W.Pt} :
    Continuous u ↔ Continuous (fun t => C.coords (u t)) :=
  C.isOpenEmbedding_coords.isEmbedding.continuous_iff

@[fun_prop] lemma continuous_pt {x : T → H.Pt} {z : T → ℂ}
    (hx : Continuous x) (hz : Continuous z) {h : ∀ t i, i ∈ C.holes → z t ≠ x t i} :
    Continuous (fun t => C.pt (x t) (z t) (h t)) := by
  simp only [C.continuous_iff_coords, coords_pt]
  exact hx.prodMk hz

lemma regAt_pt [Plots T] {x : T → H.Pt} {z : T → ℂ} {t k}
    (hx : RegAt k x t) (hz : RegAt k z t) {h : ∀ t i, i ∈ C.holes → z t ≠ x t i} :
    RegAt k (fun u => C.pt (x u) (z u) (h u)) t := by
  simp only [C.regAt_iff_coords, coords_pt]
  exact hx.prodMk hz

end Cage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
