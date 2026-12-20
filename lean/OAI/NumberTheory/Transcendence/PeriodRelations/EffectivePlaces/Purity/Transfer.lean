module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Weil
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarExtension
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Scalar transfer of excision
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S} {σ : R →+* S}

lemma Excise.transfer (E : H.Ext K σ (fun _ => True)) (flat : σ.Flat)
    [Excise H] : Excise K where
  les {A B C D} _ _ _ _ {u v f g} pb ex {a b c d} hu hv hf hg {i j} hij := by
    obtain ⟨e,δ,e',e'',hδ⟩ := Excise.les (H:=H) pb ex hu hv hf hg hij
    let t X := E.map (X:=X) trivial
    have bc X n : IsBC σ (t X n) := E.isBC trivial n
    obtain ⟨Δ,hΔ⟩ := (bc A i).exists_lift ((t D j).comp δ)
    simp only [LinearMap.comp_apply] at hΔ
    have pull {X Y} (r : X ⟶ Y) (n) (x) :
        K.pull r n (t Y n x) = t X n (H.pull r n x) :=
      (E.pull trivial trivial r n x).symm
    let P (n) := fun x : H.g B n × H.g C n => (t B n x.1,t C n x.2)
    have bp (n) : IsBC σ (P n) := (bc B n).prod (bc C n)
    have pair (n) (x) : pairPull K f g n (t D n x) = P n (pairPull H f g n x) :=
      Prod.ext (pull f n x) (pull g n x)
    have diff (x) : diffPull K u v i (P i x) = t A i (diffPull H u v i x) := by
      simp [diffPull,P,pull]
    refine ⟨IsBC.map_exact_or _ _ _ _ (bc D i) (bp i) (bc A i) (pair i) diff e (.inr flat),
      Δ, IsBC.map_exact_or _ _ _ _ (bp i) (bc A i) (bc D j) diff hΔ e' (.inr flat),
      IsBC.map_exact_or _ _ _ _ (bc A i) (bc D j) (bp j) hΔ (pair j) e'' (.inr flat), ?_⟩
    refine (bc A i).ext fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,pull,hΔ,hΔ,pull]
    exact congrArg _ (DFunLike.congr_fun hδ x)
