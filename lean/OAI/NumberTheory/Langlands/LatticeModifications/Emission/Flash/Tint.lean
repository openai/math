module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Flash: control of subobjects
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable {F : Flash A b B}

local notation "P" => Heart.plan U A
local notation "Q" => Heart.plan V B
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

namespace Place

variable {X : ∀ i, (A i).C} {X' : ∀ j, (B j).C}
variable (x : F.Place X X')

/-- Row-by-row match of subobjects. -/
def Tint (s : ∀ i, Sb (X i)) (t : ∀ j, Sb (X' j)) : Prop :=
  ∀ᶠ i in U.f, ∃ u : ∀ j, Sb ((x.row i).val j),
    (x.row i).clasp.iso.hom.push ((F.E i).sub (s i)) =
      (Heart.plan (b.over i) B).sub _ u ∧
    ∀ᶠ j in (b.over i).f, u j ≍ t j

omit [Serre.Available] in
theorem switch_push {C : Ac} [Abel C] {R S : C} {r : Sb R} {s : Sb S}
    (h : R = S) (e : r ≍ s) : (switch R S).push r = s := by
  subst h e
  simp

/-- Match of subobjects in the combined step. -/
theorem Tint.push {x : F.Place X X'} (hx : (P).ok X)
    {s : ∀ i, Sb (X i)} {t : ∀ j, Sb (X' j)} (h : x.Tint s t) :
    (x.iso hx).hom.push (F.left.sub ((P).sub _ s)) =
      (right b B).sub ((Q).sub _ t) := by
  obtain ⟨u,h⟩ := U.eventually_exists.mp h
  have e : (x.up hx).hom.push (F.loft.sub ((P).sub _ s)) =
      (N).doubleSub (fun i => Heart.plan (b.over i) B) (x.mid hx) u := by
    rw [loft_sub]
    simp only [up,ULPlan.iso]
    rw [← ULPlan.sub_push]
    exact (N).sub_congr_ae _ (h.mono fun _ hi => hi.1)
  change ((fl b B).map (x.up hx).hom ≫ₐ (x.down hx).hom).push
    ((F.loft.seq (fl b B)).sub ((P).sub _ s)) = _
  rw [Mor.seq_push, F.loft_scales.exact.seq_sub, ← (fl_scales b B).exact.sub_push, e]
  erw [U.rankedFlat_sub b.over (fun _ j => (B j).C) (x.mid hx) u]
  unfold down
  simp only [Mor.IsIso.iso]
  erw [← ULPlan.sub_push]
  unfold right
  rw [UFrame.Reindex.ranked_sub]
  apply (Z).sub_congr_ae
  apply U.eventually_bind.mpr
  filter_upwards [h,x.eq] with i hi he
  filter_upwards [hi.2,he] with j hj he
  exact switch_push he hj

end Place
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
