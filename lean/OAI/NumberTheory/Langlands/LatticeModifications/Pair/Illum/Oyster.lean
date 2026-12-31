module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus

/-!
# Pearls at every width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo Filter

variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {F : Face}

lemma oyster (h : Primed U p s F m) {q} (wq : F.White q) :
    ∃ x : Pearl f U m F, x.fare = q ∧ ∀ᶠ i in U.f, x.year i = q := by
  have w : Placeable (m.station U F) (m.mark F) :=
    .of_final h.staff.finalMarker (h.staff.canon.normal.mark.mono (fun _ => And.right))
  obtain ⟨A,v,y,_⟩ := w.place h.adjusted wq
    (w.spare.mono (Eventually.of_forall fun _ => Finset.empty_subset _))
    (Eventually.of_forall fun _ => Kit.empty_before _ _)
  obtain ⟨B,foc,e⟩ := ammo h.retune rfl v.toMark (v.forMark.mono fun _ h => h.2.1)
  obtain ⟨b,_,valid,af⟩ := h.pump foc (zero_le_one' ℝ)
  exact ⟨⟨_, rfl, valid, af⟩, rfl, (e.and y).mono fun _ h => h.1.trans h.2⟩

lemma Pearl.joint {t : Twin} (h : Ready U p s t m)
    (x : Pearl f U m t.fx) (y : Pearl f U m t.fy) :
    Hold.Wave _ U m t.face (x.slate.box.mul y.slate.box)
      (x.fare+y.fare) (x.year+y.year) 1 := by
  simpa only [one_mul] using! h.estate.merge false x.wave y.wave

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
