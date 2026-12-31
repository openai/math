module

import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.LatticeModifications.Perfection
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
import OAI.NumberTheory.Langlands.LatticeModifications.JetW
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Isomorphism jets at the standard lattice -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace jetPerf

open Langlands
open isoJet

section
variable [PerfectRing A p] [PerfectRing B p] (hl : 0 < l)

private def toArrow (g : jetPerf p k n E l A) : isoJet p k n E l A :=
  wjet l (Gauge.out hl (raw g))

private lemma toArrow_trunc (g : Gauge n E (WittVector p A)) :
    toArrow hl (trunc l g) = wjet l g :=
  wjet_eq.mpr (by simp)

private lemma map_toArrow (φ : A ⟶ B) (g : jetPerf p k n E l A) :
    toArrow hl ((jetPerf ..).map φ g) = (isoJet ..).map φ (toArrow hl g) := by
  obtain ⟨g,rfl⟩ := trunc_surj hl g
  rw [map_trunc, toArrow_trunc, toArrow_trunc, map_wjet]
end

variable (hl : 0 < l)

variable (p k n E) in
/-- Arrow on the standard lattice. -/
public def arrow : jetPerf p k n E l ⟶ isoJet p k n E l :=
  PerfectLocal.lift p (toArrow hl) (map_toArrow hl)

private lemma arrow_wjet [PerfectRing A p] (g : Gauge n E (WittVector p A)) :
    (arrow _ _ _ _ hl).app (trunc l g) = wjet l g := by
  rw [arrow, PerfectLocal.lift_app, toArrow_trunc]

public section

lemma arrow_trunc [PerfectRing A p] (g : Gauge n E (WittVector p A)) :
    (arrow _ _ _ _ hl).app (trunc l g) = isoJet.pt l (Lats.std p n E A)
      (Gauge.map (algebraMap _ _) g) := arrow_wjet ..

@[reassoc (attr := simp)] lemma arrow_src :
    arrow p k n E hl ≫ src .. = toPt _ ≫ latSpace.stdHom .. := by
  refine PerfectLocal.hom_ext p ?_
  intro A _ g
  obtain ⟨g,rfl⟩ := trunc_surj hl g
  rw [Space.comp_app, arrow_wjet, src_wjet]
  rfl

@[reassoc (attr := simp)] lemma arrow_tgt :
    arrow p k n E hl ≫ tgt .. = toPt _ ≫ latSpace.stdHom .. := by
  refine PerfectLocal.hom_ext p ?_
  intro A _ g
  obtain ⟨g,rfl⟩ := trunc_surj hl g
  rw [Space.comp_app, arrow_wjet, tgt_wjet]
  rfl

lemma src_arrow (g : jetPerf p k n E l A) :
    (src ..).app ((arrow _ _ _ _ hl).app g) = latSpace.std p n E A :=
  congrArg (·.app g) (arrow_src hl)

lemma tgt_arrow (g : jetPerf p k n E l A) :
    (tgt ..).app ((arrow _ _ _ _ hl).app g) = latSpace.std p n E A :=
  congrArg (·.app g) (arrow_tgt hl)

lemma lower_arrow (h : l ≤ u) (g : jetPerf p k n E u A) :
    (isoJet.lower h).app ((arrow _ _ _ _ (hl.trans_le h)).app g) =
      (arrow _ _ _ _ hl).app ((lower h).app g) := by
  have e : arrow p k n E (hl.trans_le h) ≫ isoJet.lower h =
      lower h ≫ arrow _ _ _ _ hl := by
    refine PerfectLocal.hom_ext p ?_
    intro A _ g
    obtain ⟨g,rfl⟩ := trunc_surj (hl.trans_le h) g
    rw [Space.comp_app, Space.comp_app, lower_trunc, arrow_wjet, arrow_wjet, lower_wjet]
  exact congrArg (·.app g) e

local instance : IsPerfect p (Space.pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩

variable [Finite E]

lemma arrow_one :
    (arrow p k n E hl).app (1 : jetPerf p k n E l A) =
      (isoJet.refl ..).app (latSpace.std p n E A) := by
  let f : Space.pt k ⟶ jetPerf p k n E l :=
    ⟨fun _ => 1, fun φ _ => (Gr.base_one _ φ).symm⟩
  have e : f ≫ arrow _ _ _ _ hl = latSpace.stdHom .. ≫ isoJet.refl .. := by
    refine PerfectLocal.hom_ext p ?_
    intro B _ _
    change (arrow p k n E hl).app (1 : jetPerf p k n E l B) = (isoJet.refl ..).app (latSpace.std p n E B)
    rw [← map_one (trunc l), arrow_trunc, map_one, ← Lats.pt_std, refl_pt]
  exact congrArg (·.app (show Space.pt k A from ⟨⟩)) e

lemma arrow_mul (g h : jetPerf p k n E l A) :
    (arrow _ _ _ _ hl).app (g*h) =
      follow ((arrow _ _ _ _ hl).app h) ((arrow _ _ _ _ hl).app g)
        ((tgt_arrow ..).trans (src_arrow ..).symm) := by
  let X := jetPerf p k n E l
  let j := arrow p k n E hl
  let f : X ×ₛ X ⟶ X := ⟨fun x => x.1 * x.2, fun φ x => (Gr.base_mul φ x.1 x.2).symm⟩
  let b : X ×ₛ X ⟶ isoJet p k n E l :=
    ⟨fun x => follow (j.app x.2) (j.app x.1) ((tgt_arrow ..).trans (src_arrow ..).symm),
     by intros; simp only [map_follow, ← Hom.naturality]; rfl⟩
  have e : f ≫ j = b := by
    refine PerfectLocal.hom_ext p ?_
    rintro B _ ⟨g,h⟩
    change j.app (g*h) = follow ..
    obtain ⟨g,rfl⟩ := trunc_surj hl g
    obtain ⟨h,rfl⟩ := trunc_surj hl h
    simp only [j, ← map_mul, arrow_trunc, follow_pt_eq]
  exact congrArg (·.app (g,h)) e

lemma arrow_square :
    IsPullback (arrow p k n E hl) (toPt _) (ends ..)
      (prod.lift (latSpace.stdHom ..) (latSpace.stdHom ..)) := by
  let j := arrow p k n E hl
  let c := prod.lift (latSpace.stdHom p k n E) (latSpace.stdHom p k n E)
  have e : j ≫ ends .. = toPt _ ≫ c := by apply prod.hom_ext <;> simp [j,c]
  have hi : IsIso (pb.lift _ _ e) := by
    apply PerfectEquiv.isIso (p := p)
    intro A _
    constructor
    · intro g h gh
      have ee : j.app g = j.app h := congrArg (fun x => x.val.1) gh
      obtain ⟨g,rfl⟩ := trunc_surj hl g
      obtain ⟨h,rfl⟩ := trunc_surj hl h
      simp only [j, arrow_wjet, wjet_eq] at ee
      apply raw.injective; rwa [raw_trunc, raw_trunc]
    · rintro ⟨⟨x,⟨⟩⟩,e⟩
      obtain ⟨g,rfl⟩ := exists_wjet (j := x) hl (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact ⟨trunc l g, Subtype.ext (Prod.ext (arrow_wjet hl g) rfl)⟩
  have s : IsPullback (pb.lift _ _ e) (toPt _) (pb.snd ..) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  exact s.paste_horiz (pb.isPullback ..)

lemma arrow_surj {i : isoJet p k n E l A}
    (hs : (src ..).app i = latSpace.std p n E A)
    (ht : (tgt ..).app i = latSpace.std p n E A) :
    ∃ g, (arrow _ _ _ _ hl).app g = i := by
  obtain ⟨g,hg,_⟩ := (arrow_square hl).exists_app i ⟨⟩ (Prod.ext hs ht)
  exact ⟨g,hg⟩

end
end jetPerf
end OAI.NumberTheory.Langlands.LatticeModifications
