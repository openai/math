module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch.PitchSlide
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint bound on a pair
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag

namespace Belt
variable {C : Ac} [Abel C] {Z : Type*} {V : Tag C Z} {b b' : Belt V}
    {L : Length C ℝ} {S S' : Share V} {q : ℝ}

lemma Filled.tail (f : b.Filled L S q) :
    (b.hit b.y).x.range ≤ S.x ∧ L.sb S.x ≤ L.sb (b.hit b.y).x.range + 2*q := by
  have eq : b.slide.x ≫ₐ b.tap.x = (b.hit b.y).x := by
    change (b.down _ _).x ≫ₐ (b.down _ _).x ≫ₐ b.pin.x.hom = (b.down _ _).x ≫ₐ b.pin.x.hom
    rw [← Mor.seq_assoc,f.knit.seq f.room_y f.room_x.1 f.room_x.2]
  rw [← eq]
  have low : b.r b.z - q ≤ L.sb (b.slide.x ≫ₐ b.tap.x).range := f.purse.lower
  exact ⟨(Mor.range_seq_le ..).trans f.purse.covers, by linarith [f.purse.ceiling]⟩

lemma Filled.both (f : b.Filled L S q) (g : b'.Filled L S' q) {r : ℝ}
    (bound : L.sb ((b.hit b.y).x.range ⊔ (b'.hit b'.y).x.range) ≤ r) :
    L.sb (S.x ⊔ S'.x) ≤ r + 4*q := by
  obtain ⟨i,h⟩ := f.tail
  obtain ⟨j,k⟩ := g.tail
  linarith [L.modular S.x S'.x,L.modular (b.hit b.y).x.range (b'.hit b'.y).x.range,
    L.sb_mono (inf_le_inf i j)]

end Belt

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF (bowl s.U v.lamp).C C}
    {p : Plan s v Z} {i : ℕ} {z : Z} {a : Bool}


private lemma both_spots {x : Qty} {u u' : ℚ} {A : Batch M.N}
    {b b' : Belt ((p.tag i z x A).post F)} {q r : ℝ}
    (scale : F.Scales 1)
    (f : b.Filled (len _) ((p.cut i z a x u A).post F) q)
    (f' : b'.Filled (len _) ((p.cut i z (!a) x u' A).post F) q)
    (bound : (len _).sb ((b.hit b.y).x.range ⊔ (b'.hit b'.y).x.range) ≤ r) :
    (len _).sb (p.spot i z a x u A ⊔ p.spot i z (!a) x u' A) ≤ r + 4*q := by
  rw [← scale.sb_eq, scale.exact.sub_sup]
  exact f.both f' bound

namespace Pitch

variable [LengthComplete (bowl s.U v.lamp).C] {D : Pitch p i z} {ok : D.Stamp}

lemma duet (l : D.Works ok) {w u u' δ ε} (g : D.Admits ok a w u (ε/5))
    (g' : D.Admits ok (!a) w u' (ε/5))
    {A m E c} (h : Slot (M := M) s A m w E c)
    (r : (len _).sb (D.streak a w (u+2*D.d a) (.word A E) ⊔
      D.streak (!a) w (u'+2*D.d (!a)) (.word A E)) ≤ c * δ + (ε/5)*c) :
    (len _).sb (p.spot i z a w u (.word A E) ⊔ p.spot i z (!a) w u' (.word A E)) ≤
      c * δ + ε*c := by
  obtain ⟨cn,f⟩ := g.worn h
  obtain ⟨_,f'⟩ := g'.worn h
  obtain ⟨t,k⟩ := f.token
  rw [show c * δ + ε*c = (c * δ + (ε/5)*c) + 4*((ε/5)*c) by ring]
  apply both_spots l.scale (f.filled l cn k g.quiet) (f'.filled l cn k g'.quiet)
  change (len _).sb ((_ ≫ₐ t.x.hom).range ⊔ (_ ≫ₐ t.x.hom).range) ≤ _
  erw [Mor.range_seq,Mor.range_seq,← Mor.push_sup]
  exact ((len _).sb_push_le _ _).trans r
