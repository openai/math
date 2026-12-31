module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Book

/-!
# Axes of a sticker
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply Stereo PIT

section
variable {I : Type} {k : Sticker I}

lemma Stereo.Sticker.Focal.restart {p : PIT.Station I} (h : k.Focal p) (starts) :
    k.Focal {p with starts} :=
  ⟨⟨⟨⟨h.white, ⟨h.width.supports,h.width.current,h.width.le,h.width.upper⟩, h.allowed,
      h.marked,h.gate,h.trim⟩, h.plain⟩, h.forMark,h.strip,h.roleSpare⟩, h.same⟩

lemma Stereo.Sticker.Focal.station_onSlots
    {s : Theme I} {m : s.Records} {U : UFrame I} {f : Face}
    (h : k.Focal (m.station U f)) (R : Finset ℕ) :
    (k.onSlots R).Focal (m.station U (f.onSlots R)) := by
  let p := {m.station U f with starts := fun _ => Tokens.Steps}
  have slot : p.Slotted := by
    refine ⟨le_refl _, ?_, fun y => y.terms.mono fun _ => And.right⟩
    rintro A B ⟨g,n,v⟩ b
    exact ⟨g,n,v.mono fun i hi t ht => hi t (b i ht)⟩
  have ok : k.Focal p := h.restart _
  exact (ok.onSlots slot R).restart (m.station U (f.onSlots R)).starts

end

namespace Oasis
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {g : Dial l a}
  {I : Type} {U : UFrame I} {s : Script} {ask : Terrain l (fun _ => a) → s.Request}
  {x : Well l a U s}

namespace Well.Orders

variable {k : Sticker I} (h : x.Orders g k) (t : g.pair.Good)
include h t

lemma left : (k.onSlots {g.pair.x}).Focal (x.m.station U g.pair.fx) := by
  rw [← t.fx]
  exact h.1.station_onSlots _

lemma left_high : g.hi * g.j < (k.onSlots {g.pair.x}).fare g.left := by
  have m : (g.left.val).1 ∈ ({g.pair.x} : Finset ℕ) := by
    rw [← t.left]
    exact Finset.mem_image.mpr ⟨_,g.left.property,rfl⟩
  simpa only [Sticker.onSlots,Qty.onSlots,ite_eq_left m] using h.2.1

lemma right : (k.onSlots {g.pair.y}).Focal (x.m.station U g.pair.fy) := by
  rw [← t.fy]
  exact h.1.station_onSlots _

lemma right_high : g.hi * g.j < (k.onSlots {g.pair.y}).fare g.right := by
  have m : (g.right.val).1 ∈ ({g.pair.y} : Finset ℕ) := by
    rw [← t.right]
    exact Finset.mem_image.mpr ⟨_,g.right.property,rfl⟩
  simpa only [Sticker.onSlots,Qty.onSlots,ite_eq_left m] using h.2.2

lemma cat :
    ∀ᶠ i in U.f, CatWords ((k.onSlots {g.pair.x}).bag i)
      ((k.onSlots {g.pair.y}).bag i) (k.bag i) := by
  have b := t.bisects (p := x.m.station U g.pair.face) rfl
  exact h.1.allowed.fits.mono fun _ hi =>
    ⟨Slots.disjoint _ b.disjoint, b.union hi⟩

end Well.Orders
end Oasis
end OAI.NumberTheory.Langlands.LatticeModifications
