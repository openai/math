module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Prod

/-! Constructing links by factoring across monos or epis. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj

namespace Stage.Obj.Hom
variable {C : Stage} {X Y Z : C.Obj}

theorem exists_iso_of_range_eq {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : f.range = g.range) :
    ∃ e : X ≅ₒ Y, ∀ x, g (e x) = f x := by
  choose e he using (show ∀ x, ∃ y, g y = f x from
    fun x => mem_range.mp (h.le (mem_range.mpr ⟨x, rfl⟩)))
  have k : IsHom X Y e := by
    apply IsHom.of_comp_injective g hg
    simpa only [he] using f.isHom
  have hi : Function.Injective e := fun x y r =>
    hf (by rw [← he, ← he, r])
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := mem_range.mp (h.ge (mem_range.mpr ⟨y, rfl⟩))
    exact ⟨x, hg ((he x).trans hx)⟩
  exact ⟨⟨⟨e, k⟩, hi, hs⟩, he⟩

theorem exists_iso_of_ker_eq {f : Z ⟶ₒ X} {g : Z ⟶ₒ Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) :
    ∃ e : X ≅ₒ Y, ∀ z, e (f z) = g z := by
  have ih (z w) : f z = f w ↔ g z = g w := by
    rw [← sub_eq_zero, ← map_sub, ← mem_ker, h, mem_ker, map_sub, sub_eq_zero]
  choose r hr using (show Function.Surjective f from hf)
  let e := fun x => g (r x)
  have he (z) : e (f z) = g z := (ih ..).mp (hr _)
  have k : IsHom X Y e := by
    apply IsHom.of_comp_surjective f hf
    simpa only [he] using g.isHom
  have hi : Function.Injective e := fun x y h => by
    rw [← hr x, ← hr y, ih]
    exact h
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨z, rfl⟩ := hg y
    exact ⟨_, he z⟩
  exact ⟨⟨⟨e, k⟩, hi, hs⟩, he⟩

end Stage.Obj.Hom

namespace StagePortal.Link

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} [D.Strict]
variable {P : StagePortal s C D} {X Y : ObFam C} {x y : D.Obj}

theorem over_epi (l : P.Link X x) (f : X.Arrow Y) (g : x ⟶ₒ y)
    (hf : ∀ᶠ i in s.filter, Function.Surjective (f i))
    (hg : Function.Surjective g)
    (h : l.cut (fun i => (f i).ker) = g.ker) :
    ∃ m : P.Link Y y, l.map m f = g := by
  have b : s.Fits Y := by
    apply (l.bound.sub (l.reads_len (fun i => (f i).ker)).bound).congr'
    filter_upwards [hf] with i hi
    symm
    simpa [Hom.range_eq_top.mpr hi, gap] using (f i).len_map ⊤
  obtain ⟨_, ⟨m⟩⟩ := P.has b
  obtain ⟨e, he⟩ := Hom.exists_iso_of_ker_eq (l.surjective' m hf) hg
    (by rw [← l.cut_ker, h])
  refine ⟨m.relink e, ?_⟩
  rw [relink_map]
  exact Hom.ext he

theorem over_mono (m : P.Link Y y) (f : X.Arrow Y) (g : x ⟶ₒ y)
    (hf : ∀ᶠ i in s.filter, Function.Injective (f i))
    (hg : Function.Injective g)
    (h : m.cut (fun i => (f i).range) = g.range) :
    ∃ l : P.Link X x, l.map m f = g := by
  have b : s.Fits X := by
    apply (m.reads_len (fun i => (f i).range)).bound.congr'
    filter_upwards [hf] with i hi
    simpa using Hom.len_map_of_injective hi ⊤
  obtain ⟨_, ⟨l⟩⟩ := P.has b
  obtain ⟨e, he⟩ := Hom.exists_iso_of_range_eq (l.injective' m hf) hg
    (by rw [← l.cut_range, h])
  refine ⟨l.relink e, ?_⟩
  ext a
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [map_from_relink_apply, he]

omit [D.Strict] in
theorem ext_epi (l : P.Link X x) {m m' : P.Link Y y} (f : X.Arrow Y)
    (hf : Function.Surjective (l.map m f)) (h : l.map m f = l.map m' f) : m = m' := by
  apply Link.ext
  ext b
  obtain ⟨a, rfl⟩ := hf b
  rw [← l.map_comp_apply, Obj.id_apply, h]
  rfl

omit [D.Strict] in
theorem ext_mono (m : P.Link Y y) {l l' : P.Link X x} (f : X.Arrow Y)
    (hf : Function.Injective (l'.map m f)) (h : l.map m f = l'.map m f) : l = l' := by
  apply Link.ext
  ext a
  apply hf
  rw [← l.map_comp_apply, Obj.id_apply, ← h]
  rfl

end StagePortal.Link
end OAI.NumberTheory.ShaFiniteness
