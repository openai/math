module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Relative dimension of blowup in smooth setting -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

universe u

variable {X Y E S : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {I : X.IdealSheafData}

private lemma range_sum {ι κ R : Type*} (a : ι → R) (b : κ → R) :
    Set.range (fun i : Set.range Sum.inl => Sum.elim a b i.val) = Set.range a := by
  ext x
  constructor
  · rintro ⟨⟨_,i,rfl⟩, rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨_,i,rfl⟩,rfl⟩

lemma rdim (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (y : Y) (hf : f.SmoothAt (p y)) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  by_cases h : p y ∈ I.support
  · obtain ⟨ι,_,z,hz,e⟩ := hs.coord (p y) h
    obtain ⟨t,hc⟩ := hz.exists_chart
    rw [← range_sum z t] at e
    obtain ⟨_,_,_,_,hc',_⟩ := b.exists_chart y (hs.fg.fgAt _) hc e
    exact hc'.rdim_eq.trans hc.rdim_eq.symm
  · have he := b.etaleAt h
    rw [he.smoothAt.rdim_comp hf, he.rdim, zero_add]

lemma exceptional_smooth (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (i : E ⟶ Y) [IsClosedImmersion i] (he : i.ker = I.comap p) :
    Smooth (i ≫ p ≫ f) :=
  (Hom.smoothIdeal_ker_iff.mp (by rw [he]; exact b.smoothIdeal hs)).1

lemma exceptional_rdim (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (i : E ⟶ Y) [IsClosedImmersion i] (he : i.ker = I.comap p) (x : E) :
    (i ≫ p ≫ f).rdim x + 1 = f.rdim (p (i x)) := by
  have hx : i x ∈ (I.comap p).support := by
    rw [← he]
    exact i.support_ker.ge (subset_closure ⟨x,rfl⟩)
  obtain ⟨a,ha,he'⟩ := b.exceptional_coord hs (i x) hx
  rw [support_comap] at hx
  have hf := hs.smoothAt (show p (i x) ∈ I.support from hx)
  rw [← b.rdim hs _ hf, ha.rdim_closed (by rw [he, he', Set.range_const]), Nat.card_unique]

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
