module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Leading badge of a marked word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

lemma brush_lags {t u x y}
    (g : x ∈ (S.brush (dials d) t).badges) (k : y ∈ (S.brush (dials d) u).badges)
    (e : T.kit.score t < T.kit.score u) : T.lags x y := by
  obtain ⟨_,_,_,rfl⟩ := Brush.core g
  obtain ⟨_,_,_,rfl⟩ := Brush.core k
  exact Tray.lags_core e

lemma mark_paid (S : Scheme) (d : Draft) (m : Marker) (s : ℕ) :
    (S.brush (dials d) (m.token s)).paid = {S.tag d (m.token s)} := by
  have : (S.brush (dials d) (m.token s)).p.k = 0 := by
    rfl
  rw [Brush.paid,this, range_one,image_singleton]
  rfl

lemma base_lags {x y} (h : T.kit.Before A B) (a : x ∈ S.base d A) (b : y ∈ S.base d B) :
    T.lags x y := by
  obtain ⟨_,p,g⟩ := mem_biUnion.mp a
  obtain ⟨_,q,k⟩ := mem_biUnion.mp b
  exact brush_lags (Brush.paid_sub g) (Brush.paid_sub k) (h _ p _ q)

lemma word_one (e : m.slots = S.face.slots) : m.word = {m.token S.col.1} := by
  simp [Marker.word,e,Face.slots,face]

lemma mark_base (e : m.slots = S.face.slots) : S.base d m.word = {S.tag d (m.token S.col.1)} := by
  rw [word_one e, base, singleton_biUnion, mark_paid]

lemma mark_first (d : Draft) (h : T.kit.Marked A m) (e : m.slots = S.face.slots) :
    (T.shelf S.face).First S.col.1 (S.base d A) (S.tag d (m.token S.col.1)) := by
  have f : S.tag d (m.token S.col.1) ∈ S.base d m.word := by rw [mark_base e]; exact mem_singleton_self _
  refine ⟨S.base_mono d h.subset f, base_slot f, ?_⟩
  intro y hy _ n
  apply base_lags h.before _ f
  rw [← sdiff_union_of_subset h.subset, base_union, mark_base e] at hy
  exact (mem_union.mp hy).resolve_right fun a => n (mem_singleton.mp a)

lemma mark_lags (d : Draft) (h : T.kit.Marked A m) (e : m.slots = S.face.slots)
    (b : T.kit.Before B m.word) :
    (T.shelf S.face).Lags (S.base d B) (S.base d A) := by
  intro y hy
  have f : S.tag d (m.token S.col.1) ∈ S.base d m.word := by rw [mark_base e]; exact mem_singleton_self _
  exact ⟨_,(mark_first d h e).1,(base_slot hy).trans (base_slot f).symm,base_lags b hy f⟩

lemma scale_eq {r : RateCard} (e : m.slots = S.face.slots) :
    (S.scale d r).unit m = r.rate (S.tag d (m.token S.col.1)) := by
  rw [Scale.unit,word_one e,prod_singleton]; rfl

lemma base_slots (hne : (S.base d A).Nonempty) : (S.base d A).slots = {S.col.1} := by
  obtain ⟨_,x⟩ := hne
  exact Subset.antisymm (image_subset_iff.mpr fun _ g => mem_singleton.mpr (base_slot g))
    (singleton_subset_iff.mpr (mem_image.mpr ⟨_,x,base_slot x⟩))

lemma Legible.unit (p : S.Legible d T) {r : RateCard} (a : A ⊆ T.kit.tokens)
    (h : T.kit.Marked A m) (e : m.slots = S.face.slots) (o : r.Sorted T) :
    r.unit (S.base d A) = (S.scale d r).unit m := by
  obtain ⟨n,x,y⟩ := mark_first d h e
  rw [RateCard.unit,base_slots ⟨_,n⟩,prod_singleton,scale_eq e]
  exact o.top (p.base a) n x y

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
