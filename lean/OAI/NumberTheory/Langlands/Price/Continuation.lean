module

public import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Uniqueness along a connected family with the same charge
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {S : Type*} [TopologicalSpace S] {s : Set S} {x y : S}

lemma propagate (hs : IsPreconnected s) {R : S → Prop}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, R x ↔ R y)
    (hx : x ∈ s) (rx : R x) (hy : y ∈ s) : R y := by
  classical
  let f (x : S) := decide (R x)
  have c : ContinuousOn f s := by
    intro z hz
    exact tendsto_const_nhds.congr' ((h z hz).mono (fun y e => decide_eq_decide.mpr e))
  exact (decide_eq_decide.mp (hs.constant c hx hy)).mp rx

variable {C D : TriCat.{0}} {p q : S → Price C}

lemma eq_of_preconnected (hs : IsPreconnected s)
    (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (z : ∀ t ∈ s, (p t).Z = (q t).Z)
    (hx : x ∈ s) (e : p x = q x) : Set.EqOn p q s := by
  intro y hy
  refine propagate hs (R := fun t => p t = q t) ?_ hx e hy
  intro a ha
  filter_upwards [self_mem_nhdsWithin, tendsto_iff.mp (hp a ha) _ (show 0 < 1/2 by norm_num),
    tendsto_iff.mp (hq a ha) _ (show 0 < 1/2 by norm_num)] with b hb i j
  constructor
  · intro k
    rw [k] at i
    exact (i.disp.symm.trans j.disp).eq (by norm_num) (z b hb)
  · intro k
    rw [k] at i
    exact (i.disp.trans j.disp.symm).eq (by norm_num) (z a ha)

lemma exists_close (hs : IsPreconnected s) (hp : ContinuousOn p s) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ d, (p x).Close (p y) d := by
  refine propagate hs (R := fun t => ∃ d, (p x).Close (p t) d) ?_ hx ⟨0,.refl _⟩ hy
  intro a ha
  filter_upwards [tendsto_iff.mp (hp a ha) 1 one_pos] with b i
  exact ⟨fun ⟨_,j⟩ => ⟨_,j.trans i⟩, fun ⟨_,j⟩ => ⟨_,j.trans i.symm⟩⟩

lemma Complete.propagate (hs : IsPreconnected s) (hp : ContinuousOn p s) (hx : x ∈ s)
    (c : (p x).Complete) (hy : y ∈ s) : (p y).Complete := by
  obtain ⟨_,i⟩ := exists_close hs hp hx hy
  exact c.of_close i

lemma MapBounded.propagate (hs : IsPreconnected s) {r : S → Price D} {F : C ⥤ D}
    (hp : ContinuousOn p s) (hr : ContinuousOn r s) (hx : x ∈ s)
    (c : (p x).MapBounded (r x) F) (hy : y ∈ s) :
    (p y).MapBounded (r y) F := by
  obtain ⟨_,i⟩ := exists_close hs hp hy hx
  obtain ⟨_,j⟩ := exists_close hs hr hx hy
  exact (i.mapBounded.trans c).trans j.mapBounded

end OAI.NumberTheory.Langlands.Price
