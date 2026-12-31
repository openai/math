module

public import OAI.NumberTheory.Langlands.LatticeModifications.Perturb

import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Fixed

/-! # Lifting perturbations -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Gauge Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R} {I : ℝ → Ideal R} {p s : ℝ}

namespace DepthOK

variable (h : D.DepthOK I p)

include h in
lemma F_congr (hs : 0 < s) {x y : Gauge n E R} (c : Congr (I s) x y) :
    Congr (I (p*s)) (D.F x) (D.F y) :=
  c.shiftMap _ _ (h.fw hs)

include h in
lemma solve (hs : 0 < s) (b a : Gauge n E R)
    (ha : Congr (I s) a (D.F a * b)) :
    ∃! x, Congr (I s) x a ∧ D.F x * b = x :=
  h.toCompleteDepth.fixed h.one_lt hs (fun x => D.F x * b) a ha.symm
    (fun _ _ _ _ {_} le c => (h.F_congr (hs.trans_le le) c).mul (.refl ..))

end DepthOK

namespace Framed

variable {x y z : D.Framed} {v : P.VertexData A}

@[refl, simp] lemma Near.refl (I : ℝ → Ideal R) (x : D.Framed) : Near I x x :=
  ⟨1, zero_lt_one, .refl ..⟩

@[symm] lemma Near.symm : Near I x y → Near I y x
  | ⟨s, hs, c⟩ => ⟨s, hs, c.symm⟩

lemma Near.trans (anti : Antitone I) :
    Near I x y → Near I y z → Near I x z
  | ⟨s, hs, c⟩, ⟨t, ht, c'⟩ =>
    ⟨_, lt_min hs ht, (c.mono (anti (min_le_left s t))).trans (c'.mono (anti (min_le_right ..)))⟩

lemma near_moveTo (I : ℝ → Ideal R) (x : D.Framed) (v : P.VertexData A) :
    Near I x (x.moveTo I v) := by
  rw [moveTo]
  split
  · rename_i h
    exact h.choose_spec.2
  · exact .refl ..

variable (h : D.DepthOK I p)
include h

lemma Near.eq (near : Near I x y) (eq : x.data = y.data) : x = y := by
  obtain ⟨s, hs, c⟩ := near
  have sol := h.solve hs (D.trip y.data) y.close (by rw [← y.lang])
  exact Framed.ext eq (sol.unique ⟨c, by rw [← eq, ← x.lang]⟩ ⟨.refl .., y.lang.symm⟩)

lemma Near.moveTo_eq (near : Near I x y) :
    x.moveTo I y.data = y := by
  apply Near.eq h ((near_moveTo ..).symm.trans h.anti near)
  have hy : ∃ z : D.Framed, z.data = y.data ∧ Near I x z := ⟨y, rfl, near⟩
  rw [moveTo, dite_eq_left hy]
  exact hy.choose_spec.1

lemma moveTo_self (x : D.Framed) : x.moveTo I x.data = x :=
  Near.moveTo_eq h (.refl ..)

lemma moveTo_spec (hs : 0 < s) (c : Congr (I s) (D.trip x.data) (D.trip v)) :
    (x.moveTo I v).data = v ∧ Congr (I s) x.close (x.moveTo I v).close := by
  have ha : Congr (I s) x.close (D.F x.close * D.trip v) := by
    simpa only [← x.lang] using (Congr.refl (I s) (D.F x.close)).mul c
  obtain ⟨b, hb, lang⟩ := (h.solve hs _ _ ha).exists
  let y : D.Framed := ⟨v, b, lang.symm⟩
  have e : x.moveTo I v = y := Near.moveTo_eq (y := y) h ⟨s, hs, hb.symm⟩
  rw [e]
  exact ⟨rfl, hb.symm⟩

lemma Near.close_congr (near : Near I x y) (hs : 0 < s)
    (c : Congr (I s) (D.trip x.data) (D.trip y.data)) :
    Congr (I s) x.close y.close := by
  have := (moveTo_spec h hs c).2
  rwa [near.moveTo_eq h] at this

lemma Near.moveTo_congr (near : Near I x y) (hs : 0 < s)
    (c : Congr (I s) (D.trip x.data) (D.trip v)) :
    x.moveTo I v = y.moveTo I v := by
  have hy := near.symm.trans h.anti (near_moveTo I x v)
  have := hy.moveTo_eq h
  rw [(moveTo_spec h hs c).1] at this
  exact this.symm

end Framed
end OAI.NumberTheory.Langlands.LatticeModifications.Tags
