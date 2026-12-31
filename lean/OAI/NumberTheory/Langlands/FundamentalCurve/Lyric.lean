module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Beat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Label

/-!
# A total cocycle gives a diagram label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Sites

variable {k : Type} [CommRing k]
  {C : Type} [SmallCategory C] {N : C → Type}
  [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]

namespace Sites.Pseudo

/-- A cocycle on the whole category. -/
structure Lyric (P : Pseudo k C) (M : Record.System.Groups N) where
  val {X Y : P.total.Test} (a : X ⟶ Y) : C(X.base.space, N Y.data.idx)
  id (X) (x) : val (𝟙 X) x = 1
  comp {X Y Z : P.total.Test} (a : X ⟶ Y) (b : Y ⟶ Z) (x) :
    val (a ≫ b) x = M.send b.idx (val a x) * val b (locMap a x)

namespace Lyric

variable {P : Pseudo k C} {M : Record.System.Groups N}
  (L : P.Lyric M)

def transport (i : C) : TransLaw (P.obj i) (N i) where
  trans a := L.val ((P.incl _).map a)
  trans_id X x := by rw [DisplayMap.map_id, L.id]
  trans_comp a b x := by rw [DisplayMap.map_comp, L.comp, incl_map_idx, M.id, locMap_map]

variable {i j l : C}

theorem follows (f : i ⟶ j) (A) {B : (P.obj j).Test} (b : (P.map f).obj A ⟶ B) (x) :
    L.val (P.shift f A ≫ (P.incl _).map b) x =
      L.val (P.shift f A) x * (L.transport j).trans b x := by
  rw [L.comp, incl_map_idx, M.id]
  have e : locMap (P.shift f A) x = x := by simp [locMap]
  rw [e]
  rfl

variable [∀ i, IsTopologicalGroup (N i)]

def gauge (f : i ⟶ j) :
    ((L.transport i).push (M.send f)).Hom ((L.transport j).pull (P.map f)) where
  val A := (L.val (P.shift f A))⁻¹
  natural {A B} a x := by
    have h := L.comp ((P.incl i).map a) (P.shift f B) x
    rw [shift_nat, L.follows, shift_idx, locMap_map] at h
    exact inv_mul_eq_iff_eq_mul.mpr ((mul_inv_eq_iff_eq_mul.mpr h).symm.trans (mul_assoc ..))

def label : P.Label N where
  T := L.transport
  forward := M.send
  forward_id := M.id _
  forward_comp := M.comp
  gauge := L.gauge
  gauge_id A x := by
    have h := L.follows (𝟙 _) A (P.unit A) x
    rw [shift_unit, L.id] at h
    exact inv_eq_of_mul_eq_one_right h.symm
  gauge_comp f g _ e A x := by
    have h := L.comp (P.shift f A) (P.shift g _) x
    rw [shift_comp_shift P f g e, L.follows, shift_idx,
      show locMap (P.shift f A) x = x from by simp [locMap]] at h
    simp only [gauge, ContinuousMap.inv_apply, map_inv]
    rw [mul_assoc, ← mul_inv_rev, ← h, mul_inv_rev, mul_inv_cancel_left]

theorem label_lab {X Y : P.total.Test} (a : X ⟶ Y) (x) :
    L.label.lab a x = L.val a x := by
  have h := L.follows a.idx _ a.val x
  rw [shift_eq] at h
  rw [Label.lab_def]
  simp only [label, gauge, ContinuousMap.inv_apply, inv_inv]
  exact h.symm
theorem label_forward (f : i ⟶ j) :
    L.label.forward f = M.send f := rfl

end Lyric
end Sites.Pseudo

namespace Record.System.Chords

variable {κ : Cardinal.{0}} {S : System κ (Aff k) C} {M : Groups N}
  [∀ i, IsTopologicalGroup (N i)] (c : S.Chords M) (T : Transport k κ)

def label : (S.pseudo T).Label N where
  T i := (c.chord i).law
  forward := M.send
  forward_id := M.id _
  forward_comp := M.comp
  gauge := c.gauge T
  gauge_id := c.gauge_unit T
  gauge_comp f g _ e A x := by rw [mul_assoc, c.gauge_mult T _ _ _ e]

def lyric : (S.pseudo T).Lyric M where
  val := c.total T
  id := (c.label T).lab_id
  comp := (c.label T).lab_comp

end Record.System.Chords
end OAI.NumberTheory.Langlands.FundamentalCurve
