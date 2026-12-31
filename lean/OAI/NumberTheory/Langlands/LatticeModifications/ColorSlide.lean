module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
Harvest and units when colors are translated.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply

lemma Gears.unit_div {T : Type*} (q : Gears) (d : ℕ) (A : Finset T) (r s : T → ℝ)
    (x : T → Chip) (m : T → Micro) (ha : A.Nonempty)
    {v : ℝ} (hv : 0 < v) (h : ∀ t ∈ A, s t = r t / v) :
    q.unit d A s x m = q.unit d A r x m / v := by
  let k : ℝ ×ₗ ℝ → ℝ ×ₗ ℝ := fun a => toLex ((ofLex a).1, (ofLex a).2 / v)
  have hk : Monotone k := by
    intro a b e
    rw [Prod.Lex.le_iff] at e ⊢
    exact e.imp id fun j => ⟨j.1, div_le_div_of_nonneg_right j.2 hv.le⟩
  let f (r : T → ℝ) (i : T) := toLex ((x i).speed (m i), q.boost d (r i) (x i) (m i))
  have e (t) (ht : t ∈ A) : f s t = k (f r t) := by
    dsimp [f,k,Gears.boost]
    rw [h t ht, div_mul_eq_mul_div]
  have eq : A.sup' ha (f s) = k (A.sup' ha (f r)) := by
    refine le_antisymm (Finset.sup'_le _ _ (fun t ht => ?_)) ?_
    · rw [e t ht]
      exact hk (Finset.le_sup' _ ht)
    · obtain ⟨t,ht,j⟩ := A.exists_mem_eq_sup' ha (f r)
      rw [j, ← e t ht]
      exact Finset.le_sup' _ ht
  rw [Gears.unit, dite_eq_left ha, Gears.unit, dite_eq_left ha, eq]
  exact div_mul_eq_mul_div ..

namespace Schedule

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s t : Schedule c} {f : Face} {r : ℕ → Leg → ℝ}

/-- Agreement up to color translation by r, on a given face. -/
structure Slides (s t : Schedule c) (f : Face) (r : ℕ → Leg → ℝ) : Prop where
  ref : t.reference = s.reference
  color (a : Col) (ha : a ∈ f) : t.color a = c.shift (r a.1) (s.color a)

namespace Slides

lemma ratio (h : s.Slides t f r) (b : Badge) (hb : b.col ∈ f) :
    t.ratio b = s.ratio b / c.vol (r b.slot) := by
  rw [Schedule.ratio, Schedule.ratio, h.ref, h.color _ hb]
  simp only [c.speed_shift, div_pow, Finset.prod_div_distrib, ← c.vol_prod_panel]
  rw [← mul_div_assoc]
  rfl

variable {A : Badges}

lemma unit (h : s.Slides t f r) (hA : A.face ⊆ f) (q x m) :
    A.unit q t x m = A.unit q s x m / ∏ i ∈ A.slots, c.vol (r i) := by
  rw [Badges.unit, Badges.unit, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨b,hb,k⟩ := Finset.mem_image.mp hi
  apply Gears.unit_div _ _ _ _ _ _ _ ⟨b,Badges.mem_atSlot.mpr ⟨hb,k⟩⟩ (c.vol_pos _)
  intro d hd
  obtain ⟨hd,he⟩ := Badges.mem_atSlot.mp hd
  rw [h.ratio _ (hA (Finset.mem_image_of_mem _ hd)), he]

private lemma refadd (b r : Leg → ℝ) {C : Type} [Fintype C] (z : C → c.Color) (x : C → ℝ) :
    c.nominal (b + r) z x = c.nominal b z x / c.vol r := by
  simp only [ClockData.nominal, ClockData.lenRR, c.vol_add]
  simpa using (div_div _ (c.vol b) (c.vol r)).symm

lemma yield (h : s.Slides t f r) (hA : A.face ⊆ f) (i) :
    t.yield i (A.atSlot i) = s.yield i (A.atSlot i) * c.vol (r i) := by
  have e : (fun b : A.atSlot i => t.color b.1.col) =
      fun b => c.shift (r i) (s.color b.1.col) := by
    funext b
    obtain ⟨k,j⟩ := Badges.mem_atSlot.mp b.property
    simpa only [show b.1.col.1 = i from j] using h.color _ (hA (Finset.mem_image_of_mem _ k))
  rw [Schedule.yield, Schedule.yield, e, h.ref,
    ← div_eq_iff (c.vol_pos _).ne', ← refadd]
  exact c.nominal_shift _ _ (fun b : A.atSlot i => s.color b.1.col) _

lemma harvest (h : s.Slides t f r) (hA : A.face ⊆ f) :
    t.harvest A = s.harvest A * ∏ i ∈ A.slots, c.vol (r i) := by
  rw [Schedule.harvest, Schedule.harvest, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h.yield hA i

end Slides
end Schedule
end OAI.NumberTheory.Langlands.LatticeModifications
