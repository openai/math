module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph

/-!
# Strict margins for frame expansions

In slot fusion (P8) we compare slots via *fixed pairs* of frames in strict containment,
not via a varying inner slot. These lemmas are for recovering an actual slot arrow from
such comparisons: existence of expansions, directedness, and mass recovery by intersections.
Also simultaneous expansion at both ends of any crossing arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {t : Terrain} {L : ℝ}

/-- Strict containment (all three margins positive). -/
structure Inside (X Y : t.Frame L) : Prop where
  lo : Y.val.band.lo < X.val.band.lo
  hi : X.val.band.hi < Y.val.band.hi
  age : X.val.age < Y.val.age

variable {X Y Z : t.Frame L}

lemma Inside.le (h : Inside X Y) : X ≤ Y := ⟨⟨h.lo.le, h.hi.le⟩, h.age.le⟩

lemma Inside.left (hx : Inside Y Z) (h : X ≤ Y) : Inside X Z :=
  ⟨hx.lo.trans_le h.1.1, h.1.2.trans_lt hx.hi, h.2.trans_lt hx.age⟩

lemma Inside.trans (h : Inside X Y) (h' : Inside Y Z) : Inside X Z :=
  h'.left h.le

variable (hL : 2 * t.L ≤ L)

-- A net of strict expansions parametrized by a small positive number. We only
-- need existential versions so as not to export the choice of parametrization.

include hL

lemma expansion_net (X : t.Frame L) :
    ∃ l : Filter (t.Frame L), l.NeBot ∧ (∀ᶠ Y in l, Inside X Y) ∧
      (∀ Z, Inside X Z → ∀ᶠ Y in l, Inside Y Z) ∧
      Tendsto (fun Y => Y.val.mass) l (𝓝 X.val.mass) := by
  let a := X.val.band.lo; let b := X.val.band.hi; let d := X.val.age
  have hab : a < b := X.val.band.lt
  let I := {x : ℝ | 0 < x ∧ b + x - (a - x) < 2 * t.L}
  let g (x : ℝ) (hx : x ∈ I) : t.Frame L :=
    ⟨⟨⟨a-x, b+x, by linarith [hx.1], hx.2.le.trans hL⟩,
       d+x, add_pos X.val.pos hx.1⟩, hx.2⟩
  classical
  let f (x : ℝ) := if hx : x ∈ I then g x hx else X
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlo : Tendsto (fun x => a-x) (𝓝[>] 0) (𝓝 a) := by
    simpa only [sub_zero] using h₀.const_sub a
  have hhi : Tendsto (fun x => b+x) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero] using h₀.const_add b
  have hd : Tendsto (fun x => d+x) (𝓝[>] 0) (𝓝 d) := by
    simpa only [add_zero] using h₀.const_add d
  have eg : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ I :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      ((hhi.sub hlo).eventually (eventually_lt_nhds X.property))
  refine ⟨map f (𝓝[>] 0), by infer_instance, eventually_map.mpr ?_, ?_, ?_⟩
  · filter_upwards [eg] with x hx
    rw [show f x = g x hx from dite_eq_left hx]
    exact ⟨sub_lt_self _ hx.1, lt_add_of_pos_right _ hx.1, lt_add_of_pos_right _ hx.1⟩
  · intro Z h
    refine eventually_map.mpr ?_
    filter_upwards [eg, hlo.eventually (eventually_gt_nhds h.lo),
      hhi.eventually (eventually_lt_nhds h.hi),
      hd.eventually (eventually_lt_nhds h.age)] with x hx hl hh ha
    rw [show f x = g x hx from dite_eq_left hx]
    exact ⟨hl, hh, ha⟩
  · rw [tendsto_map'_iff]
    apply (hd.mul (hhi.sub hlo)).congr'
    filter_upwards [eg] with x hx
    dsimp only [Function.comp_apply]
    rw [show f x = g x hx from dite_eq_left hx]
    rfl

lemma exists_expansion (X : t.Frame L) : ∃ Y, Inside X Y := by
  obtain ⟨l, hn, h, -⟩ := expansion_net hL X
  exact h.exists

lemma common_inside (h : Inside X Y) (h' : Inside X Z) :
    ∃ U, Inside X U ∧ Inside U Y ∧ Inside U Z := by
  obtain ⟨l, hn, hX, hbase, -⟩ := expansion_net hL X
  exact (hX.and ((hbase Y h).and (hbase Z h'))).exists

/-- Any crossing extends to a crossing of larger frames (can make the greater age
arbitrarily large so as to ensure the depth requirement). -/
lemma expand_cross {p i a b} (h : Cross p i X.val Y.val a b) :
    ∃ X' Y', Inside X X' ∧ Inside Y Y' ∧ Cross p i X'.val Y'.val a b := by
  obtain ⟨U, hu⟩ := exists_expansion hL X
  let I := U.val.band.shift (i * logPrime p)
  let V : t.Frame L := ⟨U.val.shift (i * logPrime p), by simpa using U.property⟩
  have hv : Inside Y V := by
    refine ⟨?_, ?_, h.age.trans hu.age⟩
    · rw [h.band]
      simpa [V] using hu.lo
    · rw [h.band]
      simpa [V] using hu.hi
  let r := logPrime p * min U.val.band.lower I.lower
  have hr : 0 < r :=
    mul_pos (Real.log_pos (by exact_mod_cast p.prop.one_lt)) <|
      lt_min U.val.band.lower_pos I.lower_pos
  obtain ⟨d, h₀, hd⟩ : ∃ d : ℝ, U.val.age < d ∧ b-a ≤ (d - V.val.age) * r := by
    refine ⟨max (U.val.age + 1) ((b-a)/r + V.val.age),
      (lt_add_one _).trans_le (le_max_left ..), ?_⟩
    rw [← div_le_iff₀ hr, le_sub_iff_add_le]
    exact le_max_right ..
  let Z : t.Frame L := ⟨⟨U.val.band, d, U.val.pos.trans h₀⟩, U.property⟩
  refine ⟨Z, V, ⟨hu.lo, hu.hi, hu.age.trans h₀⟩, hv, rfl, h₀, h.le, ?_⟩
  unfold crossDepth
  rw [mul_assoc]
  exact hd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
