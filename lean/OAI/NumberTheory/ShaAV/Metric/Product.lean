module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.PV.Product

/-! # Chord on Segre products -/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X Y : PV) (w : World)

/-- Align y's vector with x's, up to the chordal distance. -/
lemma exists_align (x y : X) :
    ∃ c : ℂ, w.v c * X.size w y ≤ X.size w x ∧
      w.sup (X.coord x - c • X.coord y) ≤ X.chord w x y * X.size w x := by
  obtain ⟨i, hi⟩ := X.exists_peak w y
  let c := X.coord x i / X.coord y i
  refine ⟨c, by unfold c; mist only [hi.eq], ?_⟩
  have e : X.coord y i • (X.coord x - c • X.coord y) =
      X.coord y i • X.coord x - X.coord x i • X.coord y := by
    rw [smul_sub, smul_smul, show X.coord y i * c = X.coord x i from
      mul_div_cancel₀ _ hi.ne]
  have h := w.sup_sub_le_wedge (X.coord x) (X.coord y) i
  rw [← e] at h
  mist only [h, hi.eq]

lemma size_prod (p : X × Y) :
    (X.prod Y).size w p = X.size w p.1 * Y.size w p.2 := by
  apply le_antisymm
  · refine w.sup_le (by mist only) fun k => ?_
    obtain ⟨⟨i,j⟩, rfl⟩ := toLex.surjective k
    rw [X.prod_coord]
    mist only
  · obtain ⟨i, hi⟩ := X.exists_peak w p.1
    obtain ⟨j, hj⟩ := Y.exists_peak w p.2
    have h := (X.prod Y).le_size w p (toLex (i,j))
    rwa [X.prod_coord, map_mul, hi.eq, hj.eq] at h

lemma chord_prod_le (p q : X × Y) :
    (X.prod Y).chord w p q ≤ w.loss 2 * max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) := by
  rw [chord, size_prod, size_prod, div_le_iff₀ (by mist only)]
  refine w.sup_le (by mist only) ?_
  rintro ⟨s,t⟩
  obtain ⟨⟨i,j⟩, rfl⟩ := toLex.surjective s
  obtain ⟨⟨k,l⟩, rfl⟩ := toLex.surjective t
  have e (a b c d a' b' c' d' : ℂ) :
      a*b*(c'*d') - c*d*(a'*b') = (a*c'-c*a')*(b*d') + (b*d'-d*b')*(c*a') := by ring
  change w.v (X.coord p.1 i * Y.coord p.2 j * (X.coord q.1 k * Y.coord q.2 l) -
    X.coord p.1 k * Y.coord p.2 l * (X.coord q.1 i * Y.coord q.2 j)) ≤ _
  rw [e]
  refine (w.v_add _ _).trans ?_
  mist only [X.minor_le_chord w p.1 q.1 i k, Y.minor_le_chord w p.2 q.2 j l]

lemma le_chord_prod (p q : X × Y) :
    max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) ≤ w.loss 2 * (X.prod Y).chord w p q := by
  obtain ⟨c, -, hc⟩ := (X.prod Y).exists_align w p q
  rw [size_prod] at hc
  apply max_le
  · obtain ⟨j, hj⟩ := Y.exists_peak w p.2
    have h : w.sup (Y.coord p.2 j • X.coord p.1 - (c * Y.coord q.2 j) • X.coord q.1) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine w.sup_le (w.sup_nonneg _) fun i => ?_
      refine le_trans ?_ (w.le_sup _ (toLex (i,j)))
      simp [prod, segre]
      exact le_of_eq (congrArg _ (by ring))
    mist only [hc, h, hj.eq, X.chord_le_sub w p.1 q.1 (Y.coord p.2 j) (c * Y.coord q.2 j)]
  · obtain ⟨i, hi⟩ := X.exists_peak w p.1
    have h : w.sup (X.coord p.1 i • Y.coord p.2 - (c * X.coord q.1 i) • Y.coord q.2) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine w.sup_le (w.sup_nonneg _) fun j => ?_
      refine le_trans ?_ (w.le_sup _ (toLex (i,j)))
      simp [prod, segre, mul_assoc]
    mist only [hc, h, hi.eq, Y.chord_le_sub w p.2 q.2 (X.coord p.1 i) (c * X.coord q.1 i)]

end SAV.PV
