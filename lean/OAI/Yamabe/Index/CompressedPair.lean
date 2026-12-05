module

public import OAI.Yamabe.Continuation.FixedDegree
public import OAI.Yamabe.Gauge.FredholmPair
import OAI.Yamabe.Gauge.PairIndex
import OAI.Analysis.Fredholm.CompactOperators

namespace OAI

/-!
# Index of a compressed Fredholm pair

We will restrict a pair by taking invariants of involutions. In our application the
gauge arrow lands in fixed vectors; the gauge-fixing row restricts to the fixed pair,
with its composition with the gauge arrow still Fredholm of index zero.

Suppose we have identified the augmentation up to isomorphism with an operator
`full`. Also suppose that we have split projections on source and target of `full`
intertwining it modulo compacts with an operator `red`.
If the projections correspond under the isomorphism to averaging for the involutions,
then the index of the fixed pair is the index of `red`.
-/

public section

namespace Yamabe.Index.ChargeFormula

open Gauge Continuation.PerturbedEquations
open Function

variable {G X Y Z S T V W : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Compact changes of pairs compress to compact changes. -/
private lemma near_fixedPair
    (u : X →L[ℝ] X) (v : Y →L[ℝ] Y) {p q : OperatorPair G X Y} (h : p.AgreeModuloCompact q) :
    (fixedPair u v p).AgreeModuloCompact (fixedPair u v q) := by
  constructor
  · have e : (fixedPair u v p).L - (fixedPair u v q).L =
        proj u ∘L (p.L - q.L) := by
      exact ContinuousLinearMap.ext fun x => (map_sub (proj u) (p.L x) (q.L x)).symm
    rw [e]
    exact h.gauge.clm_comp (proj u)
  · have e : (fixedPair u v p).D - (fixedPair u v q).D =
        proj v ∘L (p.D - q.D) ∘L (Fixed u).subtypeL := by
      exact ContinuousLinearMap.ext fun x => (map_sub (proj v) (p.D x) (q.D x)).symm
    rw [e]
    exact (h.eqn.comp_clm (Fixed u).subtypeL).clm_comp (proj v)

/-- Transporting a split projection across an isomorphism identifies the summands. -/
private lemma bijective_of_proj {X Y S T : Type}
    (i₁ : S → X) (p₁ : X → S) (i₂ : T → Y) (p₂ : Y → T) (a : X → Y)
    (ha : Bijective a)
    (h₁ : LeftInverse p₁ i₁)
    (h₂ : LeftInverse p₂ i₂)
    (e : ∀ x, a (i₁ (p₁ x)) = i₂ (p₂ (a x))) :
    Bijective (p₂ ∘ a ∘ i₁) := by
  constructor
  · intro s t h
    have k : i₂ (p₂ (a (i₁ s))) = i₂ (p₂ (a (i₁ t))) := congrArg i₂ h
    rw [← e, ← e, h₁, h₁] at k
    exact h₁.injective (ha.injective k)
  · intro t
    obtain ⟨x, hx⟩ := ha.surjective (i₂ t)
    exact ⟨p₁ x, show p₂ (a (i₁ (p₁ x))) = t by rw [e, hx, h₂, h₂]⟩

open ContinuousLinearMap in
/-- Pull back index across a square that commutes modulo compacts. -/
private lemma index_of_square [CompleteSpace X] [CompleteSpace T]
    (f : X →L[ℝ] Y) (g : S →L[ℝ] T)
    (a : X →L[ℝ] S) (b : Y →L[ℝ] T)
    (hg : g.IsFredholm)
    (ha : Bijective a) (hb : Bijective b)
    (c : IsCompactOperator ⇑(g ∘L a - b ∘L f)) :
    f.IsFredholm ∧ f.index = g.index := by
  have d : IsCompactOperator ⇑(b ∘L f - g ∘L a) := by rw [← neg_sub]; exact c.neg
  have af := isFredholm_of_bijective ha
  have bf := isFredholm_of_bijective hb
  have ff := bf.comp_left_iff.mp ((hg.comp af).of_compact_sub d)
  have n := (hg.comp af).index_eq_of_compact_sub d
  rw [bf.index_comp ff, hg.index_comp af, index_of_bijective hb, index_of_bijective ha,
    zero_add, add_zero] at n
  exact ⟨ff, n⟩

/-- Fixed index transfer. The full pair `p` is the model near `actual`; `a` and `b`
identify its augmentation with `full`. The split projections `s` and `t` present the
smaller spaces corresponding to the invariant subspaces. -/
theorem fixed_index_transfer
    [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] [CompleteSpace W]
    (actual p : OperatorPair G X Y)
    (u : X →L[ℝ] X) (v : Y →L[ℝ] Y)
    (r : X →L[ℝ] Z)
    (a : X →L[ℝ] S) (b : (Y × Z) →L[ℝ] T)
    (full : S →L[ℝ] T) (red : V →L[ℝ] W)
    (s : S →L[ℝ] V) (t : T →L[ℝ] W)
    (i : V →L[ℝ] S) (j : W →L[ℝ] T)
    (near : actual.AgreeModuloCompact p)
    (hp : p.IsFredholm)
    (hu : Involutive u) (hv : Involutive v)
    (hl : ∀ g, u (p.L g) = p.L g)
    (hr : (r ∘L p.L).IsFredholm) (hr0 : (r ∘L p.L).index = 0)
    (ha : Bijective a) (hb : Bijective b)
    (square : ∀ x, full (a x) = b (p.D x, r x))
    (hred : red.IsFredholm)
    (hi : LeftInverse s i)
    (hj : LeftInverse t j)
    (ps : ∀ x, a (proj u x) = i (s (a x)))
    (pt : ∀ y g, b (proj v y, g) = j (t (b (y, g))))
    (comp : IsCompactOperator ⇑(red ∘L s - t ∘L full)) :
    (fixedPair u v actual).index = red.index := by
  -- Compute using the model pair with the restricted row.
  let q := fixedPair u v p
  let rx := r ∘L (Fixed u).subtypeL
  let aug := q.D.prod rx

  -- Reduced vertical arrows.
  let inc := (Fixed v).subtypeL.prodMap (ContinuousLinearMap.id ℝ Z)
  let drop := (proj v).prodMap (ContinuousLinearMap.id ℝ Z)
  let A := s ∘L a ∘L (Fixed u).subtypeL
  let B := t ∘L b ∘L inc
  have ex : Bijective A :=
    bijective_of_proj (Fixed u).subtypeL (proj u) i s a ha (proj_coe hu) hi ps
  have ey : Bijective B :=
    bijective_of_proj inc drop j t b hb (fun (y, g) => Prod.ext (proj_coe hv y) rfl) hj
      (fun (y, g) => pt y g)

  -- Compact commutator restricts to a compact commutator for aug.
  have e : red ∘L A - B ∘L aug =
      (red ∘L s - t ∘L full) ∘L (a ∘L (Fixed u).subtypeL) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change _ - t (b (proj v (p.D x), r x)) = _ - t (full (a x))
    rw [pt, hj _, square]
    rfl
  have c : IsCompactOperator ⇑(red ∘L A - B ∘L aug) := by
    rw [e]
    exact comp.comp_clm _
  obtain ⟨hf, hind⟩ := index_of_square aug red A B hred ex ey c

  -- Gauge-fixing and goodness restrict since gauge directions are fixed.
  have el : ∀ g, (q.L g : X) = p.L g := fun g => coe_proj_of_fix hu (hl g)
  have er : rx ∘L q.L = r ∘L p.L :=
    ContinuousLinearMap.ext fun g => congrArg r (el g)
  have hx : (rx ∘L q.L).IsFredholm := er.symm ▸ hr
  have hq : q.IsFredholm := by
    refine OperatorPair.isFredholm_of_row ?_ hx hf
    have e : q.D ∘L q.L = proj v ∘L (p.D ∘L p.L) :=
      ContinuousLinearMap.ext fun g => congrArg (proj v ∘L p.D) (el g)
    rw [e]
    exact hp.compact.clm_comp _

  calc
    _ = q.index := ((near_fixedPair u v near).symm.index_eq hq).symm
    _ = aug.index - (rx ∘L q.L).index := hq.index_of_row hx
    _ = aug.index := by rw [er, hr0, sub_zero]
    _ = red.index := hind

end Yamabe.Index.ChargeFormula

end

end OAI
