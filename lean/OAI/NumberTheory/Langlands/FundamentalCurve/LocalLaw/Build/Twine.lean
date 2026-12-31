module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Stitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.CrossPay

/-!
# Adaptive stitching in windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build



open UL

/-- Binary operations on positions mirrored on real readings. -/
inductive Move
  | up
  | down
  | mix (t : Fraction)
  | shift (c : ℝ)

def Move.pos {L : Type} [Lattice L] [Ranked L] [Window L] : Move → L → L → L
  | .up => (· ⊔ ·)
  | .down => (· ⊓ ·)
  | .mix t => blend t
  | .shift c => fun x _ => roll c x

def Move.val : Move → ℝ → ℝ → ℝ
  | .up => max
  | .down => min
  | .mix t => fun x y => (1-t.val)*x + t.val*y
  | .shift c => fun x _ => x+c

open Filter Topology
variable {N : Type} {u : Ultrafilter N} {L : N → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, Window (L i)]
variable {X : Type} [TopologicalSpace X]
  {m : Mean X} {p : X → ℝ}

/-- A plane of adapted points over a price p. q u f charges u per unit
age, offset by f. Pairwise lattice identities when they hold for every
possible age. -/
structure Twine (m : Mean X) (p : X → ℝ) (u : Ultrafilter N)
    (q : (X → ℝ) → (X → ℝ) → ∀ i, L i) : Prop where
  gaps {v f g} : Shape p v → Shape p f → Shape p g →
    Tendsto (fun i => gap (q v f i) (q v g i)) u
      (𝓝 (m.expect (fun x => max (f x - g x) 0)))

  move (b : Move) {v w y f g h} :
    Shape p v → Shape p f → Shape p w → Shape p g → Shape p y → Shape p h →
    (∀ a : ℝ, 0 ≤ a → ∀ x, h x-a*y x = b.val (f x-a*v x) (g x-a*w x)) →
    Approx u (q y h) (fun i => b.pos (q v f i) (q w g i))

omit [TopologicalSpace X] in
theorem Shape.zero : Shape p 0 := ⟨.zero,le_rfl⟩

omit [TopologicalSpace X] in
theorem Shape.nn {g} (h : Shape p g) (x) : 0 ≤ g x := h.sign x

namespace Twine

variable {q : (X → ℝ) → (X → ℝ) → ∀ i, L i}
  (T : Twine m p u q) (F : ∀ i, Clip (L i)) {v w f g : X → ℝ}

def premium (u : Ultrafilter N) (q : (X → ℝ) → (X → ℝ) → ∀ i, L i)
    (F : ∀ i, Clip (L i)) (v g : X → ℝ) :=
  limUnder u fun i => crossPay (F i) (q v g i) (q v 0 i)

include T

theorem gaps_le (hv : Shape p v) (hf : Shape p f) (hg : Shape p g) (h : g ≤ f) :
    Tendsto (fun i => gap (q v f i) (q v g i)) u (𝓝 (m.expect (f-g))) := by
  have e : (fun x => max (f x - g x) 0) = (f-g) :=
    funext fun x => max_eq_left (sub_nonneg.mpr (h x))
  rw [← e]; exact T.gaps hv hf hg

theorem gap_zero (hv : Shape p v) (hg : Shape p g) :
    Tendsto (fun i => gap (q v g i) (q v 0 i)) u (𝓝 (m.expect g)) := by
  simpa using T.gaps_le hv hg .zero hg.sign


theorem limit (hv : Shape p v) (hg : Shape p g) :
    Tendsto (fun i => crossPay (F i) (q v g i) (q v 0 i)) u (𝓝 (premium u q F v g)) :=
  tendsto_lim _ (.of_forall fun _ => cross_nonneg ..)
    (((T.gap_zero hv hg).eventually (ge_mem_nhds (lt_add_one _))).mono
      fun _ h => (cross_gap ..).trans h)

private theorem add (hv : Shape p v) (hf : Shape p f) (hg : Shape p g)
    (h : ∀ x, f x = 0 ∨ g x = 0) :
    premium u q F v (f+g) = premium u q F v f + premium u q F v g := by
  have hs : Shape p (f+g) := ⟨hf.pl.add hg.pl, add_nonneg hf.sign hg.sign⟩
  have a : Approx u (q v (f+g)) (fun i => q v f i ⊔ q v g i) := by
    refine T.move .up hv hf hv hg hv hs ?_
    intro r _ x
    rw [Move.val,Pi.add_apply,max_sub_sub_right]
    rcases h x with k|k
    · rw [k,zero_add,max_eq_right (hg.nn x)]
    · rw [k,add_zero,max_eq_left (hf.nn x)]
  have b : Approx u (q v 0) (fun i => q v f i ⊓ q v g i) := by
    refine T.move .down hv hf hv hg hv .zero ?_
    intro r _ x
    rw [Move.val,Pi.zero_apply,min_sub_sub_right]
    rcases h x with k|k
    · rw [k,min_eq_left (hg.nn x)]
    · rw [k,min_eq_right (hf.nn x)]

  refine tendsto_nhds_unique (a.cross b (T.limit F hv hs)) ?_
  exact ((Approx.refl.cross b (T.limit F hv hf)).add
    (Approx.refl.cross b (T.limit F hv hg))).congr fun i => (cross_add ..).symm

private theorem same (hv : Shape p v) (hw : Shape p w) (hg : Shape p g)
    (h : v ≤ w) (he : ∀ x, 0 < g x → v x = w x) :
    premium u q F v g = premium u q F w g := by
  have a : Approx u (q v g) (fun i => q w g i ⊔ q v 0 i) := by
    refine T.move .up hw hg hv .zero hv hg ?_
    intro r r0 x
    rw [Move.val,Pi.zero_apply]
    rcases (hg.nn x).eq_or_lt with k|k
    · rw [← k]
      exact (max_eq_right (sub_le_sub_left (mul_le_mul_of_nonneg_left (h x) r0) _)).symm
    rw [he x k, max_eq_left (sub_le_sub_right k.le _)]
  have b : Approx u (q w 0) (fun i => q w g i ⊓ q v 0 i) := by
    refine T.move .down hw hg hv .zero hw .zero ?_
    intro r r0 x
    rw [Move.val,Pi.zero_apply]
    rcases (hg.nn x).eq_or_lt with k|k
    · rw [← k]
      exact (min_eq_left (sub_le_sub_left (mul_le_mul_of_nonneg_left (h x) r0) _)).symm
    rw [he x k, min_eq_right (sub_le_sub_right k.le _)]
  refine tendsto_nhds_unique (a.cross .refl (T.limit F hv hg)) ?_
  refine (Approx.refl.cross b (T.limit F hw hg)).congr ?_
  intro i; rw [cross_sup,cross_inf]


theorem stitch (st : ∀ i, (F i).Stationary) :
    Stitch m p (premium u q F) where
  bound hv hg :=
    le_of_tendsto_of_tendsto' (T.limit F hv hg) (T.gap_zero hv hg)
      fun _ => cross_gap ..
  same := T.same F
  add := T.add F
  lip {v f g} hv hf hg h := by
    constructor
    · rw [sub_nonneg]
      have l := T.gaps hv hf hg
      have e : m.expect (fun x => max (f x - g x) 0) = 0 :=
        (m.congr fun x => max_eq_right (sub_nonpos.mpr (h x))).trans (m.expect_const _)
      rw [e] at l
      have k := (T.limit F hv hg).add l
      rw [add_zero] at k
      exact le_of_tendsto_of_tendsto' (T.limit F hv hf) k fun _ => cross_left ..
    rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto' (T.limit F hv hg)
      ((T.limit F hv hf).add (T.gaps_le hv hg hf h)) fun _ => cross_left ..

  mid {v w r g} hv hw hr hg h := by
    let t : Fraction := ⟨1/2,by constructor <;> norm_num⟩
    have step (f) (hf : Shape p f) :
        Approx u (q w f) (fun i => blend t (q v f i) (q r f i)) :=
      T.move (.mix t) hv hf hr hf hw hf fun a _ x => by
        simp only [Move.val,t,h]
        ring
    exact le_of_tendsto_of_tendsto'
      ((step g hg).cross (step 0 .zero) (T.limit F hw hg))
      (((T.limit F hv hg).const_mul _).add ((T.limit F hr hg).const_mul _))
      fun i => cross_blend _ (st i) t _ _ _ _

/-- Adaptive stitching, giving actual convergence of pay once the
constant-price laws are supplied. -/
theorem pays [CompactSpace X] {S : ℝ → X → ℝ} {a b} (a0 : 0 ≤ a)
    (c : Curve p a b S) (s0 : ∀ t ∈ Set.Icc a b, 0 ≤ S t)
    (st : ∀ i, (F i).Stationary)
    (fix : ∀ t ∈ Set.Icc a b, ∀ f, Shape p f →
      Tendsto (fun i => crossPay (F i) (q (fun _ => t) f i) (q (fun _ => t) 0 i)) u
        (𝓝 (m.expect (fun x => max (f x - S t x) 0))))
    (z : ℝ) :
    Tendsto (fun i => (F i).pay (q p 0 i) z) u
      (𝓝 (m.expect (fun x => max (z - S (p x) x) 0))) := by
  rcases le_total z 0 with hz|hz
  · have e : m.expect (fun x => max (z - S (p x) x) 0) = 0 :=
      (m.congr fun x => max_eq_right (sub_nonpos.mpr
        (hz.trans (s0 _ (c.range x) x)))).trans (m.expect_const _)
    rw [e]
    refine tendsto_const_nhds.congr fun i => le_antisymm ((F i).pay_nonneg ..) ?_
    simpa using (F i).pay_mono (q p 0 i) hz
  have hp : Shape p p := ⟨.price,fun x => a0.trans (c.range x).1⟩
  have shape : Shape p (fun _ => z) := .const hz
  have e := (T.stitch F st).value a0 c s0
    (fun t ht _ hf => tendsto_nhds_unique (T.limit F (.const (a0.trans ht.1)) hf)
      (fix t ht _ hf)) shape
  have l := T.limit F hp shape
  rw [e] at l
  have k : Approx u (q p (fun _ => z)) (fun i => roll z (q p 0 i)) :=
    T.move (.shift z) hp .zero hp .zero hp shape fun a _ x => by
      rw [Move.val,Pi.zero_apply]
      ring
  exact k.cross .refl l

end Twine
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
