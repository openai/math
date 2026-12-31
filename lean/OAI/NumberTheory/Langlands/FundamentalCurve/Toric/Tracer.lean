module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist
public import OAI.NumberTheory.Langlands.OC.RealizationBasic

/-!
# Monomial gauges and matrix reach
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections Filter
open scoped Ac

@[implicit_reducible] def asFrame {R : Arith} (A : R.Bundle) : Arith.Frame A.gen :=
  ⟨A.obj,A.iso,inferInstance⟩

variable {s : Scale} {B : Base} (r : Realization s B)
  {G : Type} [Finite G] (v : G → B.R.Place)

namespace Tracer

open Arith (manyTwist)

variable (X : Wire s) (x : G → Track X.space) (T : Arith.Frame (r.obj X).gen)

/-- An approximate monomial block of the identity in a pair of gauges. -/
structure Chip (F : LField) (ε : ℝ) where
  m : Mat X.space X.space F
  ok : m.Admissible
  up : G → ℝ
  dn : G → ℝ
  bounds (g) : ∀ᶠ i in s.U, ∀ j k, m i k j ≠ 0 →
    up g ≤ x g i k + ε ∧ dn g ≤ -x g i j + ε
  upper : T.bundle.Budget (r.obj X) (r.map X X m) (manyTwist v up)
  lower : (r.obj X).Budget T.bundle (r.map X X m) (manyTwist v dn)

/-- Identity decomposes as a nonempty sum of chips to any tolerance. -/
def Traced : Prop :=
  ∀ (F : LField) (ε : ℝ), 0 < ε →
    ∀ P : Mor (r.obj X).gen (r.obj X).gen → Prop,
       (∀ (a : Chip r v X x T F ε), P (r.map X X a.m)) →
      (∀ f g, P f → P g → P (f + g)) →
      P (aid _)

variable {r v X x T} {Y : Wire s} {y : G → Track Y.space}
  {T' : Arith.Frame (r.obj Y).gen}
  {F : LField} {ε : ℝ}

@[implicit_reducible] def Chip.tensor (a : Chip r v X x T F (ε/2))
    (b : Chip r v Y y T' F (ε/2)) :
    Chip r v (X.pair Y) (fun g => pairTrack (x g) (y g))
      (asFrame (T.bundle.tensor T'.bundle)) F ε where
  m := a.m.tensor b.m
  ok := a.ok.tensor b.ok
  up := a.up + b.up
  dn := a.dn + b.dn
  bounds g := by
    filter_upwards [a.bounds g,b.bounds g] with i ha hb j k h
    rw [Mat.tensor_apply, mul_ne_zero_iff] at h
    simp only [pairTrack, Pi.add_apply]
    specialize ha _ _ h.left
    specialize hb _ _ h.right
    constructor <;> linarith
  upper := by
    rw [(r.good F).tensor a.ok b.ok, map_add]
    exact a.upper.tensor b.upper
  lower := by
    rw [(r.good F).tensor a.ok b.ok, map_add]
    exact a.lower.tensor b.lower

lemma Traced.tensor (a : Traced r v X x T) (b : Traced r v Y y T') :
    Traced r v (X.pair Y) (fun g => pairTrack (x g) (y g))
      (asFrame (T.bundle.tensor T'.bundle)) := by
  intro F ε h P gen add
  suffices P (aid (r.obj X).gen ⊗ₐ aid (r.obj Y).gen) by rw [tMap_aid] at this; exact this
  apply a F (ε/2) (half_pos h) (fun f => P (f ⊗ₐ aid (r.obj Y).gen)) _
    (fun _ _ p q => by rw [add_tMap]; exact add _ _ p q)
  intro m
  apply b F (ε/2) (half_pos h) (fun f => P (r.map X X m.m ⊗ₐ f)) _
    (fun _ _ p q => by rw [tMap_add]; exact add _ _ p q)
  intro n
  rw [← (r.good F).tensor m.ok n.ok]
  exact gen (m.tensor n)

private lemma support {X Y Z : Space s} (A : Mat X Y F) (C : Mat Y Z F)
    {i : s.ι} {j k} (h : A.seq C i k j ≠ 0) :
    ∃ l, A i l j ≠ 0 ∧ C i k l ≠ 0 := by
  rw [Mat.seq_apply, Matrix.mul_apply] at h
  obtain ⟨l,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨l,(mul_ne_zero_iff.mp e).symm⟩

variable {M : Mat X.space Y.space F} {d : G → ℝ} {D : B.R.Twist}

private lemma sandwich (a : Chip r v X x T F ε) (b : Chip r v Y y T' F ε)
    (ok : M.Admissible) (h : (r.obj X).Budget (r.obj Y) (r.map X Y M) D)
    (e : ∀ g, Reach M (x g) (y g) (d g)) :
    T.bundle.Budget T'.bundle (r.map X X a.m ≫ₐ r.map X Y M ≫ₐ r.map Y Y b.m)
      (D + manyTwist v d + manyTwist v (fun _ => 2 * ε)) := by
  by_cases p : a.up + b.dn ≤ d + (fun _ => 2 * ε)
  · apply (a.upper.seq (h.seq b.lower)).mono
    rw [add_left_comm, add_assoc D, ← map_add, ← map_add]
    exact add_le_add le_rfl (Arith.manyTwist_mono v p)
  rw [← (r.good F).seq ok b.ok, ← (r.good F).seq a.ok (ok.seq b.ok),
    (r.good F).congr (N := 0) (a.ok.seq (ok.seq b.ok)), (r.good F).zero ok.grade]
  · exact Arith.Bundle.budget_bot
  change ¬∀ g, a.up g + b.dn g ≤ d g + 2 * ε at p
  obtain ⟨g,p⟩ := not_forall.mp p
  obtain ⟨u,hu,s⟩ := exists_between (lt_sub_iff_add_lt.mpr (lt_of_not_ge p))
  filter_upwards [a.bounds g,b.bounds g,e g u hu] with i ha hb hd
  ext k j
  by_contra hc
  obtain ⟨l,hl,z⟩ := support _ _ hc
  obtain ⟨m,hm,hb'⟩ := support _ _ z
  linarith [ha _ _ hl,hb _ _ hb',hd _ _ hm]

lemma Traced.budget (ta : Traced r v X x T) (tb : Traced r v Y y T')
    (ok : M.Admissible) (h : (r.obj X).Budget (r.obj Y) (r.map X Y M) D)
    (e : ∀ g, Reach M (x g) (y g) (d g)) :
    T.bundle.Budget T'.bundle (r.map X Y M) (D + manyTwist v d) := by
  let := Fintype.ofFinite G
  apply Arith.Bundle.budget_of_eps (∑ g, (v g).weight * 2)
  intro ε he
  refine ⟨manyTwist v (fun _ => 2 * ε), ?_, ?_, ?_⟩
  · simpa only [map_zero] using
      (Arith.manyTwist_mono v (show 0 ≤ (fun _ : G => 2 * ε) from
        fun _ => mul_nonneg (by norm_num) he.le))
  · rw [Arith.deg_manyTwist, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ => by ring).le
  let P f g := T.bundle.Budget T'.bundle
    (Mor.seq (X := (r.obj X).gen) f (r.map X Y M ≫ₐ g))
    (D + manyTwist v d + manyTwist v (fun _ => 2 * ε))
  suffices P (aid _) (aid _) by
    unfold P at this
    rwa [Mor.aid_seq, Mor.seq_aid] at this
  refine ta F ε he (fun f => P f (aid _)) (fun a => ?_) (fun f g p q => ?_)
  · exact tb F ε he _ (fun b => sandwich a b ok h e)
      (fun f g p q => by unfold P; rw [Mor.seq_add, Mor.seq_add]; exact p.add q)
  · unfold P; rw [Mor.add_seq]; exact p.add q

end Tracer
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
