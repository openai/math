module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajHorizon
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cursor
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Horizon reading and polarization class

With weak clock ordering, the horizon gives a partition modulo period, which
reads the cursor on the nose. The resulting identity of `tag:jump` is
given here abstractly in any real vector space: it requires only classes
assigned to the standard and dual vertices with matching change and
the Frobenius boundary rule. Thus the two jumps on a leg contribute
the same panel class with both lengths. For an auxiliary summand one
multiplies the class by the difference of lengths.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape

open Digit Real

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} (a : S.QuakeShape)
  {p : Nat.Primes} {s : Bool} {d : S.Dial}
  (hd : Cursor.Ready (a.arr s) p d)

include hd

lemma good_round (b) : (a.round p s d.color b).Good p := by
  cases b with
  | none =>
    rw [round_main]
    exact Round.good_ofPairs _ _ _ (fun _ => hd.leg _)
      (((a.arr s).order_pairwise _).mp hd.order) (fun _ _ => hd.spread ..)
  | some j =>
    rw [round_aux]
    refine Round.good_ofPairs _ _ _ (fun _ => (hd.aux _).1) ?_ (fun _ _ => (hd.aux _).2)
    intro i k h
    change Fin 1 at i k
    exact (h.ne (Subsingleton.elim ..)).elim

lemma slab_cover (b) : Slab.Cover p (a.slab p s d.color (b := b)) :=
  (a.good_round hd b).cover


local notation "r" => a.round p s d.color none
local notation "e" => Arrangement.legEquiv (a.arr s)

omit hd in
lemma main_left (i : Fin (a.pairs s none)) : (r).left i.castSucc = d.t₁ (e i) := by
  rw [round_main,Round.ofPairs_left]

omit hd in
lemma main_mid (i) : (r).mid i = d.t₃ (e i) := rfl

private lemma main_base : (r).left 0 = Cursor.base d := by
  by_cases hn : a.pairs s none = 0
  · have : IsEmpty S.Leg :=
      ⟨fun i => (Nat.ne_zero_of_lt ((e).symm i).isLt) hn⟩
    rw [Cursor.base, Set.range_eq_empty, Real.sInf_empty]
    have hz : (0 : Fin (a.pairs s none + 1)) = Fin.last _ :=
      Fin.ext (by simpa using hn.symm)
    rw [hz,round,Round.ofPairs]
    simp only [Fin.lastCases_last]
    rw [dite_eq_right (by omega)]
  let i : Fin (a.pairs s none) := ⟨0, Nat.pos_of_ne_zero hn⟩
  apply le_antisymm
  · refine le_csInf ⟨_,e i,rfl⟩ ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨j,rfl⟩ := (e).surjective j
    rw [← main_left]
    exact (a.good_round hd none).mono (Fin.zero_le _)
  · change _ ≤ (r).left i.castSucc
    rw [main_left]
    exact (hd.span _).1


variable {k : ℤ} {u : ℝ} {w : a.Horizon s none}

lemma read_main (hw : (a.slab p s d.color w).Hit p k u) :
    Cursor.main (a.arr s) p d u = (k,(a.profile s).reading w) := by
  set z := Cursor.main (a.arr s) p d u
  have read := hd.read u
  have go := a.good_round hd none
  have hz : z.1 = k := by
    change after p (Cursor.base d) u = _
    rw [← a.main_base hd]
    exact go.after_base hw
  refine Prod.ext hz ?_
  set t := u + k * logP p.val
  have criterion {f v} (h : Cursor.At (a.arr s) p f u z.1 v)
      (j : Fin (a.pairs s none)) : j.val < v.val ↔ f (e j) < t := by
    rw [← after_le, h j,hz]
    split <;> omega
  suffices H : ∀ j : Fin (a.pairs s none),
      (d.std a.step (e j) < t ↔ j.val < ((a.profile s).reading w).1.val) ∧
      (d.dual a.step (e j) < t ↔ j.val < ((a.profile s).reading w).2.val) by
    exact Prod.ext
      (Cursor.vertex_ext (fun j => (criterion read.std j).trans (H j).1))
      (Cursor.vertex_ext (fun j => (criterion read.dual j).trans (H j).2))
  intro j
  unfold Dial.std Dial.dual
  rw [← main_left (p := p), ← main_mid (p := p)]
  rcases w with ⟨i,b⟩|q
  swap
  · exact ((Nat.ne_zero_of_lt j.isLt) q.property).elim

  have L : (r).left i.castSucc < t := by
    cases b
    · exact (go.pair i).1.trans_lt hw.1
    · exact hw.1
  have U : t ≤ (r).left i.succ := by
    cases b
    · exact hw.2
    · exact hw.2.trans (go.pair i).2
  have iff_left : (r).left j.castSucc < t ↔ j.val ≤ i.val := by
    refine ⟨fun h ↦ ?_,fun h ↦ (go.mono (Fin.le_def.mpr h)).trans_lt L⟩
    by_contra! hji
    exact h.not_ge (U.trans (go.mono (Fin.le_def.mpr hji)))
  have iff_mid : (r).mid j < t ↔ j.val < i.val ∨ (j = i ∧ b = false) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases (iff_left.mp ((go.pair j).1.trans_lt h)).lt_or_eq with lt|he
      · exact .inl lt
      · obtain rfl := Fin.ext he
        cases b
        · exact .inr ⟨rfl,rfl⟩
        · exact (h.not_ge hw.2).elim
    · rintro (lt|⟨rfl,rfl⟩)
      · exact (go.pair j).2.trans_lt ((go.mono (show j.succ ≤ i.castSucc from lt)).trans_lt L)
      · exact hw.1
  cases b <;>
    simp only [Profile.reading]
  · simp only [and_true,Fin.ext_iff] at iff_mid
    split <;> rw [iff_left,iff_mid] <;> simp only [Fin.val_succ] <;> omega
  · rw [show (a.profile s).word.get i = a.step (e i) from (a.arr s).word_get _]
    simp only [Bool.true_eq_false,and_false,or_false] at iff_mid
    split_ifs with hi hj hj
    all_goals
      rw [iff_left,iff_mid]
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.lt_succ_iff,and_self]
    all_goals
      have ne : i.val ≠ j.val := fun h ↦ by obtain rfl := Fin.ext h; contradiction
      omega

lemma read_aux (i) {w : a.Horizon s (some i)}
    (hw : (a.slab p s d.color w).Hit p k u) :
    Cursor.aux p d i u = (k,(a.profile s).active i w) := by
  have h := (a.slab_cover hd _).hits_after hw
  have hz := (a.good_round hd _).after_base hw
  rw [round_aux] at hz
  change after p ((Round.ofPairs _ _ _).left (Fin.castSucc 0)) _ = _ at hz
  rw [Round.ofPairs_left] at hz
  erw [Cursor.aux]
  rcases w with ⟨j,_|_⟩|q
  · have : after p (d.a₂ i) u = k := h.1
    simp [hz,this,Profile.active]
  · have : after p (d.a₂ i) u = k+1 := h.2
    simp [hz,this,Profile.active]
  · exact (Nat.succ_ne_zero _ q.property).elim


variable {C : Type*} [AddCommGroup C] [Module ℝ C]
local notation "vot" => S.clock.signed (S.clock.span (S.clock.len d.color))
local notation "reads" => Profile.reading (a.profile s)

/-- Two leg charges, both with negative sign in the positive single-panel
class Plücker convention (`H` here takes that class as input). -/
lemma jump_main (x y : (a.profile s).Vertex → C) (H : S.Leg → C)
    (hx : ∀ i, x i.succ - x i.castSucc = H (e i))
    (hy : ∀ i, y i.succ - y i.castSucc = H (e i))
    (h0 : x 0 + y 0 = (p.val:ℝ) • (x (Fin.last _) + y (Fin.last _))) :
    ∑ w : a.Horizon s none, (a.slab p s d.color w).mass •
        (x (reads w).1 + y (reads w).2) =
      ∑ j, vot (.inl j) • H j := by
  let f w := x (reads w).1 + y (reads w).2
  refine ((a.good_round hd none).jump_mass f (fun i => x i + y i)
    (fun _ => rfl) (fun _ => rfl) h0).trans ?_
  rw [← Equiv.sum_comp (e) (fun j => vot (.inl j) • H j)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  dsimp only [f]
  rw [main_left,main_mid]

  change _ = (-(exp (d.t₁ (e i)) + exp (d.t₃ (e i)))) • H (e i)
  rw [neg_smul, ← smul_neg, add_smul, Profile.reading]
  split <;>
    simp only [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
  · rw [← neg_sub,hy, ← neg_sub (x i.succ),hx]
  · rw [← neg_sub,hx, ← neg_sub (y i.succ),hy]

omit hd in
/-- One auxiliary charge. -/
lemma jump_aux (i) (H : C) :
    ∑ w : a.Horizon s (some i), (a.slab p s d.color w).mass •
        (if (a.profile s).active i w then H else 0) =
      vot (.inr i) • H := by
  let z : a.Horizon s (some i) := .inl (0,true)
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rfl
  · rintro (⟨j,_|_⟩|q) _ ne
    · simp [Profile.active]
    · exact (ne (by rw [show j = (0 : Fin 1) from Subsingleton.elim ..])).elim
    · exact (Nat.succ_ne_zero _ q.property).elim

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape
