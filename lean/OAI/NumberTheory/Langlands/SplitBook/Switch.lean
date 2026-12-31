module

public import OAI.NumberTheory.Langlands.BoxBook
public import OAI.NumberTheory.Langlands.CAT0PairingBounds

/-!
# Switching blocks

Two disjoint axis blocks `a`, `d` of the same size in a matrix
`SplitBook`. Three round trips switch pairing lower bounds from
one block to the other via an arbitrary isomorphism, without
disturbing other blocks. Positive probes in the source may also
have components outside both blocks.

* First trip along non-target, with complement the graph of
  minus-switch. Sends target to graph.
* Second trip along graph, with complement non-source.
  Sends source probes into target.
* Third trip along non-source, standard complement.
  Sends graph into source.
* Add negative ambient pair (source + target as block)
  to positive source: negative target.

Used for the initial switch in calibration, switching high-side
columns to periods.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SplitBook

open PageMatrix

variable {R S I A B : Type*} [Ring R] [MetricSpace S] [Zero S] [CAT0Cone S]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)
local notation "Z" => zone (R := R)

variable (P : SplitBook (Matrix I I R) S)

omit [DecidableEq I] in
lemma cpos_parallel {e : Matrix I I R} (he : IsIdempotentElem e)
    {x : Matrix I A R} (hx : CSplit x) (h : e * x = x) :
    ConeParallel (P.pos e) (P.neg e) (P.cpos x) := by
  obtain ⟨r, hr⟩ := hx
  have h' : (r * e) * x = 1 := by rw [Matrix.mul_assoc, h, hr]
  rw [P.cpos_split h']
  apply P.pos_parallel he (idem_of_split h')
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc x _ e, Matrix.mul_assoc r, he.eq]

/-- Initial projector. -/
def swap₁ (a d : A ↪ I) (U : (Matrix A A R)ˣ) : Matrix I I R :=
  1 - Z d + paste a d (U⁻¹).val

/-- Graph projector. -/
def swap₂ (a d : A ↪ I) (U : (Matrix A A R)ˣ) : Matrix I I R :=
  Z a - paste d a U.val

/-- The three trips of switching. `x` is the initial state, `y` the final state. -/
def Swaps (a d : A ↪ I) (U : (Matrix A A R)ˣ) (x y : S) : Prop :=
  ∃ z₁ z₂,
    PairTrip (P.pos (swap₁ a d U)) (P.neg (swap₁ a d U)) x z₁ ∧
    PairTrip (P.pos (swap₂ a d U)) (P.neg (swap₂ a d U)) z₁ z₂ ∧
    PairTrip (P.pos (1 - Z a)) (P.neg (1 - Z a)) z₂ y

variable {a d : A ↪ I} (U : (Matrix A A R)ˣ)

lemma swap₁_idem (had : Apart a d) : IsIdempotentElem (swap₁ a d U) := by
  have hm := zone_idem (R := R) d
  have hd₁ : Z d * paste a d (U⁻¹).val = 0 := by
    rw [zone_eq, box_eq', had.symm.paste_mul]
  have hd₂ : paste a d (U⁻¹).val * Z d = paste a d (U⁻¹).val := by
    rw [zone_eq, box_eq', paste_mul, Matrix.mul_one]
  rw [swap₁, IsIdempotentElem, add_mul, mul_add, hm.one_sub.eq,
    mul_add, had.symm.paste_mul, add_zero, sub_mul, hd₁, sub_zero, one_mul,
    mul_sub, mul_one, hd₂, sub_self, add_zero]

lemma swap₂_idem (had : Apart a d) : IsIdempotentElem (swap₂ a d U) := by
  rw [swap₂, zone_eq, box_eq', IsIdempotentElem,
    sub_mul, mul_sub, paste_mul, Matrix.mul_one,
    had.paste_mul, sub_zero, mul_sub, paste_mul, Matrix.mul_one, had.paste_mul, sub_zero]

lemma exists_swaps [CompleteSpace S] (had : Apart a d) (x : S) :
    ∃ y, P.Swaps a d U x y := by
  obtain ⟨z₁, h₁⟩ := (P.opposite (swap₁_idem U had)).exists_pairTrip x
  obtain ⟨z₂, h₂⟩ := (P.opposite (swap₂_idem U had)).exists_pairTrip z₁
  obtain ⟨_, h₃⟩ := (P.opposite (zone_idem a).one_sub).exists_pairTrip z₂
  exact ⟨_, _, _, h₁, h₂, h₃⟩

namespace Swaps

variable {P U} {x y : S} (s : P.Swaps a d U x y)
include s

omit [CAT0Cone S] in
lemma radius : dist y 0 ≤ dist x 0 := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := s
  exact h₃.radius.trans (h₂.radius.trans h₁.radius)

/-- Column switch. `v` can encode tags or other bystanders. -/
lemma column (had : Apart a d)
    (u : Matrix A B R) (v : Matrix I B R) (ha : π a * v = 0) (hd : π d * v = 0)
    (hs : CSplit (ι d * (U.val * u) + v)) :
    pairing x (P.cpos (ι a * u + v)) ≤ pairing y (P.cpos (ι d * (U.val * u) + v)) := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := s
  have e₂ : ι d * (U.val * u) + v = (ι a * u + v) - swap₂ a d U * (ι a * u + v) := by
    rw [swap₂, Matrix.sub_mul, zone, paste, Matrix.mul_assoc,
      Matrix.mul_assoc (ι d * _), Matrix.mul_add (π a), ha, add_zero, prj_inc_assoc,
      Matrix.mul_assoc, sub_sub_eq_add_sub, add_comm (ι a * u), add_assoc,
      add_comm (ι a * u), ← add_assoc, add_sub_cancel_right, add_comm]
  have e₁ : swap₁ a d U * (ι a * u + v) = ι a * u + v := by
    rw [swap₁, zone, paste, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc (ι d),
      Matrix.mul_assoc (ι a * _), Matrix.mul_add (π d), hd, add_zero,
      had.symm.prj_inc_assoc, Matrix.mul_zero, Matrix.mul_zero, add_zero, sub_zero, Matrix.one_mul]
  have e₃ : (1 - Z a) * (ι d * (U.val * u) + v) = ι d * (U.val * u) + v := by
    rw [zone, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_add (π a), ha, add_zero,
      had.prj_inc_assoc, Matrix.mul_zero, sub_zero, Matrix.one_mul]
  have hpre : CSplit (ι a * u + v) :=
    .of_mul (x := 1 - swap₂ a d U) (by rw [Matrix.sub_mul, Matrix.one_mul, ← e₂]; exact hs)
  have fold := P.cpos_fold (swap₂_idem U had) e₂ hs
  refine (h₁.fixed (P.cpos_parallel (swap₁_idem U had) hpre e₁)).trans ?_
  exact (h₂.test fold.eq fold.radius).trans
    (h₃.fixed (P.cpos_parallel (zone_idem a).one_sub hs e₃))

/-- Also catch the reverse block. -/
lemma back (had : Apart a d) :
    pairing x (P.pos (Z d)) ≤ pairing y (P.pos (Z a)) := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := s
  let c := -(ι d * U.val)
  let g := ι a + c
  have pc : π a * c = 0 := by dsimp [c]; rw [Matrix.mul_neg, had.prj_inc_assoc, _root_.neg_zero]
  have qc : π d * c = -U.val := by dsimp [c]; rw [Matrix.mul_neg, prj_inc_assoc]
  have cg : P.cpos c = P.pos (Z d) := by
    have h : -((U⁻¹).val * π d) * c = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, qc, Matrix.mul_neg, neg_neg, U.inv_mul]
    rw [P.cpos_split h, zone]
    dsimp [c]
    rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.val, U.mul_inv, Matrix.one_mul]
  have pg : π a * g = 1 := by dsimp [g]; rw [Matrix.mul_add, pc, add_zero, prj_inc]
  have hg : CSplit g := ⟨_, pg⟩
  have e₁ : g = c - swap₁ a d U * c := by
    rw [swap₁, zone, paste, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc (ι d), qc, Matrix.mul_assoc (ι a * _), qc, Matrix.mul_assoc (ι a),
      Matrix.mul_neg, Matrix.mul_neg, U.inv_mul, Matrix.mul_neg, Matrix.mul_one]
    dsimp [g, c]
    rw [sub_self, zero_add, sub_neg_eq_add, add_comm]
  have e₂ : swap₂ a d U * g = g := by
    rw [swap₂, zone, paste, Matrix.sub_mul, Matrix.mul_assoc, pg, Matrix.mul_assoc, pg,
      Matrix.mul_one, Matrix.mul_one]
    exact sub_eq_add_neg ..
  have e₃ : ι a = g - (1 - Z a) * g := by
    rw [zone, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, pg, Matrix.mul_one,
      sub_sub_cancel]
  have f₁ := P.cpos_fold (swap₁_idem U had) e₁ hg
  have f₃ := P.cpos_fold (zone_idem a).one_sub e₃ (split_inc a)
  rw [← cg, ← P.cpos_inc a]
  exact (h₁.test f₁.eq f₁.radius).trans
    ((h₂.fixed (P.cpos_parallel (swap₂_idem U had) hg e₂)).trans (h₃.test f₃.eq f₃.radius))

lemma bystander_column (had : Apart a d)
    {v : Matrix I B R} (hv : CSplit v) (ha : π a * v = 0) (hd : π d * v = 0) :
    pairing x (P.cpos v) ≤ pairing y (P.cpos v) := by
  simpa using s.column had 0 v ha hd (by simpa)

lemma bystander_pos (had : Apart a d) {b : B ↪ I} (ha : Apart a b) (hd : Apart d b) :
    pairing x (P.pos (Z b)) ≤ pairing y (P.pos (Z b)) := by
  rw [← P.cpos_inc]
  exact s.bystander_column had (split_inc _) ha.prj_inc hd.prj_inc

private lemma negative (had : Apart a d)
    {e : Matrix I I R} (he : IsIdempotentElem e)
    (ha : Commute (Z a) e) (hd : Commute (Z d) e)
    (hf : Commute (paste a d (U⁻¹).val) e)
    (hg : Commute (paste d a U.val) e) :
    pairing x (P.neg e) ≤ pairing y (P.neg e) := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := s
  refine (h₁.fixed (P.neg_parallel (swap₁_idem U had) he ?_)).trans ?_
  · exact ((Commute.one_left e).sub_left hd).add_left hf
  exact (h₂.fixed (P.neg_parallel (swap₂_idem U had) he (ha.sub_left hg))).trans
    (h₃.fixed (P.neg_parallel (zone_idem a).one_sub he ((Commute.one_left e).sub_left ha)))

lemma bystander_neg (had : Apart a d) {b : B ↪ I} (ha : Apart a b) (hd : Apart d b) :
    pairing x (P.neg (Z b)) ≤ pairing y (P.neg (Z b)) := by
  apply s.negative had (zone_idem _) ha.orth.commute hd.orth.commute
  · rw [Commute, SemiconjBy, zone_eq, box_eq', hd.paste_mul, ha.symm.paste_mul]
  · rw [Commute, SemiconjBy, zone_eq, box_eq', ha.paste_mul, hd.symm.paste_mul]

omit s in
private lemma paste_comm (had : Apart a d) (M : Matrix A A R) :
    Commute (paste a d M) (Z a + Z d) := by
  rw [Commute, SemiconjBy, zone_eq a, zone_eq d, box_eq', box_eq',
    mul_add, add_mul, paste_mul, paste_mul,
    had.symm.paste_mul, had.symm.paste_mul, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]

/-- Transport the negative pairing lower bound to the target block. -/
lemma negative_dst (had : Apart a d) :
    pairing x (P.neg (Z a + Z d)) + pairing x (P.pos (Z d)) ≤ pairing y (P.neg (Z d)) := by
  have whole := s.negative had had.orth.add
    ((Commute.refl _).add_right had.orth.commute)
    (had.symm.orth.commute.add_right (.refl _))
    (paste_comm had _) (by rw [add_comm]; exact paste_comm had.symm _)
  refine (add_le_add whole (s.back had)).trans ?_
  have sub := P.neg_sub had.orth.subLeft
  rw [add_sub_cancel_left] at sub
  rw [← sub, pairing_comm y, pairing_comm y, pairing_comm y]
  exact pairing_coneAdd_ge ..

end Swaps

end OAI.NumberTheory.Langlands.SplitBook
