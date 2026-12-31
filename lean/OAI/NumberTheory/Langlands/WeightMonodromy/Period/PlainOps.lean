module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Plain
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas.Sides
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat.Pane
public import OAI.NumberTheory.Langlands.PassiveGraph
public import OAI.NumberTheory.Langlands.SplitBook.Switch

/-!
# Algebra and transport on plain matrices
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {R : Type*} [Ring R] {f : R →+* R}

namespace Plain

variable {d : ℕ} {u : R}

theorem pane (s : Finset (Fin d)) (hu : f u = u) : Plain f (pane s u) := by
  unfold Plain
  rw [pane_map, hu]

theorem onRow {x : BoxMat d R} (hx : Plain f x) : Plain f (onRow x) := by
  unfold Plain at *
  rw [← onRow_map, hx]

theorem sides (C : Canvas) {x : Bool → Matrix C.Ax C.Ax R}
    (hx : ∀ b, Plain f (x b)) : Plain f (C.sides x) := by
  unfold Plain at *
  rw [C.sides_map, funext hx]

end Plain

open SplitBook

variable {I A D : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]

theorem Plain.swap₁ {u : (Matrix A A R)ˣ} (h : Plain f u.val) (a d : A ↪ I) :
    Plain f (swap₁ a d u) := (one.sub (.zone _)).add (h.unit_inv.paste ..)

theorem Plain.swap₂ {u : (Matrix A A R)ˣ} (h : Plain f u.val) (a d : A ↪ I) :
    Plain f (swap₂ a d u) := (zone _).sub (h.paste ..)

namespace MatchPlain

variable [Fintype I] {S : Type*} [MetricSpace S] [Zero S] {P Q : SplitBook (Matrix I I R) S}

theorem graph [Fintype D]
    (h : MatchPlain f P Q)
    {a : A ↪ I} {d : D ↪ I} (had : Apart a d)
    {L : Matrix D A R} (hL : Plain f L) :
    P.cpos (graph a d L) = Q.cpos (graph a d L) := by
  rw [P.cpos_split (had.prj_graph L), Q.cpos_split (had.prj_graph L)]
  refine h.pos ?_ (idem_of_mul_mul ?_)
  · exact ((Plain.inc _).add ((Plain.inc _).mul hL)).mul (.prj _)
  · rw [Matrix.mul_assoc, had.prj_graph, Matrix.mul_one]

omit [DecidableEq I] in
theorem trip (h : MatchPlain f P Q) {e : Matrix I I R}
    (hp : Plain f e) (he : IsIdempotentElem e) {x y : S}
    (hs : PairTrip (P.pos e) (P.neg e) x y) : PairTrip (Q.pos e) (Q.neg e) x y := by
  rwa [← h.pos hp he, ← h.neg hp he]

theorem swaps (h : MatchPlain f P Q)
    {a d : A ↪ I} (had : Apart a d)
    {u : (Matrix A A R)ˣ} (hu : Plain f u.val) {x y : S}
    (hs : P.Swaps a d u x y) : Q.Swaps a d u x y := by
  obtain ⟨z₁, z₂, h₁, h₂, h₃⟩ := hs
  exact ⟨z₁, z₂,
    h.trip (hu.swap₁ ..) (swap₁_idem _ had) h₁,
    h.trip (hu.swap₂ ..) (swap₂_idem _ had) h₂,
    h.trip (Plain.one.sub (.zone _)) (SubIdem.one (zone_idem _)).sub h₃⟩

end MatchPlain

/-!
## Trimming

The elementary move projecting out some plain part of the destination.
It preserves lower bounds on signed bystanders, and on any commuting
destination block. Positive column probes project.
-/

variable [Fintype I] [Fintype D] [DecidableEq D]
  {S : Type*} [MetricSpace S] [Zero S]
  (P : SplitBook (Matrix I I R) S)

/-- `x` to `y` trims destination `d`, keeping part `e`. -/
structure Trims (d : D ↪ I) (e : Matrix D D R) (x y : S) : Prop where
  idem : IsIdempotentElem e
  trip : PairTrip (P.pos (box d (1-e))) (P.neg (box d (1-e))) x y

variable {P} {d : D ↪ I} {e : Matrix D D R} {x y : S}

theorem MatchPlain.trims {Q : SplitBook (Matrix I I R) S}
    (h : MatchPlain f P Q) (hp : Plain f e) (hs : Trims P d e x y) :
    Trims Q d e x y :=
  ⟨hs.idem, h.trip ((Plain.one.sub hp).box _) (hs.idem.one_sub.map _) hs.trip⟩

variable [CAT0Cone S]

theorem exists_trims [CompleteSpace S] (P : SplitBook (Matrix I I R) S)
    (d : D ↪ I) (he : IsIdempotentElem e) (x : S) :
    ∃ y, Trims P d e x y := by
  obtain ⟨y, hy⟩ := (P.opposite (he.one_sub.map (box d))).exists_pairTrip x
  exact ⟨y, he, hy⟩

namespace Trims

variable (h : Trims P d e x y)
include h

theorem neg_dst :
    pairing x (P.neg (zone d)) ≤ pairing y (P.neg (zone d)) :=
  h.trip.fixed (P.neg_parallel (h.idem.one_sub.map _) (zone_idem _)
    (box_sub d h.idem.one_sub).commute)

theorem pos_dst {b : Matrix D D R} (hb : IsIdempotentElem b) (hc : Commute b e) :
    pairing x (P.pos (box d b)) ≤ pairing y (P.pos (box d b)) :=
  h.trip.fixed (P.pos_parallel (h.idem.one_sub.map _) (hb.map _)
    (((Commute.one_left _).sub_left hc.symm).map (box d)))

variable {a : A ↪ I}

omit [DecidableEq A] in
theorem bystander_pos (ha : Apart d a) :
    pairing x (P.pos (zone a)) ≤ pairing y (P.pos (zone a)) :=
  h.trip.fixed (P.pos_parallel (h.idem.one_sub.map _) (zone_idem _)
    (ha.orth.of_sub (box_sub d h.idem.one_sub)).commute)

omit [DecidableEq A] in
theorem bystander_neg (ha : Apart d a) :
    pairing x (P.neg (zone a)) ≤ pairing y (P.neg (zone a)) :=
  h.trip.fixed (P.neg_parallel (h.idem.one_sub.map _) (zone_idem _)
    (ha.orth.of_sub (box_sub d h.idem.one_sub)).commute)

local notation "π" => prj (R := R)
local notation "ι" => inc (R := R)

theorem bystander_col {v : Matrix I A R} (hv : CSplit v) (hd : π d * v = 0) :
    pairing x (P.cpos v) ≤ pairing y (P.cpos v) := by
  have he : box d (1-e) * v = 0 := by
    rw [box_eq, Matrix.mul_assoc, hd, Matrix.mul_zero]
  have fold := P.cpos_fold (h.idem.one_sub.map (box d)) (x := v) (by rw [he, sub_zero]) hv
  exact h.trip.test fold.eq fold.radius

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
theorem column (ha : Apart a d) {v : Matrix A B R} (hv : CSplit v) (c : Matrix D B R) :
    pairing x (P.cpos (ι a * v + ι d * c)) ≤
    pairing y (P.cpos (ι a * v + ι d * (e * c))) := by
  have split : CSplit (ι a * v + ι d * (e * c)) := by
    apply CSplit.of_mul (x := π a)
    rwa [Matrix.mul_add, prj_inc_assoc, ha.prj_inc_assoc, add_zero]
  have eq : ι a * v + ι d * (e * c) =
      (ι a * v + ι d * c) - box d (1-e) * (ι a * v + ι d * c) := by
    rw [Matrix.mul_add, ha.symm.box_inc_assoc, box_inc_assoc, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, zero_add]
    abel
  have fold := P.cpos_fold (h.idem.one_sub.map _) eq split
  exact h.trip.test fold.eq fold.radius

theorem positive_graph (ha : Apart a d) (c : Matrix D A R) :
    pairing x (P.cpos (graph a d c)) ≤ pairing y (P.cpos (graph a d (e*c))) := by
  simpa only [Matrix.mul_one, graph] using h.column ha CSplit.one c

end Trims

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
