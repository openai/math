module

public import OAI.NumberTheory.Langlands.BoxBook

/-!
# Graph projection

Given a positive reading of a graph and both signs of the source
block, we can derive a positive reading of (image plus kernel), in
the split case.

In linear algebra notation this is
`([graph] + [src]) + (-[src]) = [ker ⊕ image]`,
so pairing lower bounds add through the operation.
The first addition is unchanged by replacing the graph with the
kernel-plus-image, by a *fold* along the non-kernel part of the
source.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R A D : Type*} [Ring R] [Fintype A] [Fintype D]

/-- The matrix image is exactly given by a specified projector;
via explicit splitting identities. -/
structure Hits (L : Matrix D A R) (b : Matrix D D R) : Prop where
  left : b * L = L
  right : ∃ t : Matrix A D R, L * t = b

namespace Hits

variable {L : Matrix D A R} {b : Matrix D D R}

theorem idem (h : Hits L b) : IsIdempotentElem b := by
  obtain ⟨t, rfl⟩ := h.right
  exact idem_of_mul_mul h.left

theorem section_exists (h : Hits L b) :
    ∃ t : Matrix A D R, L * t = b ∧ t * b = t := by
  obtain ⟨t, ht⟩ := h.right
  exact ⟨t * b, by rw [← Matrix.mul_assoc, ht, h.idem.eq], by rw [Matrix.mul_assoc, h.idem.eq]⟩

theorem of_idem (h : IsIdempotentElem b) : Hits b b :=
  ⟨h, _, h⟩

theorem left_sub (h : Hits L b) {c : Matrix D D R} (hc : SubIdem c b) :
    Hits (c * L) c := by
  obtain ⟨t, ht⟩ := h.right
  exact ⟨by rw [← Matrix.mul_assoc, hc.left.eq], t, by rw [Matrix.mul_assoc, ht, hc.mul]⟩

theorem mul_right {B : Type*} [Fintype B] [DecidableEq A]
    (h : Hits L b) {x : Matrix A B R} {y : Matrix B A R}
    (hx : x * y = 1) : Hits (L * x) b := by
  obtain ⟨t, ht⟩ := h.right
  exact ⟨by rw [← Matrix.mul_assoc, h.left], y * t,
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc x, hx, Matrix.one_mul, ht]⟩

theorem mul_unit [DecidableEq A] (h : Hits L b) {x : Matrix A A R}
    (hx : IsUnit x) : Hits (L * x) b :=
  h.mul_right hx.unit.mul_inv

end Hits

variable {I : Type*} [DecidableEq I]

namespace PageMatrix

omit [Fintype A]

/-- A rectangular column reading the graph of a map. -/
def graph (a : A ↪ I) (d : D ↪ I) (L : Matrix D A R) :
    Matrix I A R := inc (R := R) a + inc (R := R) d * L

lemma map_graph {S : Type*} [Ring S] (f : R →+* S) (a : A ↪ I) (d : D ↪ I)
    (L : Matrix D A R) : (graph a d L).map f = graph a d (L.map f) := by
  simp only [graph, Matrix.map_add f (map_add f), Matrix.map_mul, map_inc]

variable [Fintype I] [DecidableEq A]

lemma Apart.prj_graph {a : A ↪ I} {d : D ↪ I}
    (h : Apart a d) (L : Matrix D A R) : prj (R := R) a * graph a d L = 1 := by
  rw [graph, Matrix.mul_add, PageMatrix.prj_inc, h.prj_inc_assoc, add_zero]

lemma Apart.split_graph {a : A ↪ I} {d : D ↪ I}
    (h : Apart a d) (L : Matrix D A R) : CSplit (graph a d L) :=
  ⟨_, h.prj_graph L⟩

end PageMatrix

variable [Fintype I] [DecidableEq A] [DecidableEq D]

open PageMatrix

namespace SplitBook

variable {S : Type*} [MetricSpace S] [Zero S] [CAT0Cone S]
  (P : SplitBook (Matrix I I R) S)

omit [DecidableEq I] in
/-- Geometric part: Fold along `e`. Extend the translation from
`e` to `mask` since the leftover part is also parallel. -/
private theorem fold_ext
    {mask e k : Matrix I I R} {x y : S}
    (h : ConeFold (P.pos e) (P.neg e) x y)
    (ho : OrthIdem e k) (hs : e + k = mask)
    (hx : ConeParallel (P.pos k) (P.neg k) x)
    (hy : ConeParallel (P.pos k) (P.neg k) y)
    (hy' : ConeParallel (P.pos mask) (P.neg mask) y) :
    coneAdd (coneAdd x (P.pos mask)) (P.neg mask) = y := by
  have he := P.pos_parallel ho.right ho.left ho.symm.commute
  have hxy : coneAdd x (P.pos mask) = coneAdd y (P.pos mask) := by
    rw [← hs, P.pos_orth ho, ← (hx.flat he).assoc, ← (hy.flat he).assoc, h.add_eq]
  rw [hxy, hy'.cancel]

/-- Graph projection identity: with leakage in the kernel block. -/
theorem graph_project
    {a : A ↪ I} {d : D ↪ I} (had : Apart a d)
    {L : Matrix D A R} {b : Matrix D D R} (h : Hits L b) :
    ∃ k, SubIdem k (zone a) ∧
      coneAdd (coneAdd (P.cpos (graph a d L)) (P.pos (zone a))) (P.neg (zone a)) =
      P.pos (k + box d b) := by
  obtain ⟨T, hT, hTb⟩ := h.section_exists
  let e := T * L
  have he : IsIdempotentElem e :=
    idem_of_mul_mul' (by rw [hT, h.left])
  let K := 1 - e
  have hK : IsIdempotentElem K := he.one_sub
  have hLK : L * K = 0 := by
    rw [show K = 1 - T * L from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hT, h.left, sub_self]
  have hKT : K * T = 0 := by
    rw [show K = 1 - T * L from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hT, hTb,
      sub_self]
  let m : Matrix I A R := inc (R := R) a * K + inc (R := R) d * L
  let r : Matrix A I R := K * prj (R := R) a + T * prj (R := R) d
  let k := box a K
  have pm : prj (R := R) a * m = K := by
    dsimp [m]
    rw [Matrix.mul_add, prj_inc_assoc, had.prj_inc_assoc, add_zero]
  have qm : prj (R := R) d * m = L := by
    dsimp [m]
    rw [Matrix.mul_add, had.symm.prj_inc_assoc, prj_inc_assoc, zero_add]
  have rm : r * m = 1 := by
    dsimp [r]
    rw [Matrix.add_mul, Matrix.mul_assoc, pm, Matrix.mul_assoc, qm, hK.eq]
    exact sub_add_cancel _ e
  have mr : m * r = k + box d b := by
    have mk : m * K = inc (R := R) a * K := by
      dsimp [m]
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hLK, Matrix.mul_zero,
        add_zero, hK.eq]
    have mt : m * T = inc (R := R) d * b := by
      dsimp [m]
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hKT, Matrix.mul_zero, zero_add, hT]
    dsimp [r]
    rw [Matrix.mul_add, ← Matrix.mul_assoc m K, mk, ← Matrix.mul_assoc m T, mt]
    rfl
  have hm : m = graph a d L - box a e * graph a d L := by
    rw [box_eq, Matrix.mul_assoc, had.prj_graph, Matrix.mul_one, graph]
    dsimp [m, K]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_add_eq_add_sub]
  have hk : SubIdem k (zone a) := box_sub a hK
  refine ⟨k, hk, ?_⟩
  have ho : OrthIdem (box a e) k := (SubIdem.one he).orth.map (box a)
  have fold := P.cpos_fold ho.left hm ⟨_, rm⟩
  rw [P.cpos_split rm, mr] at fold
  have ob : OrthIdem (box d b) (zone a : Matrix I I R) :=
    had.symm.orth.of_sub (box_sub _ h.idem)
  have ok : OrthIdem k (box d b) := ob.symm.of_sub hk
  apply P.fold_ext fold ho
  · dsimp [k, K]
    rw [← map_add, add_sub_cancel, zone_eq]
  · rw [P.cpos_split (had.prj_graph L)]
    apply P.pos_parallel hk.left (idem_of_split (had.prj_graph L))
    have lhs : k * graph a d L = inc (R := R) a * K := by
      dsimp [k]
      rw [box_eq, Matrix.mul_assoc, had.prj_graph, Matrix.mul_one]
    have rhs : graph a d L * K = inc (R := R) a * K := by
      rw [graph, Matrix.add_mul, Matrix.mul_assoc, hLK, Matrix.mul_zero, add_zero]
    rw [← Matrix.mul_assoc, lhs, Matrix.mul_assoc (graph a d L)]
    dsimp [k]
    rw [prj_box, ← Matrix.mul_assoc (graph a d L), rhs]
  · exact P.pos_parallel hk.left ok.add ok.subLeft.commute
  · exact P.pos_parallel hk.right ok.add (hk.commute.symm.add_right ob.symm.commute)

end SplitBook

end OAI.NumberTheory.Langlands
