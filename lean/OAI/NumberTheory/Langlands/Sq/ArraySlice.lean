module

public import OAI.NumberTheory.Langlands.Sq.SqLength
public import OAI.NumberTheory.Langlands.ArrayLensFlag
public import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Slicing array scores on an auxiliary subquotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open bipro

variable {C : Ac} [Abel C] {X Y : C}
    {I J : Type*} [Finite I] [Finite J] (q : Sq X Y)

-- interval push as rank hom
section

variable [Measured C] {a b : Sb X} (ha : q.lo = a) (hb : q.hi = b) (hab : a ≤ b)

omit [Measured C] in
include ha hb in
private theorem pull_piece (x : RankIcc hab) : q.pull (q.push x.val) = x.val :=
  q.pull_push_of_mem (ha.trans_le x.lower) (x.upper.trans_eq hb.symm)

def cutRankHom (ha : q.lo = a) (hb : q.hi = b) : RankHom (RankIcc hab) (Sb Y) where
  toFun x := q.push x.val
  map_sup' x y := q.pull_injective (by
    rw [pull_sup, q.pull_piece ha hb, q.pull_piece ha hb, q.pull_piece ha hb]; rfl)
  map_inf' x y := q.pull_injective (by
    rw [pull_inf, q.pull_piece ha hb, q.pull_piece ha hb, q.pull_piece ha hb]; rfl)
  map_top' := by rw [RankIcc.val_top]; exact hb ▸ q.push_hi
  map_bot' := by rw [RankIcc.val_bot]; exact ha ▸ q.push_lo
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [one_mul, RankIcc.rk_eq, eq_sub_iff_add_eq]
    calc
      _ = rk (q.pull (q.push x.val)) := by rw [rk_pull, ha]
      _ = _ := by rw [q.pull_piece ha hb]

@[simp] theorem cutRankHom_scale : (q.cutRankHom hab ha hb).scale = 1 := rfl

theorem cutRankHom_cut (x : Sb X) :
    q.cutRankHom hab ha hb (RankIcc.cut hab x) = q.push x := by
  refine q.pull_injective ((q.pull_piece ha hb hab _).trans ?_)
  rw [RankIcc.val_cut, pull_push, ha, hb]

variable [LengthComplete C]

def pushScore (F : Score (Sb X)) : Score (Sb Y) :=
  (q.cutRankHom q.lo_le_hi rfl rfl).mapScore (F.slice q.lo_le_hi)

@[simp] theorem ge_pushScore (F : Score (Sb X)) (t) :
    (q.pushScore F).ge t = q.push (F.ge t) :=
  cutRankHom_cut ..

theorem cutRankHom_slice (F : Score (Sb X)) :
    (q.cutRankHom hab ha hb).mapScore (F.slice hab) = q.pushScore F := by
  subst a b
  rfl

end

section

def rels (I : Type*) [Finite I] :
    Sb (bip (copies I X) (copies I Y)) :=
  (bipro.lift (fun i => bip.lift (bip.fst.seq (bipro.proj _ i))
    (bip.snd.seq (bipro.proj _ i)))).pull (Sb.prodPi (fun _ => q.rel))

private theorem rels_mem (x : El (copies I X)) (y : El (copies I Y)) :
    bip.pair x y ∈ q.rels I ↔ ∀ i, q.has ((bipro.proj _ i).act x) ((bipro.proj _ i).act y) := by
  simp [rels]

def copiesSq (I : Type*) [Finite I] : Sq (copies I X) (copies I Y) where
  rel := q.rels I
  single := by
    intro x y z h g
    rw [rels_mem] at h g
    rw [← tuple_eta y, ← tuple_eta z, tuple_inj]
    exact funext fun i => q.uniq (h i) (g i)
  onto y := by
    choose x hx using (fun i => q.exists_has ((bipro.proj _ i).act y))
    exact ⟨tuple x, by simpa [rels_mem] using hx⟩

theorem copiesSq_has {x y} :
    (q.copiesSq I).has x y ↔ ∀ i, q.has ((bipro.proj _ i).act x) ((bipro.proj _ i).act y) :=
  rels_mem ..

@[simp] theorem tuple_has (x : I → El X) (y) :
    (q.copiesSq I).has (tuple x) (tuple y) ↔ ∀ i, q.has (x i) (y i) := by
  simp [copiesSq_has]

@[simp] theorem copiesSq_lo :
    (q.copiesSq I).lo = Sb.prodPi (fun _ => q.lo) := by
  ext
  simp [mem_lo, copiesSq_has]

@[simp] theorem copiesSq_hi :
    (q.copiesSq I).hi = Sb.prodPi (fun _ => q.hi) := by
  ext x
  simp [mem_hi, copiesSq_has]
  constructor
  · rintro ⟨y,h⟩ i
    exact ⟨_,h i⟩
  · intro h
    choose y hy using h
    exact ⟨tuple y, by simpa using hy⟩

end

theorem tuple_mem_push (V : Sb (copies I X)) (y) :
    tuple y ∈ (q.copiesSq I).push V ↔ ∃ x, tuple x ∈ V ∧ ∀ i, q.has (x i) (y i) := by
  rw [mem_push]
  constructor
  · rintro ⟨x,hx,h⟩
    rw [← tuple_eta x] at hx h
    exact ⟨_,hx,(q.tuple_has ..).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,hx,(q.tuple_has ..).mpr h⟩

theorem tile_push {K : Type*} [Finite K] (e : K ≃ J × I) (V : Sb (copies I X)) :
    ((q.copiesSq I).push V).tile e = (q.copiesSq K).push (V.tile e) := by
  refine Sb.ext_tuple fun y => ?_
  simp only [Sb.mem_tile, tuple_mem_push]
  constructor
  · intro h
    choose x hx g using h
    refine ⟨fun k => x (e k).1 (e k).2, fun j => by simpa using hx j, fun k => ?_⟩
    simpa using g (e k).1 (e k).2
  · rintro ⟨x,hx,g⟩ j
    exact ⟨_,hx j,fun i => g _⟩

omit [Finite I] in
private theorem has_sum {x : I → El X} {y : I → El Y} (h : ∀ i, q.has (x i) (y i))
    (s : Finset I) : q.has (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q.has_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact q.has_add (h i) ih

section

variable [QLinear C]

private theorem has_rat {x y} (h : q.has x y) (a : ℚ) : q.has (a • x) (a • y) := by
  simpa using (q.mem_rel).mp (q.rel.qsmul_mem a (show bip.pair x y ∈ q.rel from h))

private theorem push_onCut_le (g : MatIso I J) (V : Sb (copies I X)) :
    (q.copiesSq J).push (g.onCut V) ≤ g.onCut ((q.copiesSq I).push V) := by
  let := Fintype.ofFinite J
  intro y
  rw [← tuple_eta y, tuple_mem_push, MatIso.mem_onCut, tuple_mem_push]
  rintro ⟨x,hx,h⟩
  exact ⟨_,(g.mem_onCut ..).mp hx, fun i => q.has_sum (fun j => q.has_rat (h j) _) _⟩

theorem onCut_push (g : MatIso I J) (V : Sb (copies I X)) :
    g.onCut ((q.copiesSq I).push V) = (q.copiesSq J).push (g.onCut V) := by
  refine le_antisymm ?_ (q.push_onCut_le g V)
  have m : Monotone (g.onCut (E := Y)) := (g.iso Y).sub.monotone
  simpa [← MatIso.trans_onCut] using m (q.push_onCut_le g.symm (g.onCut V))

end

variable [Measured C] [LengthComplete C]

theorem pushScore_addConst (F : Score (Sb X)) (t) :
    q.pushScore (F.addConst t) = (q.pushScore F).addConst t := by
  ext; simp

variable (F : Score (Sb (copies I X)))

theorem pushScore_flag (p : ArrayLens I J) :
    (q.copiesSq J).pushScore (p.flag F) = p.flag ((q.copiesSq I).pushScore F) := by
  refine Score.ext (funext fun t => ?_)
  simp [ArrayLens.flag, tile_push]

theorem pushScore_act [QLinear C] (g : MatIso I J) :
    (q.copiesSq J).pushScore (g.act F) = g.act ((q.copiesSq I).pushScore F) := by
  refine Score.ext (funext fun t => ?_)
  simp [onCut_push]

end OAI.NumberTheory.Langlands.Sq
