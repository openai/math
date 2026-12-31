module

public import OAI.NumberTheory.Langlands.MatricesCast
public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Mill
import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Board.Initial
import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Board.Leaf
import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Raft.Order
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Inducting the generator bound along the pair-space board

Over a base with duality, we count homogeneous Chow generators, adding
over the echelon-cell stratification. Passing to a cell lets us shorten
a word at the cost of extending the base by a vector bundle (and harmless
perfection). Branches precisely indexed by step indices; count one at a
leaf with coincident endpoints and zero otherwise.
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open AG

noncomputable section
open Space Fix Comb

/-! ## Matching counts -/
section
open Step Classical

variable {n : ℕ} {E : Type}
  (D F : E → Fin n → ℤ) (u v : List (Step n E)) (s : Step n E)

def count : ℕ :=
  ∑ a : Idxs u, ∑ b : Idxs v, if D + a.wt = F + b.wt then (1 : ℕ) else 0

lemma count_initial : count 0 0 u v = Fintype.card (Matches u v) := by
  unfold count
  simp only [zero_add]
  unfold Matches
  erw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

lemma count_comm : count D F u v = count F D v u := by
  unfold count
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl

lemma count_nil : count D F [] [] = if D = F then 1 else 0 := by
  simp [count, Idxs.wt]

def addHead : s.Idx × Idxs u ≃ Idxs (s :: u) :=
  Fin.consEquiv (fun j => ((s :: u).get j).Idx)

lemma next_depth (i : s.Idx) (a : Idxs u) (j : ℕ) (hj : j ≤ u.length) :
    (addHead u s (i, a)).depth (j+1) = s.delta i.1 + a.depth j := by
  induction j with
  | zero =>
    rw [Idxs.depth_succ _ _ (by simp), Idxs.depth_zero, zero_add,
      Idxs.depth_zero, add_zero (s.delta _)]
    rfl
  | succ j ih =>
    rw [Idxs.depth_succ _ _ (by simpa using hj), ih (by omega),
      Idxs.depth_succ _ _ hj, add_assoc]
    rfl

lemma add_wt (i : s.Idx) (a : Idxs u) :
    (addHead u s (i, a)).wt = s.delta i.1 + a.wt :=
  next_depth u s i a u.length le_rfl

lemma count_cons :
    count D F (s :: u) v = ∑ i : s.Idx, count (updated D s i) F u v := by
  unfold count
  rw [← (addHead u s).sum_comp, Fintype.sum_prod_type]
  simp only [add_wt, updated, add_assoc]
end

/-! ## Board induction -/

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] [BM (Space k)] [Biv (Space k)]

/-- Induction hypothesis, letting both the base and board vary.
`S` (later, the split test with duality) is the fixed coefficient base. -/
def Scores (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (S : Space k) (u v : List (Step n E)) : Prop :=
  ∀ {X Y : Space k} [PerfectLocal p X] [PerfectLocal p Y] [Good X] [Good Y] (_ : IsAffine X)
    {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {f : Y ⟶ X} (_ : Board a D F u v f)
    {g : X ⟶ S} {d : ℤ},
      Flourishes g d d 1 →
      Flourishes (f ≫ g) d (d + wordDim u + wordDim v) (count D F u v)

variable (m : Mill p k) {S : Space k} {u v : List (Step n E)}

omit [Finite E] in
lemma flip (ih : Scores p S u v) : Scores p S v u := by
  intro X Y _ _ _ _ aff a D F f b g d h
  rw [add_right_comm, count_comm]
  exact ih aff b.swap h

include m

omit [Finite E] in
lemma nil : Scores p S ([] : List (Step n E)) [] := by
  intro X Y _ _ _ _ aff a D F f b g d h
  rw [count_nil]
  by_cases w : D = F
  · subst F
    simpa using (m.invariant b.clear).mpr h
  · rw [ite_eq_right w]
    exact m.empty _ (b.barren w)

open Raft

lemma cons (s : Step n E) (ih : Scores p S u v) : Scores p S (s :: u) v := by
  intro X Y _ _ _ _ aff a D F f b g d h
  classical
  obtain ⟨q, qb, qo⟩ := Board.float (u := u) b
  -- First-hit cells for the leading step; sum their counts.
  let := linearOrderOfSTO (before D F s)
  rw [count_cons]
  refine m.stratify (window q) (stratum F q) (window_open q) (window_cover q) (mem F q) ?_
  intro i _
  -- After perfect equivalence, the cell gives board b' over a bundle deck.
  obtain ⟨Z, t, e, _, _⟩ := m.model (locus (stratum F q i))
  obtain ⟨l, fac, ⟨b'⟩⟩ := branch (u := u) b q qb qo aff t e
  have rk : (velvet a D F s i).HasRank (span D F s i) := Splitting.velvet_rank ..
  have aff' : IsAffine (deck a D F s i) := affine aff
  have := aff'.scheme
  obtain ⟨_, grow⟩ := m.bundle rk h
  -- Deck inherits a single generator (shifted); apply IH.
  change Flourishes (tide a D F s i ≫ g) _ _ 1 at grow
  apply (m.invariant e).mp
  rw [← Category.assoc _ f, ← Category.assoc, ← fac, Category.assoc]
  apply (ih aff' b' grow).weaken
  · omega
  · have := span_le D F s i
    rw [wordDim_cons]
    omega

theorem allScores : Scores p S u v := by
  induction u with
  | nil =>
    apply flip
    induction v with
    | nil => exact nil m
    | cons s v ih => exact cons m s ih
  | cons s u ih => exact cons m s ih

end

/-! ## Returning to relative operations -/
section
variable {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C] [BM C] [Biv C]
  {X T : C} [Good X] [Good T]

lemma Flourishes.generates {I : Type} [Fintype I] {f : X ⟶ T} {x : CH T} {d b : ℤ}
    (h : Duality x d) (hf : Flourishes f d (d + b) (Fintype.card I)) :
    Op.Generates b I f := by
  obtain ⟨J, _, size, g, m, gm, bounds, gen⟩ := hf
  let e : I ≃ J := Fintype.equivOfCardEq size.symm
  let F := Op.fromClass x f
  refine ⟨fun i => F (g (e i)), fun i => d - m (e i),
    fun i => h.fromClass_degree _ (gm _), ?_, ?_⟩
  · intro i
    dsimp
    obtain ⟨_, _⟩ := bounds (e i)
    exact ⟨by omega, by omega⟩
  intro a n ha
  obtain ⟨c, hc, he⟩ := gen _ _ (ha.eval h.degree)
  refine ⟨c ∘ e, fun i => ?_, h.ext ?_⟩
  · dsimp
    rw [show n - (d - m (e i)) = m (e i) - (d - n) by omega]
    exact hc _
  change Op.onClass x _ _ = _
  rw [map_sum, ← he, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Op.scale _ _).eval x = _
  rw [Op.scale_def, Op.thenAs_eval _ _ _ (.of_good _)]
  have ecap := A.act_cap (F (g (e i))) (.id_horiz f) (𝟙 T) (c (e i)) x
  rw [Category.comp_id] at ecap
  refine ecap.trans ?_
  exact congrArg (A.cap f _) (h.fromClass_eval ..)

end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}

def Board.replace {Z Y X : Space k} {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ}
    {u v : List (Step n E)} {f : Y ⟶ X} (b : Board a D F u v f)
    {t : Z ⟶ Y} (e : PerfectEquiv p t) :
    Board a D F u v (t ≫ f) where
  c z := b.c (t.app z)
  d z := b.d (t.app z)
  cmap φ z := by rw [t.naturality, b.cmap]
  dmap φ z := by rw [t.naturality, b.dmap]
  csrc z := b.csrc _
  dsrc z := b.dsrc _
  tgt z := b.tgt _
  inj i j k := (e _).injective (b.inj i j k)
  surj x l r i j k := by
    obtain ⟨y, hy⟩ := b.surj x l r i j k
    obtain ⟨z, rfl⟩ := (e _).surjective y
    exact ⟨z, hy⟩

variable [Finite E] [BM (Space k)] [Biv (Space k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]

/-- The generating-set bound, at split torus tests with duality. -/
public theorem payout (m : Mill p k) : CellCount p k n E where
  generates {A} _ _ {x d} h {u v t Y f g} s := by
    have := (((pair.fst_proper p k u v).comp (chain.src_proper p k _)).base s).rep.source
    obtain ⟨b⟩ := Board.initial s
    obtain ⟨Z, t', e, _, _⟩ := m.model Y
    apply Flourishes.generates h
    apply (m.invariant e).mp
    simpa only [Category.comp_id, add_assoc, count_initial] using
      allScores m ⟨A, ⟨Iso.refl _⟩⟩ (b.replace e) (Flourishes.one h)

end
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
