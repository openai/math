module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.LensNull
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Invariance at an edge

Add a pure null wave to one edge pair. At fixed effective widths, the
volume doesn't decrease; and if all profiles are pure, it's unchanged.
This follows by decomposing Sec as the section to a lens-shaped query,
then applying the local null addition theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx Arith
open scoped Analysis.Langlands.Frobenius
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}

def AllEdges (S : Finset ι) (P : ι → ι → LProfile G) (W : LProfile G → Prop) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, W (P i j)

omit [Arith.Ambient R] in
lemma rational_insert {x y : Ctx R.Bundle} (e : x.Emb y)
    {X : x.space.Cut} (hX : x.space.Rational X) :
    y.space.Rational (e.insertA (fun B => B) X) := by
  induction e using Emb.inrInduction with
  | iso e =>
    obtain ⟨f,hf⟩ := e.cohGen_integral (fun B => B)
    rw [Emb.insertA_iso, ← hf]
    exact hX.push _ _
  | inr x y =>
    rw [Emb.insertA_inr, ← Sb.top_tensor]
    exact x.space.rational_top.tensor hX
  | trans e f ih ik =>
    rw [Emb.insertA_trans]
    exact ik (ih hX)

omit [Arith.Ambient R] in
lemma rational_finset_inf {B : R.Bundle} {X : ι → B.Cut}
    (h : ∀ i ∈ S, B.Rational (X i)) : B.Rational (S.inf X) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.inf_empty] using B.rational_top
  | insert i S _ ih =>
    rw [Finset.inf_insert]
    exact (h i (by simp)).inf (ih fun i hi => h i (by simp [hi]))

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable {x : Ctx R.Bundle} {s : ι → t.Seat x}

lemma rational_test (s : t.Seat x) {F : LProfile G} (hf : W F) :
    x.space.Rational (t.test s F) := by
  cases s with
  | blank => exact x.space.rational_top
  | @put u hu e =>
    refine rational_insert e ?_
    rcases lt_or_ge F.mass u with (hlt|hle)
    · exact h.rational_kernel hf hlt
    · rw [t.kernel_bot h.ranks hu F hle]
      exact (t.k.T u).rational_bot

lemma rational_tests {A : ι → LProfile G} (hw : ∀ i ∈ S, W (A i)) :
    x.space.Rational (t.tests S s A) :=
  rational_finset_inf fun i hi => h.rational_test _ (hw i hi)

section
variable [DecidableEq ι] {i j : ι}

lemma query_snoc (hx : x.Neutral) (hj : j ∉ S) {u : ℝ} (hu : 0 ≤ u)
    (hP : SymEdges (insert j S) P) (A : ι → LProfile G) :
    t.query (insert j S) (t.snoc s j hu) P A =
      t.lens (t.query S s P (P j)) (t.tests S s A) u (A j) := by
  rw [query, h.sec_snoc hx hj hu hP, tests_snoc hj hu, lens, Sb.tensor_eq_inf]
  rw [inf_comm ((tLeft _).sub _)]

lemma rank_double (hi : i ∉ insert j S) (hj : j ∉ S)
    (hs : t.Whole S s w) (hw : 0 ≤ w j)
    (hP : SymEdges (insert i (insert j S)) P) :
    t.rank (insert i (insert j S)) w P =
      (x.pair (t.leaf (w j))).space.degree.capacity
        (t.lens (t.query S s P (P j)) (t.tests S s (P i)) (w j) (P i j)) (w i) /
        t.k.mult ^ (insert j S).card := by
  rw [h.rank_insert hi (hs.snoc hj hw) hP,
    h.query_snoc (h.neutral_whole hs) hj hw hP.of_insert]

variable [ChargeTensorAPI]

private lemma single_core (hi : i ∉ insert j S) (hj : j ∉ S)
    (hk : ∀ l ∈ insert i (insert j S), 0 < k l)
    (hP : SymEdges (insert i (insert j S)) P)
    (hQ : SymEdges (insert i (insert j S)) Q)
    (he : ∀ l ∈ insert i (insert j S), ∀ r ∈ S, Q l r = P l r)
    {F : LProfile G} (hf : W F) (hf₀ : F.coord p = 0)
    (hij : Q i j = P i j + F) :
    t.vol (insert i (insert j S)) k P ≤ t.vol (insert i (insert j S)) k Q ∧
    (AllEdges (insert i (insert j S)) P W →
      t.vol (insert i (insert j S)) k P = t.vol (insert i (insert j S)) k Q) := by
  let T := insert i (insert j S)
  let w := k + cost T P
  let v := k + cost T Q
  have sub : S ⊆ T := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have mi : i ∈ T := Finset.mem_insert_self ..
  have mj : j ∈ T := by simp [T]
  have ce (l) (hl : l ∈ T) : cost S Q l = cost S P l :=
    Finset.sum_congr rfl fun r hr => congrArg _ (he l hl r hr)
  have same (l) (hl : l ∈ S) : v l = w l := by
    dsimp only [v,w,T,Pi.add_apply]
    rw [cost_insert hi hQ _ (sub hl), cost_insert hi hP _ (sub hl),
      cost_insert hj hQ.of_insert l (by simp [hl]), cost_insert hj hP.of_insert l (by simp [hl]),
      ce l (sub hl), he _ mi _ hl, he _ mj _ hl]

  have ci : v i = w i + F.moment := by
    dsimp only [v,w,T,Pi.add_apply,cost]
    rw [Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_insert hi, Finset.sum_insert hj,
      hQ.diag i mi, hP.diag i mi, hij, LProfile.moment_add]
    unfold cost at ce
    rw [ce i mi]
    ring
  have cj : v j - F.mass = w j := by
    dsimp only [v,w,T,Pi.add_apply]
    rw [cost_insert hi hQ _ mj, cost_insert hi hP _ mj,
      cost_insert hj hQ.of_insert j (by simp), cost_insert hj hP.of_insert j (by simp),
      ce j mj, hQ.diag j mj,hP.diag j mj,hij,LProfile.mass_add]
    ring
  have hlt : (P i j).mass < w j := by
    dsimp only [w,T,Pi.add_apply]
    rw [cost_insert hi hP _ mj]
    linarith [hk j mj, (cost_nonneg : 0 ≤ cost (insert j S) P j)]
  have hw (l) (hl : l ∈ T) : 0 ≤ w l := add_nonneg (hk l hl).le cost_nonneg
  obtain ⟨x,g,hg⟩ := t.exists_whole (fun l hl => hw l (sub hl))
  rw [vol, vol,h.rank_double hi hj hg (hw j mj) hP,
    h.rank_double hi hj (hg.congr same) (add_nonneg (hk j mj).le cost_nonneg) hQ]

  rw [query_congr (p := g) (P := Q) (fun _ _ => rfl) (fun _ hl => he _ (sub hl)) (he _ mj),
    tests_congr (p := g) (fun _ _ => rfl) (he _ mi),hij,ci]
  have hx := h.neutral_whole hg
  have ha : t.s.Core x.space (t.query S g P (P j)) := h.core_query hx
  have hb : t.s.Core x.space (t.tests S g (P i)) := h.core_tests hx
  obtain ⟨hle,heq⟩ := h.lens_add_null hx ha hb hf hf₀ hlt cj (hw i mi)
  exact ⟨div_le_div_of_nonneg_right hle (pow_nonneg h.mult_pos.le _),
    fun hW => congrArg (· / _) (heq (hW i mi j mj)
      (h.rational_tests fun _ hl => hW i mi _ (sub hl)))⟩

private lemma single (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hk : ∀ l ∈ S, 0 < k l) (hP : SymEdges S P) (hQ : SymEdges S Q)
    (he : ∀ l ∈ S, ∀ r ∈ S, r ≠ i → r ≠ j → Q l r = P l r)
    {F : LProfile G} (hf : W F) (hf₀ : F.coord p = 0) (hij : Q i j = P i j + F) :
    t.vol S k P ≤ t.vol S k Q ∧
    (AllEdges S P W → t.vol S k P = t.vol S k Q) := by
  obtain ⟨U,hi',rfl⟩ : ∃ U, i ∉ U ∧ S = insert i U :=
    ⟨_,Finset.notMem_erase _ _,(Finset.insert_erase hi).symm⟩
  obtain ⟨T,hj',rfl⟩ : ∃ T, j ∉ T ∧ U = insert j T :=
    ⟨_,Finset.notMem_erase _ _,(Finset.insert_erase
      ((Finset.mem_insert.mp hj).resolve_left hne.symm)).symm⟩
  refine h.single_core hi' hj' hk hP hQ ?_ hf hf₀ hij
  exact fun l hl r hr => he _ hl _ (by simp [hr])
    (ne_of_mem_of_not_mem (Finset.mem_insert_of_mem hr) hi')
    (ne_of_mem_of_not_mem hr hj')

end

variable [ChargeTensorAPI]

theorem add_null (k : ι → ℝ) (hP : SymEdges S P) (hQ : SymEdges S Q)
    (he : ∀ i ∈ S, ∀ j ∈ S, ∃ F, W F ∧ F.coord p = 0 ∧ Q i j = P i j + F) :
    t.vol S k P ≤ t.vol S k Q ∧
    (AllEdges S P W → t.vol S k P = t.vol S k Q) := by
  classical
  by_cases hk : ∀ l ∈ S, 0 < k l
  swap
  · push Not at hk
    obtain ⟨l,hl,hk⟩ := hk
    rw [h.vol_eq_zero hP hl hk, h.vol_eq_zero hQ hl hk]
    exact ⟨le_rfl,fun _ => rfl⟩
  let L (C : Finset (ι × ι)) (i j : ι) :=
    if (i,j) ∈ C ∨ (j,i) ∈ C then Q i j else P i j
  have hs C : SymEdges S (L C) := by
    constructor
    · intro i hi j hj
      dsimp [L]
      simp only [or_comm]
      split
      · exact hQ.rev _ hi _ hj
      · exact hP.rev _ hi _ hj
    · intro i hi
      simp [L,hQ.diag _ hi,hP.diag _ hi]
  have hw C (hp : AllEdges S P W) : AllEdges S (L C) W := by
    intro i hi j hj
    obtain ⟨F,hf,_,heq⟩ := he i hi j hj
    dsimp [L]; rw [heq]; split
    · exact h.add (hp i hi j hj) hf
    · exact hp i hi j hj
  have last : t.vol S k (L S.offDiag) = t.vol S k Q := by
    refine vol_congr (fun _ _ => rfl) ?_
    intro i hi j hj
    by_cases hije : i = j
    · subst j; rw [(hs _).diag i hi,hQ.diag i hi]
    · simp [L,hi,hj,hije]
  rw [← last]
  generalize hc : S.offDiag = C
  replace hc : C ⊆ S.offDiag := by rw [← hc]

  induction C using Finset.induction with
  | empty => simp [L]
  | insert e C _ ih =>
    rcases e with ⟨i,j⟩
    obtain ⟨h₁,h₂⟩ := ih ((Finset.subset_insert ..).trans hc)
    obtain ⟨hi,hj,hne⟩ := Finset.mem_offDiag.mp (hc (Finset.mem_insert_self ..))
    let D := insert (i,j) C
    have same (l) (_ : l ∈ S) (r) (_ : r ∈ S) (hri : r ≠ i) (hrj : r ≠ j) :
        L D l r = L C l r := by simp [D,L,hri,hrj]
    have : ∃ F, W F ∧ F.coord p = 0 ∧ L D i j = L C i j + F := by
      rw [show L D i j = Q i j by simp [L,D]]
      dsimp [L]; split
      · exact ⟨0,h.zero,by simp,by simp⟩
      · exact he i hi j hj
    obtain ⟨F,hf,hf₀,hij⟩ := this
    obtain ⟨h₃,h₄⟩ := h.single hi hj hne hk (hs C) (hs D) same hf hf₀ hij
    exact ⟨h₁.trans h₃,fun hp => (h₂ hp).trans (h₄ (hw _ hp))⟩

end Model

section
omit [T2Space G] [SecondCountableTopology G]

lemma choose_edges (M : ι → ι → LProfile G → Prop) (h₀ : ∀ i ∈ S, M i i 0)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ F, M i j F ∧ M j i F.rev) :
    ∃ P, SymEdges S P ∧ ∀ i ∈ S, ∀ j ∈ S, M i j (P i j) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hh (i j) : ∃ F, i ∈ S → j ∈ S → i ≠ j → M i j F ∧ M j i F.rev := by
    by_cases hc : i ∈ S ∧ j ∈ S ∧ i ≠ j
    · obtain ⟨F,hF⟩ := h _ hc.1 _ hc.2.1 hc.2.2
      exact ⟨F,fun _ _ _ => hF⟩
    · exact ⟨0,fun hi hj he => (hc ⟨hi,hj,he⟩).elim⟩
  choose F hF using hh
  refine ⟨fun i j => if i < j then F i j else if j < i then (F j i).rev else 0,
    ⟨?_,by simp⟩,?_⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with (hlt|rfl|hlt)
    · simp [hlt,hlt.not_gt]
    · simp
    · simp [hlt,hlt.not_gt]
  · intro i hi j hj
    dsimp only
    split
    · next hlt => exact (hF _ _ hi hj hlt.ne).1
    · split
      · next hlt => exact (hF _ _ hj hi hlt.ne).2
      · next a b =>
          obtain rfl : i = j := le_antisymm (not_lt.mp b) (not_lt.mp a)
          exact h₀ _ hi

lemma SymEdges.add (hP : SymEdges S P) (hQ : SymEdges S Q) :
    SymEdges S (P + Q) where
  rev i hi j hj := by simp [LProfile.rev_add,hP.rev i hi j hj,hQ.rev i hi j hj]
  diag i hi := by simp [hP.diag i hi,hQ.diag i hi]

end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable [ChargeTensorAPI]

/-- On pure waves and at fixed effective widths, V depends only on wave coordinates. -/
theorem vol_invariant (k : ι → ℝ)
    (hP : SymEdges S P) (hQ : SymEdges S Q)
    (wp : AllEdges S P W) (wq : AllEdges S Q W)
    (he : ∀ i ∈ S, ∀ j ∈ S, (P i j).coord p = (Q i j).coord p) :
    t.vol S k P = t.vol S k Q := by
  obtain ⟨N,hN,n⟩ := choose_edges (S := S)
    (fun i j F => W F ∧ F.coord p = -(P i j).coord p)
    (fun i hi => ⟨h.zero,by simp [hP.diag i hi]⟩)
    (fun i hi j hj _ => by
      obtain ⟨F,hF,eq⟩ := h.onto (p.alg.neg_mem ((P i j).coord_mem p))
      exact ⟨F,⟨hF,eq⟩,h.rev hF,
        by rw [LProfile.coord_rev,eq,star_neg,← LProfile.coord_rev,hP.rev _ hi _ hj]⟩)

  have sym := hP.add (hQ.add hN)
  refine ((h.add_null k hP sym ?_).2 wp).trans ((h.add_null k hQ sym ?_).2 wq).symm
  · intro i hi j hj
    exact ⟨Q i j + N i j, h.add (wq _ hi _ hj) (n _ hi _ hj).1,
      by rw [LProfile.coord_add,(n _ hi _ hj).2,he _ hi _ hj,add_neg_cancel],rfl⟩
  · intro i hi j hj
    exact ⟨P i j + N i j, h.add (wp _ hi _ hj) (n _ hi _ hj).1,
      by rw [LProfile.coord_add,(n _ hi _ hj).2,add_neg_cancel], add_left_comm ..⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
