module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Ask

/-!
# Infinitesimal rotations: growing an infinite tree

Allocate finitely many market rules at a time from `CanAsk`; use
`Markets`, then compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}
variable {S : UDual G → Prop} {d : UDual G → ℝ} {X : UDual G}

private lemma indexing {X : Type} (t : Finset X) (len : X → ℕ) :
    ∃ (n : ℕ) (ref : Fin n) (c : X → Fin n),
      InjOn c t ∧ (∀ x ∈ t, ref < c x) ∧
      ∀ y ∈ t, ∀ x, len x < len y → c x < c y := by
  classical
  let e := Fintype.equivFin t
  let : LinearOrder (↥t) := LinearOrder.lift' (fun x : t => toLex (len x,e x))
    (fun _ _ h => e.injective (congrArg (fun z => (ofLex z).2) h))
  let f := (Fintype.orderIsoFinOfCardEq t rfl).symm
  let c x := if h : x ∈ t then (f ⟨x,h⟩).succ else 0
  refine ⟨_,0,c,fun x hx y hy h => ?_, ?_, ?_⟩
  · rw [show c x = (f ⟨x,hx⟩).succ from dite_eq_left hx,
        show c y = (f ⟨y,hy⟩).succ from dite_eq_left hy] at h
    exact congrArg Subtype.val (f.injective (Fin.succ_injective _ h))
  · intro x hx; simp [c,hx]
  · intro y hy x l
    unfold c
    rw [dite_eq_left hy]
    split
    · exact Fin.succ_lt_succ_iff.mpr (f.strictMono (Prod.Lex.left _ _ l))
    · simp

variable {η : Key S → ℝ} {h ε : ℝ}

private def flat (K : Kernel D G) (i : Fin n) (h : ℝ) (hh : |h| < 1/2) : Rule K i where
  ask s _ := 1 + h * s
  allowed := .affine _ _
  center := by simp
  safe s hs _ _ _ := by
    have b : |h*s| < 1/2 :=
      (abs_mul ..).trans_lt ((mul_le_of_le_one_right (abs_nonneg _) hs).trans_lt hh)
    constructor <;> linarith [(abs_lt.mp b).1,(abs_lt.mp b).2]

private theorem allocate (ha : CanAsk K d η) (hh : h ∈ Ioo 0 (1/2))
    (he : 0 < ε) (t : Finset (Node S)) :
    ∃ (n : ℕ) (ref : Fin n) (c : Node S → Fin n) (r : ∀ i : Fin n, Rule K i),
      ∀ g, Consistent r ref g →
        g ref = unit ∧ |dev (g (c []))| = h ∧
        ∀ j k, k::j ∈ t → |dev (g (c (k::j))) - child d η k (g (c j))| ≤ ε := by
  classical
  let v := insert [] t
  obtain ⟨n,ref,c,inj,pos,lt⟩ := indexing v List.length
  have z : [] ∈ v := Finset.mem_insert_self ..
  have add j k (e : k::j ∈ t) : k::j ∈ v := Finset.mem_insert_of_mem e
  have ex (i : Fin n) : ∃ R : Rule K i,
      (ref = i → ∀ s b, R.ask s b = 1) ∧
      (c [] = i → ∀ s b, R.ask s b = 1 + h*s) ∧
      (∀ j k, k::j ∈ t → c (k::j) = i → ∀ s g, g ref = unit →
        |1 - R.ask s (screen K g) - child d η k (g (c j))| ≤ ε) := by
    by_cases p : ∃ j k, k::j ∈ t ∧ c (k::j) = i
    · obtain ⟨j,k,e,rfl⟩ := p
      have m := add j k e
      obtain ⟨R,hR⟩ := ha he _ _ ref (lt _ m j (by simp)) (pos _ m) k
      refine ⟨R,fun h => ((pos _ m).ne h).elim,
        fun h => (by cases inj z m h), ?_⟩
      intro j' k' e' eq
      cases inj (add _ _ e') m eq
      exact hR
    by_cases q : c [] = i
    · subst i
      exact ⟨flat K _ h ((abs_of_pos hh.1).trans_lt hh.2),
        fun h => ((pos _ z).ne h).elim, fun _ _ _ => rfl,
        fun j k e eq => (p ⟨j,k,e,eq⟩).elim⟩
    exact ⟨flat K _ 0 (by norm_num), fun _ _ _ => by simp [flat],
      fun h => (q h).elim, fun j k e eq => (p ⟨j,k,e,eq⟩).elim⟩
  choose r ref' seed step using ex
  refine ⟨n,ref,c,r,?_⟩
  rintro g ⟨u,s,hs,rule⟩
  have e : g ref = unit := Prod.ext
    (Subtype.ext ((rule ref).trans (ref' ref rfl _ _))) u
  refine ⟨e, ?_, fun j k hk => ?_⟩
  · rw [dev,rule,seed _ rfl,show 1 - (1 + h*s) = -(h*s) by ring,
      abs_neg,abs_mul,hs,mul_one,abs_of_pos hh.1]
  · rw [dev,rule]
    exact step _ j k hk rfl s g e

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem grow (hm : Markets K) (hl : Lenses K S d) : Tree S d := by
  classical
  obtain ⟨η,pos,ask⟩ := hl.ask
  refine ⟨η,pos, fun h hh => ?_⟩
  let root (x : Sample S) := |(|dev (x [])|) - h|
  let gap i k (x : Sample S) := |dev (x (k::i)) - child d η k (x i)|
  have cr : Continuous root := by unfold root; fun_prop
  have cg i k : Continuous (gap i k) := by unfold gap; fun_prop
  let I := Finset (Node S) × {ε : ℝ // 0 < ε}
  let ok (b : I) (m : Mean (Sample S)) :=
    m.expect root = 0 ∧
    (∀ i k, k::i ∈ b.1 → m.expect (gap i k) ≤ b.2) ∧
    (∀ X, S X → ∀ i j, m.cen (fun x => cross d X (x i) (x j)) = 0)
  have closed b : IsClosed {m | ok b m} := by
    simp only [ok,ofPred_and,ofPred_forall]
    exact (isClosed_eq (Mean.continuous_expect _) continuous_const).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (Mean.continuous_expect _) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (Mean.continuous_cen _) continuous_const)
  have ex b : ∃ m, ok b m := by
    obtain ⟨n,ref,c,r,alloc⟩ := allocate ask hh b.2.prop b.1
    obtain ⟨m,hM⟩ := hm r ref
    have s g hg := alloc g (hM.obey g hg)
    let π (g : Gauges G n) : Sample S := g ∘ c
    have cp : Continuous π := continuous_pi fun i => continuous_apply _
    refine ⟨m.map π cp, ?_,fun i k e => ?_,fun X hX i j => ?_⟩
    · rw [Mean.expect_map _ _ _ cr, ← m.expect_const 0]
      exact m.congr_support (cr.comp cp) continuous_const (fun g hg =>
        abs_eq_zero.mpr (sub_eq_zero.mpr (s g hg).2.1))
    · rw [Mean.expect_map _ _ _ (cg i k)]
      exact (m.mono_support ((cg i k).comp cp) continuous_const
        (fun g hg => (s g hg).2.2 i k e)).trans_eq (m.expect_const _)
    · rw [Mean.cen_map]
      · exact hM.ortho (hl X hX).some (fun g hg => (s g hg).1) (c i) (c j)
      · fun_prop
  have dir a b : ∃ j, ∀ m, ok j m → ok a m ∧ ok b m := by
    let j : I := (a.1 ∪ b.1,
      ⟨min a.2.val b.2.val,lt_min a.2.prop b.2.prop⟩)
    refine ⟨j, ?_⟩
    rintro m ⟨r,g,c⟩
    exact ⟨⟨r, fun i k e => (g i k (Finset.mem_union_left _ e)).trans (min_le_left ..), c⟩,
      ⟨r, fun i k e => (g i k (Finset.mem_union_right _ e)).trans (min_le_right ..), c⟩⟩
  let z : I := (∅,⟨1,zero_lt_one⟩)
  have : Nonempty I := ⟨z⟩
  obtain ⟨m,good⟩ := Mean.simultaneous ok closed ex dir
  refine ⟨m, fun x hx => sub_eq_zero.mp (abs_eq_zero.mp
    (hx root cr (fun _ => abs_nonneg _) (good z).1)), ?_, (good z).2.2⟩
  intro i k x hx
  have e : m.expect (gap i k) = 0 := by
    refine le_antisymm ?_ (m.nonneg (cg i k) (fun _ => abs_nonneg _))
    exact le_of_forall_gt_imp_ge_of_dense (fun ε he =>
      (good ({k::i},⟨ε,he⟩)).2.1 i k (Finset.mem_singleton_self _))
  exact sub_eq_zero.mp (abs_eq_zero.mp (hx _ (cg i k) (fun _ => abs_nonneg _) e))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
