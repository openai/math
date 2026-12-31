module
public import OAI.NumberTheory.Langlands.Plaques.Cirrus.Patch

/-!
# Countable-bill descent

A cylinder is a finite observation of a pattern. Countably many
charges suffice per template because there are only countably many
different such observations, once probes and templates are fixed.
Covering every cylinder where a finite selection of charges would
be compulsory (patch lemma) gives a consistent upgraded pattern
by compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Filter Set Topology MulOpposite LatticeModifications

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P Q : Plaques J D}

namespace Cirrus

lemma on_stone {s} (hs : s ∈ P.large) {t : Set P.Stone}
    (ht : IsClosed t) (e : s ⊆ P.diagram ⁻¹' t) :
    P.extend s ⊆ t := by
  intro x
  exact P.denseRange_diagram.induction_on x
    (by
      simp only [imp_iff_not_or]
      exact (P.clopen_extend hs).isOpen.isClosed_compl.union ht)
    (fun _ h => e ((Set.ext_iff.mp (P.diagram_preimage_extend hs) _).mp h))

lemma reissue (h : P.Overcast Q) (r : PlaqueRoot Q) (B : ℕ → Set D)
    (m : ∀ n, B n ∈ P.large) (k : ∀ n, Fixed r.K (B n))
    (ε : ℝ)
    (cost : ∀ N, ∑ n ∈ Finset.range N, P.μ (B n \ r.S) ≤ ε) :
    ∃ C : ℕ → Set D,
      (∀ n, C n ∈ P.large) ∧ (∀ n, Fixed r.K (C n)) ∧
      (∀ q : Finset ℕ, ∑ n ∈ q, P.μ (C n) ≤ Q.μ r.S + ε) ∧
      (∀ (x : P.Stone) n, x ∈ P.extend (B n) → ∃ i, x ∈ P.extend (C i)) := by
  let U (n) := ⋃ i ∈ Finset.range n, B i
  let C n := B n \ U n
  have u n : U n ∈ P.large := P.alg.biUnion_mem _ (fun _ _ => m _)
  have c n : C n ∈ P.large := P.alg.sdiff_mem (m n) (u n)
  have succ n : U (n+1) = C n ∪ U n := by
    unfold C U
    rw [Finset.range_add_one, Finset.set_biUnion_insert]; simp
  refine ⟨C,c,?_,?_,?_⟩
  · intro n j hj
    simp only [C,U,preimage_sdiff,preimage_iUnion,k _ _ hj]
  · have sum N : ∑ n ∈ Finset.range N, P.μ (C n) = P.μ (U N) := by
      induction N with
      | zero => simp [U,charge_empty]
      | succ n ih =>
        rw [succ, P.add (c n) (u n) disjoint_sdiff_self_right.symm, Finset.sum_range_succ, ih, add_comm]
    intro q
    let N := q.sup id + 1
    have qr : q ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    refine (Finset.sum_le_sum_of_subset_of_nonneg qr (fun i _ _ => P.nonneg (c i))).trans ?_
    rw [sum, ← h.mass]
    have m' n (_ : n ∈ Finset.range N) := Q.alg.sdiff_mem (h.large (m n)) r.large
    have m'' := Q.alg.biUnion_mem _ m'
    refine (charge_mono Q (h.large (u N)) (Q.alg.union_mem r.large m'') ?_).trans ?_
    · intro d hd
      by_cases hr : d ∈ r.S
      · exact Or.inl hr
      obtain ⟨i,hi,hb⟩ := mem_iUnion₂.mp hd
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hb,hr⟩)
    · refine (charge_union Q r.large m'').trans (add_le_add le_rfl
        ((charge_biUnion Q _ m').trans ?_))
      simpa only [h.mass] using cost N
  · have uc n : U n = ⋃ i ∈ Finset.range n, C i := by
      induction n with
      | zero => simp [U]
      | succ n ih => rw [succ, Finset.range_add_one, Finset.set_biUnion_insert, ih]
    intro x n hx
    have sub : B n ⊆ U (n+1) :=
      subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [uc] at sub
    have st : P.extend (B n) ⊆ ⋃ i ∈ Finset.range (n+1), P.extend (C i) := by
      apply on_stone (m n)
      · exact isClosed_biUnion_finset (fun i _ => (P.clopen_extend (c i)).isClosed)
      simpa only [preimage_iUnion, P.diagram_preimage_extend (c _)]
    obtain ⟨i,-,hi⟩ := mem_iUnion₂.mp (st hx)
    exact ⟨i,hi⟩

/-- A diminishing summable budget. -/
def postage (e : ℝ) (n : ℕ) := e / 2 ^ (n+1)

lemma postage_le {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∑ n ∈ Finset.range N, postage e n ≤ e := by
  have h : ∑ n ∈ Finset.range N, postage e n = e - e / 2 ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, postage, pow_succ, ← div_div]
      ring
  rw [h]; exact sub_le_self _ (by positivity)

lemma compact_pair {X α β : Type*} [TopologicalSpace X] [CompactSpace X]
    (V : α → Set X) (W : β → Set X) (p : α → Prop) (q : β → Prop)
    (v : ∀ i, IsClosed (V i)) (w : ∀ i, IsClosed (W i))
    (fin : ∀ s : Finset α, (∀ i ∈ s, p i) → ∀ t : Finset β, (∀ i ∈ t, q i) →
      ∃ x, (∀ i ∈ s, x ∈ V i) ∧ ∀ i ∈ t, x ∈ W i) :
    ∃ x, (∀ i, p i → x ∈ V i) ∧ ∀ i, q i → x ∈ W i := by
  classical
  let sets (a : α ⊕ β) :=
    Sum.elim (fun i => if p i then V i else univ) (fun i => if q i then W i else univ) a
  obtain ⟨x,-,h⟩ := isCompact_univ.inter_iInter_nonempty sets (by
    rintro (i|i) <;> simp only [sets, Sum.elim_inl, Sum.elim_inr] <;>
      split <;> simp [v,w]) (by
    intro u
    obtain ⟨x,hx,hx'⟩ := fin (u.toLeft.filter p) (by simp)
      (u.toRight.filter q) (by simp)
    refine ⟨x,trivial,mem_iInter₂.mpr ?_⟩
    rintro (i|i) hi <;> simp only [sets, Sum.elim_inl, Sum.elim_inr]
    · split; exact hx i (by simp_all); trivial
    · split; exact hx' i (by simp_all); trivial)
  exact ⟨x,fun i hi => by simpa [sets, hi] using mem_iInter.mp h (.inl i),
    fun i hi => by simpa [sets, hi] using mem_iInter.mp h (.inr i)⟩

variable [IsTopologicalGroup J] {L R α : Type*}

/-- Countable repairs. For countably many observations on the original
stone and countably many translated roots, pay countably many bills
to get a consistent upgrade at every point. -/
lemma cast (h : P.Overcast Q)
    [Countable α] (V : α → Set P.Stone) (v : ∀ i, IsClopen (V i))
    [Countable L] (r : L → R) (g : L → J)
    (A : R → PlaqueRoot Q) (ε : R → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ B : R → ℕ → Set D,
      (∀ i n, B i n ∈ P.large) ∧ (∀ i n, Fixed (A i).K (B i n)) ∧
      (∀ i q, ∑ n ∈ q, P.μ (B i n) ≤ Q.μ (A i).S + ε i) ∧
      ∀ x : P.Stone, ∃ y : Q.Stone, (∀ i, x ∈ V i → h.rain y ∈ V i) ∧
        ∀ l, op (g l) • y ∈ Q.extend (A (r l)).S →
          ∃ n, op (g l) • x ∈ P.extend (B (r l) n) := by
  classical
  -- Enumerate all cylinder cover tasks.
  let cell (s : Finset α) := ⋂ i ∈ s, V i
  have cl s : IsClopen (cell s) := isClopen_biInter_finset fun i _ => v i
  obtain ⟨tasks,onto⟩ := exists_surjective_nat (Finset α × Finset L)
  have pays (n : ℕ) : ∃ B : R → Set D,
      (∀ i, B i ∈ P.large ∧ Fixed (A i).K (B i) ∧
        P.μ (B i \ (A i).S) ≤ postage (ε i) n) ∧
      (P.diagram ⁻¹' cell (tasks n).1 ⊆ requests r g (tasks n).2 (fun i => (A i).S) →
        P.diagram ⁻¹' cell (tasks n).1 ⊆ requests r g (tasks n).2 B) := by
    have hp i : 0 < postage (ε i) n := by have := he i; unfold postage; positivity
    by_cases hy : P.diagram ⁻¹' cell (tasks n).1 ⊆ requests r g (tasks n).2 (fun i => (A i).S)
    · obtain ⟨B,u,t⟩ := patch r g _ h (P.diagram_preimage_mem (cl _)) A _ hp hy
      exact ⟨B,u,fun _ => t⟩
    · exact ⟨fun _ => ∅,fun i => ⟨P.alg.empty_mem, by intro; simp,
        by simp [charge_empty,(hp i).le]⟩,fun h => (hy h).elim⟩
  choose B bm bc using pays
  choose C cm ck cc chain using fun i =>
    reissue h (A i) (fun n => B n i) (fun n => (bm n i).1) (fun n => (bm n i).2.1) (ε i)
      (fun N => (Finset.sum_le_sum (fun n _ => (bm n i).2.2)).trans (postage_le (he i) N))
  refine ⟨C,cm,ck,cc,fun x => ?_⟩

  let paid l := ∃ n, op (g l) • x ∈ P.extend (C (r l) n)
  refine Exists.elim (compact_pair
    (fun i => h.rain ⁻¹' V i)
    (fun l => (op (g l) • ·) ⁻¹' (Q.extend (A (r l)).S)ᶜ)
    (fun i => x ∈ V i) (fun l => ¬ paid l)
    (fun i => (v i).isClosed.preimage h.continuous_rain)
    (fun l => (Q.clopen_extend (A _).large).compl.isClosed.preimage
      (continuous_const_smul _)) ?_)
    (fun y hy => ⟨y,hy.1,fun l m => by
      by_contra miss
      exact hy.2 l miss m⟩)
  intro s hs t ht
  have miss : ¬ (P.diagram ⁻¹' cell s ⊆ requests r g t fun i => (A i).S) := by
    intro cover
    obtain ⟨n,hn⟩ := onto (s,t)
    specialize bc n
    rw [hn] at bc
    have hcover : cell s ⊆
        ⋃ l ∈ t, (op (g l) • ·) ⁻¹' P.extend (B n (r l)) := by
      rw [← P.extend_preimage_diagram (cl s)]
      apply on_stone (P.diagram_preimage_mem (cl s))
      · exact isClosed_biUnion_finset fun l _ =>
          (P.clopen_extend (bm n _).1).isClosed.preimage (continuous_const_smul _)
      intro d hd
      obtain ⟨l,hl,m⟩ := mem_iUnion₂.mp (bc cover hd)
      refine mem_iUnion₂.mpr ⟨l,hl,?_⟩
      rw [mem_preimage, ← P.diagram_smul]
      exact (Set.ext_iff.mp (P.diagram_preimage_extend (bm n _).1) _).mpr m
    obtain ⟨l,hl,m⟩ := mem_iUnion₂.mp (hcover (mem_iInter₂.mpr hs))
    exact ht l hl (chain _ _ _ m)
  obtain ⟨d,hd,miss⟩ := Set.not_subset.mp miss
  refine ⟨Q.diagram d,(show ∀ i ∈ s, P.diagram d ∈ V i from mem_iInter₂.mp hd),?_⟩
  intro l hl
  rw [mem_preimage, ← Q.diagram_smul]
  intro h
  exact miss (mem_iUnion₂.mpr ⟨l,hl,
    (Set.ext_iff.mp (Q.diagram_preimage_extend (A _).large) _).mp h⟩)

lemma shift_mem {s : Set D} (hs : s ∈ P.large) (j j' : J)
    (e : (op (j⁻¹ * j') • ·) ⁻¹' s = s) (x : P.Stone) :
    op j' • x ∈ P.extend s ↔ op j • x ∈ P.extend s := by
  let move (g : J) := (op g • ·) ⁻¹' P.extend s
  have pre (g : J) : P.diagram ⁻¹' move g = (op g • ·) ⁻¹' s := by
    ext d
    change op g • P.diagram d ∈ P.extend s ↔ op g • d ∈ s
    rw [← P.diagram_smul]
    exact Set.ext_iff.mp (P.diagram_preimage_extend hs) _
  have cl (g : J) : IsClopen (move g) :=
    (P.clopen_extend hs).preimage (continuous_const_smul _)
  have m : move j' = move j := by
    rw [← P.extend_preimage_diagram (cl j'), ← P.extend_preimage_diagram (cl j), pre, pre]
    congr 1
    ext d
    have h := Set.ext_iff.mp e (op j • d)
    rw [mem_preimage, ← mul_smul, ← op_mul, mul_inv_cancel_left] at h
    exact h
  exact Set.ext_iff.mp m x
end Cirrus

open TopologicalSpace Cirrus

theorem Overcast.curtain [IsTopologicalGroup J] [SeparableSpace J]
    (h : P.Overcast Q) {R : Type*} [Countable R]
    (T : P.Probes) (A : R → PlaqueRoot Q) (ε : R → ℝ) (he : ∀ i, 0 < ε i) :
    Nonempty (Curtain T A ε) := by
  let g := denseSeq J
  let probe (s : T.1) (n : ℕ) := (op (g n) • ·) ⁻¹' P.extend s
  have cl (s : T.1) (n) : IsClopen (probe s n) :=
    (P.clopen_extend (T.2.2 s.2)).preimage (continuous_const_smul _)
  let : Countable T.1 := T.2.1.to_subtype
  obtain ⟨B,m,k,b,w⟩ := Cirrus.cast h
    (fun i : T.1 × ℕ × Bool => if i.2.2 then probe i.1 i.2.1 else (probe i.1 i.2.1)ᶜ)
    (fun i => by split; exact cl _ _; exact (cl _ _).compl)
    (fun i : R × ℕ => i.1) (fun i => g i.2) A ε he
  have approx (j : J) (W : Set J) (hW : W ∈ 𝓝 1) :
      ∃ n, j⁻¹ * g n ∈ W := by
    obtain ⟨s,sub,o,y⟩ := mem_nhds_iff.mp hW
    obtain ⟨n,hn⟩ := (denseRange_denseSeq J).exists_mem_open
      (o.preimage (continuous_const (y := j⁻¹) |>.mul continuous_id))
      ⟨j, by simpa⟩
    exact ⟨n,sub hn⟩
  refine ⟨⟨B,m,k,b,fun x => ?_⟩⟩
  obtain ⟨y,hy,u⟩ := w x
  refine ⟨y,h.shadows_iff.mpr ?_,?_⟩
  · intro s hs j
    have ml := T.2.2 hs
    obtain ⟨n,hn⟩ := approx j _ (P.smooth ml)
    rw [← shift_mem ml j (g n) hn, ← shift_mem ml j (g n) hn]
    exact ⟨hy (⟨s,hs⟩,n,true),not_imp_not.mp (hy (⟨s,hs⟩,n,false))⟩
  · intro i j hy
    obtain ⟨n,hn⟩ := approx j _ ((A i).openK.mem_nhds (A i).K.one_mem)
    obtain ⟨l,hl⟩ := u (i,n) ((shift_mem (A i).large j _ ((A i).fixed _ hn) y).mpr hy)
    exact ⟨l,(shift_mem (m i l) j _ (k i l _ hn) x).mp hl⟩

end OAI.NumberTheory.Langlands.Plaques
