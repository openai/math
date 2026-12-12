module

public import OAI.NumberTheory.Transcendence.Eff.VectorSparse
public import OAI.NumberTheory.Transcendence.Eff.Bounds
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Option

/-! # Effective finitely supported functions

Builds on the sparse representation, including semidecidable equality
over semidecidable label and coefficient types.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open _root_.OAI.NumberTheory.Transcendence.Effective.Vector

local macro "FS " i:ident r:ident ", " b:term : term =>
  `(ALL ($i:ident : Type*) ($r:ident : Type*) [AddCommMonoid $r] [ERep $i] [ERep $r], $b)

variable {ι M : Type*} [AddCommMonoid M]

theorem sparse_cons (p : ι × M) (l : List (ι × M)) :
    sparseSum (p :: l) = Finsupp.single p.1 p.2 + sparseSum l := by simp [sparseSum]

theorem sparse_map {κ : Type*} (f : ι → κ) (l : List (ι × M)) :
    Finsupp.mapDomain f (sparseSum l) = sparseSum (l.map fun p => (f p.1, p.2)) := by
  induction l with
  | nil => simp [sparseSum]
  | cons p l ih => simp [sparse_cons, Finsupp.mapDomain_add, ih]

/-- Factor a finitely supported function through a finite set of indices. -/
theorem can_finsupp_factor :
    Can (FS ι M, INPUT x : ι →₀ M,
      FIND d : Σ n : ℕ, (Fin n → ι) × (Fin n →₀ M),
        x = Finsupp.mapDomain d.2.1 d.2.2) := by
  eff_intro' ι M x
  eff_destruct! x with [l]
  eff_use ⟨l.length, fun i => (l.get i).1, sparseSum (List.ofFn fun i => (i, (l.get i).2))⟩
  · eff
  · rw [sparse_map, List.map_ofFn]
    simp only [Function.comp_def, Prod.mk.eta, List.ofFn_get]

theorem finsupp_map_eq_iff {κ : Type*} (f : ι → κ) (x y : ι →₀ M) :
    Finsupp.mapDomain f x = Finsupp.mapDomain f y ↔
      ∃ g : ι → ι, (∀ i, f (g i) = f i) ∧
        ∀ i, Finsupp.mapDomain g x i = Finsupp.mapDomain g y i := by
  constructor
  · intro h
    cases isEmpty_or_nonempty ι
    · exact ⟨id, isEmptyElim, isEmptyElim⟩
    refine ⟨Function.invFun f ∘ f, fun i => Function.invFun_eq ⟨_, rfl⟩, ?_⟩
    rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, h]
    exact fun _ => rfl
  · rintro ⟨g, e, h⟩
    conv => lhs; arg 1; rw [← show f ∘ g = f by exact funext e]
    rw [Finsupp.mapDomain_comp, Finsupp.ext h, ← Finsupp.mapDomain_comp,
      show f ∘ g = f from funext e]

@[effect] theorem can_finsupp_semiEq :
    Can (FS ι M, addOps M ⟶ₑ semiEqE ι ⟶ₑ semiEqE M ⟶ₑ semiEqE (ι →₀ M)) := by
  eff_intro' ι M x y
  eff_obtain a ha := can_finsupp_factor ι M x
  · eff
  eff_obtain b hb := can_finsupp_factor ι M y
  · eff
  let f := Sum.elim a.2.1 b.2.1
  change x = Finsupp.mapDomain (f ∘ Sum.inl) a.2.2 at ha
  change y = Finsupp.mapDomain (f ∘ Sum.inr) b.2.2 at hb
  rw [ha, hb, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, finsupp_map_eq_iff]
  eff

@[effect] theorem can_finsupp_decEq :
    Can (FS ι M, addOps M ⟶ₑ decEqE ι ⟶ₑ decEqE M ⟶ₑ decEqE (ι →₀ M)) := by
  eff_intro' ι M x y
  eff_obtain a ha := can_finsupp_factor ι M x
  · eff
  eff_obtain b hb := can_finsupp_factor ι M y
  · eff
  let f := Sum.elim a.2.1 b.2.1
  change x = Finsupp.mapDomain (f ∘ Sum.inl) a.2.2 at ha
  change y = Finsupp.mapDomain (f ∘ Sum.inr) b.2.2 at hb
  rw [ha, hb, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, finsupp_map_eq_iff]
  eff

/-- To produce a finitely supported function, give a support bound
and produce values there. -/
theorem can_finsupp_of_bound :
    Can (FS ι M, ALL x : ι →₀ M, INPUT s : Finset ι,
      ALL _ : x.support ⊆ s,
      (INPUT i, ALL _ : i ∈ s, getE (x i)) ⟶ₑ
      getE x) := by
  eff_intro' ι M x s h +compute
  eff_via ∑ i ∈ s, Finsupp.single i (x i)
  · eff_apply can_finset_sum_on
    · eff
    · eff
    · eff
  · rw [← Finsupp.sum_of_support_subset x h _ (by simp), Finsupp.sum_single]

@[effect] theorem can_finsupp_mk :
    Can (FS ι M, getE (@Finsupp.mk ι M _)) := by
  eff_intro' ι M s f h
  eff_apply can_finsupp_of_bound _ _ _ s (fun _ hi => hi)
  · eff
  · eff_intro i _
    eff_change getE (f i)
    eff

@[effect] theorem can_finsupp_onFinset :
    Can (FS ι M, getE (@Finsupp.onFinset ι M _)) := by
  eff_intro' ι M s f h
  eff_apply can_finsupp_of_bound _ _ _ s _
  · intro i hi
    exact h i (Finsupp.mem_support_iff.mp hi)
  · eff
  · eff_intro i _
    eff_change getE (f i)
    eff

theorem can_finsupp_bound :
    Can (FS ι M, decEqE ι ⟶ₑ INPUT x : ι →₀ M, FIND s, x.support ⊆ s) := by
  classical
  eff_intro' ι M x
  eff_obtain a h := can_finsupp_factor ι M x
  · eff
  eff_use Finset.univ.image a.2.1
  · eff
  · rw [h]
    exact Finsupp.mapDomain_support.trans (Finset.image_mono _ (Finset.subset_univ _))

@[effect] theorem can_finsupp_support :
    Can (FS ι M, decEqE ι ⟶ₑ addOps M ⟶ₑ decEqE M ⟶ₑ getE (@Finsupp.support ι M _)) := by
  classical
  eff_intro' ι M x
  eff_obtain s h := can_finsupp_bound ι M x
  · eff
  · eff
  eff_via s.filter (fun i => x i ≠ 0)
  · eff
  · ext i
    rw [Finset.mem_filter, ← Finsupp.mem_support_iff, and_iff_right_iff_imp]
    exact fun hi => h hi

@[effect] theorem can_finsupp_sum :
    Can (FS ι M, ALL (N : Type*) [AddCommMonoid N] [ERep N],
      decEqE ι ⟶ₑ addOps M ⟶ₑ decEqE M ⟶ₑ addOps N ⟶ₑ getE (@Finsupp.sum ι M N _ _)) := by
  unfold Finsupp.sum
  eff

@[effect] theorem can_finsupp_prod :
    Can (FS ι M, ALL (N : Type*) [CommMonoid N] [ERep N],
      decEqE ι ⟶ₑ addOps M ⟶ₑ decEqE M ⟶ₑ mulOps N ⟶ₑ getE (@Finsupp.prod ι M N _ _)) := by
  unfold Finsupp.prod
  eff

@[effect] theorem can_finsupp_zipWith :
    Can (FS ι M, ALL (N : Type*) (O : Type*)
      [AddCommMonoid N] [AddCommMonoid O] [ERep N] [ERep O],
      decEqE ι ⟶ₑ addOps M ⟶ₑ addOps N ⟶ₑ getE (@Finsupp.zipWith ι M N O _ _ _)) := by
  classical
  eff_intro' ι M N O f h x y
  eff_obtain s hs := can_finsupp_bound ι M x
  · eff
  · eff
  eff_obtain t ht := can_finsupp_bound ι N y
  · eff
  · eff
  eff_apply can_finsupp_of_bound _ _ _ (s ∪ t) _
  · exact Finsupp.support_zipWith.trans (Finset.union_subset_union hs ht)
  · eff
  · simp only [Finsupp.zipWith_apply]
    eff

@[effect] theorem can_finsupp_mapRange :
    Can (FS ι M, ALL (N : Type*) [AddCommMonoid N] [ERep N],
      decEqE ι ⟶ₑ addOps M ⟶ₑ getE (@Finsupp.mapRange ι M N _ _)) := by
  eff_intro' ι M N f h x
  eff_obtain s hs := can_finsupp_bound ι M x
  · eff
  · eff
  eff_apply can_finsupp_of_bound _ _ _ s _
  · exact Finsupp.support_mapRange.trans hs
  · eff
  · simp only [Finsupp.mapRange_apply]
    eff

@[effect] theorem can_finsupp_mapRange_add :
    Can (FS ι M, ALL (N : Type*) [AddCommMonoid N] [ERep N],
      getE (@Finsupp.mapRange.addMonoidHom ι M N _ _)) := by
  eff_intro' ι M N f
  eff_apply sparse_lift
  · eff
  · simp
    eff

@[effect] theorem can_finsupp_singleAddHom :
    Can (FS ι M, getE (@Finsupp.singleAddHom ι M _)) := by
  eff_intro' ι M i x
  eff_change getE (Finsupp.single i x)
  eff

@[effect] theorem can_finsupp_lsingle :
    Can (FS ι M, ALL (R : Type*) [Semiring R] [Module R M],
      getE (@Finsupp.lsingle ι M R _ _ _)) := by
  eff_intro' ι M R i x
  eff_change getE (Finsupp.single i x)
  eff

@[effect] theorem can_finsupp_lapply :
    Can (FS ι M, ALL (R : Type*) [Semiring R] [Module R M],
      decEqE ι ⟶ₑ addOps M ⟶ₑ getE (@Finsupp.lapply ι M R _ _ _)) := by
  eff_intro' ι M R i x
  eff_change getE (x i)
  eff

@[effect] theorem can_finsupp_neg :
    Can (ALL (ι : Type*) (M : Type*) [AddCommGroup M] [ERep ι] [ERep M],
      getE (fun x : M => -x) ⟶ₑ getE (fun x : ι →₀ M => -x)) := by
  eff_intro' ι M
  eff_apply finsupp_lift
  · simp
  · simp [add_comm]
  · eff
  · simp only [← Finsupp.single_neg]
    eff

@[effect] theorem can_finsupp_smul :
    Can (FS ι M, ALL (R : Type*) [DistribSMul R M] [ERep R],
      smulOps R M ⟶ₑ smulOps R (ι →₀ M)) := by
  eff_intro' ι M R r
  eff_apply finsupp_lift
  · simp
  · exact smul_add _
  · eff
  · simp only [Finsupp.smul_single]
    eff

@[effect] theorem can_finsupp_filter :
    Can (FS ι M, INPUT p : ι → Prop, ALL [DecidablePred p],
      getE (Finsupp.filter (M := M) p)) := by
  classical
  eff_intro' ι M p
  eff_change getE (Finsupp.filterAddHom (M := M) p)
  eff_apply sparse_lift
  · eff
  · eff_intro i x
    eff_via if p i then Finsupp.single i x else 0
    · eff
    · ext j
      change _ = Finsupp.filter p (Finsupp.single i x) j
      by_cases h : i = j
      · subst j
        by_cases e : p i <;> simp [e]
      · split <;> simp [Finsupp.filter_apply, h]

@[effect] theorem can_finsupp_erase :
    Can (FS ι M, decEqE ι ⟶ₑ getE (@Finsupp.erase ι M _)) := by
  classical
  eff_intro' ι M i x
  eff_via Finsupp.filter (· ≠ i) x
  · eff
  · ext
    simp [Finsupp.filter_apply, Finsupp.erase_apply]

@[effect] theorem can_finsupp_update :
    Can (FS ι M, decEqE ι ⟶ₑ getE (@Finsupp.update ι M _)) := by
  eff_intro' ι M x i a
  rw [Finsupp.update_eq_erase_add_single]
  eff

@[effect] theorem can_finsupp_embDomain :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], getE (@Finsupp.embDomain ι κ M _)) := by
  eff_intro' ι M κ f x
  rw [Finsupp.embDomain_eq_mapDomain]
  eff

@[effect] theorem can_finsupp_subtypeDomain :
    Can (FS ι M, getE (@Finsupp.subtypeDomain ι M _)) := by
  classical
  eff_intro' ι M p
  eff_apply finsupp_lift
  · exact Finsupp.subtypeDomain_zero
  · exact fun _ _ => Finsupp.subtypeDomain_add
  · eff
  · eff_intro i x
    eff_via if h : p i then Finsupp.single ⟨i, h⟩ x else 0
    · eff
    · ext ⟨j,hj⟩
      rw [Finsupp.subtypeDomain_apply]
      by_cases e : i = j
      · subst j
        simp [hj]
      · split <;> simp [e]

@[effect] theorem can_finsupp_equivMapDomain :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], getE (@Finsupp.equivMapDomain ι κ M _)) := by
  eff_intro' ι M κ f x
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  eff

@[effect] theorem can_finsupp_domCongr :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], getE (@Finsupp.domCongr ι κ M _)) := by
  eff_intro' ι M κ f
  eff_split <;> eff_intro x <;> simp only [Finsupp.domCongr_symm, Finsupp.domCongr_apply] <;> eff

@[effect] theorem can_finsupp_domLCongr :
    Can (FS ι M, ALL (κ : Type*) [ERep κ] (R : Type*) [Semiring R] [Module R M],
      getE (@Finsupp.domLCongr M R _ _ _ ι κ)) := by
  eff_intro' ι M κ R
  eff_change getE (@Finsupp.domCongr ι κ M _)
  eff

@[effect] theorem can_finsupp_weight :
    Can (FS ι M, ALL (R : Type*) [Semiring R] [Module R M] [ERep R],
      addOps M ⟶ₑ smulOps R M ⟶ₑ INPUT w : ι → M,
      getE (Finsupp.weight (R := R) w)) := by
  eff_intro' ι M R w
  eff_apply sparse_lift
  · eff
  · simp only [Finsupp.weight_single]
    eff

@[effect] theorem can_finsupp_degree :
    Can (FS ι M, addOps M ⟶ₑ getE (@Finsupp.degree ι M _)) := by
  eff_intro' ι M
  eff_apply sparse_lift
  · eff
  · simp only [Finsupp.degree_single]
    eff

@[effect] theorem can_finsupp_toMultiset :
    Can (ALL (ι : Type*) [ERep ι], getE (@Finsupp.toMultiset ι)) := by
  eff_intro' ι
  eff_apply sparse_lift
  · eff
  · simp only [Finsupp.toMultiset_single]
    eff

@[effect] theorem can_multiset_toFinsupp :
    Can (ALL (ι : Type*) [ERep ι] [DecidableEq ι], getE (@Multiset.toFinsupp ι _)) := by
  eff_intro' ι
  eff_split
  · eff_intro (s,alg)
    eff_via (s.map fun i => Finsupp.single i (1 : ℕ)).sum
    · eff
    · clear alg
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp [ih]
        rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
  · eff_change getE (@Finsupp.toMultiset ι)
    eff

@[effect] theorem can_finsupp_le :
    Can (FS ι M, ALL [Preorder M], decEqE ι ⟶ₑ addOps M ⟶ₑ decLeE M ⟶ₑ
      decLeE (ι →₀ M)) := by
  classical
  eff_intro' ι M x y
  eff_obtain s hs := can_finsupp_bound ι M x
  · eff
  · eff
  eff_obtain t ht := can_finsupp_bound ι M y
  · eff
  · eff
  eff_via ∀ i ∈ s ∪ t, x i ≤ y i
  · eff
  · rw [Finsupp.le_def]
    apply propext
    refine ⟨fun h i => ?_, fun h i _ => h i⟩
    by_cases hi : i ∈ s ∪ t
    · exact h i hi
    rw [Finset.mem_union, not_or] at hi
    rw [Finsupp.notMem_support_iff.mp (mt (@hs i) hi.1),
      Finsupp.notMem_support_iff.mp (mt (@ht i) hi.2)]

@[effect] theorem can_finsupp_sup :
    Can (FS ι M, ALL [SemilatticeSup M], decEqE ι ⟶ₑ addOps M ⟶ₑ
      getE (fun x y : M => x ⊔ y) ⟶ₑ getE (fun x y : ι →₀ M => x ⊔ y)) := by
  eff_intro' ι M x y
  eff_via Finsupp.zipWith (· ⊔ ·) (by simp) x y
  · eff
  · ext
    simp

@[effect] theorem can_finsupp_inf :
    Can (FS ι M, ALL [SemilatticeInf M], decEqE ι ⟶ₑ addOps M ⟶ₑ
      getE (fun x y : M => x ⊓ y) ⟶ₑ getE (fun x y : ι →₀ M => x ⊓ y)) := by
  eff_intro' ι M x y
  eff_via Finsupp.zipWith (· ⊓ ·) (by simp) x y
  · eff
  · ext
    simp

@[effect] theorem can_finsupp_tsub :
    Can (FS ι M, ALL [PartialOrder M] [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M],
      decEqE ι ⟶ₑ addOps M ⟶ₑ getE (fun x y : M => x - y) ⟶ₑ
      getE (fun x y : ι →₀ M => x - y)) := by
  eff_intro' ι M x y
  eff_via Finsupp.zipWith (· - ·) (by simp) x y
  · eff
  · ext
    simp

@[effect] theorem can_finsupp_some :
    Can (FS ι M, getE (@Finsupp.some ι M _)) := by
  eff_intro' ι M
  eff_apply finsupp_lift
  · exact Finsupp.some_zero
  · exact Finsupp.some_add
  · eff
  · eff_intro i x
    eff_destruct! i with [] [i]
    · rw [Finsupp.some_single_none]
      eff
    · rw [Finsupp.some_single_some]
      eff

@[effect low] theorem can_bot_of_zero :
    Can (ALL (α : Type*) [ERep α] [PartialOrder α] [Zero α] [IsBotZeroClass α] [OrderBot α],
      getE (0 : α) ⟶ₑ getE (⊥ : α)) := by
  simp only [bot_eq_zero]
  eff

@[effect] theorem can_embedding_some :
    Can (ALL (ι : Type*) [ERep ι], getE (@Function.Embedding.some ι)) := by
  eff_intro' ι i
  eff_change getE (some i)
  eff

@[effect] theorem can_finsupp_optionElim :
    Can (FS ι M, getE (@Finsupp.optionElim ι M _)) := by
  eff_intro' ι M x f
  eff_via Finsupp.single none x + f.embDomain .some
  · eff
  · ext (_ | i) <;> simp

@[effect] theorem can_finsupp_apply_none :
    Can (FS ι M, addOps M ⟶ₑ getE (fun f : Option ι →₀ M => f none)) := by
  eff_intro' ι M
  eff_apply finsupp_lift
  · simp
  · simp
  · eff
  · eff_intro i x
    eff_destruct! i with [] [i] <;> simp <;> eff

@[effect] theorem can_finsupp_optionEquiv :
    Can (FS ι M, addOps M ⟶ₑ getE (@Finsupp.optionEquiv ι M _)) := by
  eff_intro' ι M
  eff_split
  · eff_intro f
    eff_change getE (f none, f.some)
    eff
  · eff_intro p
    eff_change getE (Finsupp.optionElim p.1 p.2)
    eff

/-- Restrict labels along a partial inverse. -/
theorem can_finsupp_comapDomain :
    Can (FS ι M, ALL (κ : Type*) [ERep κ] (f : κ → ι), INPUT g : ι → Option κ,
      ALL _ : ∀ i j, g i = some j ↔ f j = i,
      INPUT x : ι →₀ M, ALL h, getE (Finsupp.comapDomain f x h)) := by
  classical
  eff_intro' ι M κ f g h x hx
  eff_via (Finsupp.mapDomain g x).some
  · eff
  · ext j
    simp only [Finsupp.some_apply, Finsupp.comapDomain_apply]
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp [Finsupp.single_apply, h]
    exact Eq.symm

@[effect] theorem can_finsupp_sumElim :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], getE (@Finsupp.sumElim ι κ M _)) := by
  eff_intro' ι M κ x y
  rw [Finsupp.sumElim_eq_add]
  eff

@[effect] theorem can_finsupp_comapDomain_inl :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], INPUT x : ι ⊕ κ →₀ M,
      ALL h, getE (Finsupp.comapDomain Sum.inl x h)) := by
  eff_intro' ι M κ
  eff_apply can_finsupp_comapDomain _ _ _ Sum.inl Sum.getLeft? _ eff_stop
  · rintro (_|_) <;> simp [eq_comm]
  · eff

@[effect] theorem can_finsupp_comapDomain_inr :
    Can (FS ι M, ALL (κ : Type*) [ERep κ], INPUT x : ι ⊕ κ →₀ M,
      ALL h, getE (Finsupp.comapDomain Sum.inr x h)) := by
  eff_intro' ι M κ
  eff_apply can_finsupp_comapDomain _ _ _ Sum.inr Sum.getRight? _ eff_stop
  · rintro (_|_) <;> simp [eq_comm]
  · eff

@[effect] theorem can_sumFinsuppEquivProdFinsupp :
    Can (FS ι M, ALL (κ : Type*) [ERep κ],
      getE (@Finsupp.sumFinsuppEquivProdFinsupp ι κ M _)) := by
  unfold Finsupp.sumFinsuppEquivProdFinsupp
  eff

@[effect] theorem can_sumFinsuppAddEquivProdFinsupp :
    Can (FS ι M, ALL (κ : Type*) [ERep κ],
      getE (@Finsupp.sumFinsuppAddEquivProdFinsupp M _ ι κ)) := by
  exact can_sumFinsuppEquivProdFinsupp

@[effect] theorem can_finsupp_listAll :
    Can (FS ι M, finData ι ⟶ₑ listAll M ⟶ₑ listAll (ι →₀ M)) := by
  eff_intro' ι M
  eff_obtain l hl : listAll ι
  · eff
  classical
  let : Fintype ι := Fintype.ofList l hl
  eff_apply can_listAll_surj _ _ Finsupp.equivFunOnFinite.symm (Equiv.surjective _)
  · eff
  · eff_intro x
    eff_apply sparse_of_coe
    · eff
    · eff_change getE x
      eff

end OAI.NumberTheory.Transcendence.Effective
