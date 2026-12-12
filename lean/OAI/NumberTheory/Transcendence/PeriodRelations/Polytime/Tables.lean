module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Lists

/-!
# Tables and enumeration

As in Core, `Get (f : ∀ x, β x)` means compute the full table.
To do this (`tabulatePT`), need `EnumP α` and ability to compute on inputs.
Conversely can eval table (`tableEvalPT`) given `EqP α`.

`pt` knows this for lambdas/applications (`(eta)` for more aggressive
tabulating). With named functions can use a rule supplying either the
table (`Get f`) or the application (`Get (f x)`) or both.

For matrix building `Matrix.of` takes the underlying function tables.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v w z

theorem tableEvalPT :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      INPUTP (f : ∀ x, β x) (x : α), EqP α ⟶ₚ Get (f x)) := by
  pt_intro α β _ _ (f,table) x _
  pt_rep at table
  pt_obtain l hl := table
  have hx : ∃ y ∈ l.map (fun t => (⟨t, f t⟩ : Sigma β)), y.1 = x :=
    ⟨_,List.mem_map_of_mem (hl.2 x),rfl⟩
  pt_obtain y hy := searchList _ _ (fun y : Sigma β => y.1 = x) hx
  · pt
  · pt
  obtain ⟨t,_,e⟩ := List.mem_map.mp hy.1
  subst y
  rw [← show t = x from hy.2]
  pt_via (⟨t,f t⟩ : Sigma β).2
  · pt
  · rfl

theorem tabulatePT :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)] (f : ∀ x, β x),
      EnumP α ⟶ₚ ApplyP f ⟶ₚ Get f) := by
  pt_intro α β _ _ f enum _
  pt_obtain l hl := enum
  pt_rep
  pt_use l
  pt_split
  · pt
  · exact hl

/-- From table recover an enumeration. -/
theorem tableEnumPT :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      INPUTP _ : ∀ x, β x, EnumP α) := by
  pt_intro α β _ _ (f,table)
  pt_rep at table
  pt_obtain l hl := table
  pt_use l
  · pt_via (l.map (fun t => (⟨t,f t⟩ : Sigma β))).map Sigma.fst
    · pt
    · simp [Function.comp_def]
  · exact hl

/-! ### Enumeration -/

theorem IsEnumP.perm {α : Type u} {l r : List α} (hl : IsEnumP l) (hr : IsEnumP r) :
    l.Perm r :=
  List.perm_ext_iff_of_nodup hl.1 hr.1 |>.mpr fun x => iff_of_true (hl.2 x) (hr.2 x)

theorem IsEnumP.finite {α : Type u} {l : List α} (hl : IsEnumP l) : Finite α :=
  Finite.of_surjective l.get (fun x => List.mem_iff_get.mp (hl.2 x))

theorem IsEnumP.length {α : Type u} {l : List α} (hl : IsEnumP l) :
    l.length = Nat.card α := by
  have e : Fin l.length ≃ α :=
    Equiv.ofBijective l.get
      ⟨List.nodup_iff_injective_get.mp hl.1, fun x => List.mem_iff_get.mp (hl.2 x)⟩
  rw [← Nat.card_congr e, Nat.card_fin]

theorem enumFinite :
    CanPT (ALLP (α : Type u) [PRep α],
      EnumP α ⟶ₚ Ensure (Finite α) IdleP) := by
  pt_intro α _ e
  pt_obtain l hl := e
  pt_split
  · pt
  · exact hl.finite

@[pt_rule] theorem enum_card :
    CanPT (ALLP (α : Type u) [PRep α],
      EnumP α ⟶ₚ Get (Nat.card α)) := by
  pt_intro α _ e
  pt_obtain l hl := e
  rw [← hl.length]; pt

@[pt_rule] theorem enum_fintype_card :
    CanPT (ALLP (α : Type u) [PRep α] [Fintype α],
      EnumP α ⟶ₚ Get (Fintype.card α)) := by
  pt_intro α _ _ _
  rw [← Nat.card_eq_fintype_card]
  pt

@[pt_rule] theorem enum_fin :
    CanPT (INPUTP n : ℕ, EnumP (Fin n)) := by
  pt_intro n
  pt_use List.finRange n
  · pt
  · exact ⟨List.nodup_finRange _,by simp⟩

/-- Complete list + equality. -/
theorem enumListPT :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ INPUTP l : List α, ALLP _ : ∀ x, x ∈ l, EnumP α) := by
  classical
  pt_intro α _ _ l h
  pt_use l.dedup
  · pt
  · exact ⟨List.nodup_dedup _, fun x => List.mem_dedup.mpr (h x)⟩

@[pt_rule low] theorem enum_forall :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      EnumP α ⟶ₚ ApplyP p ⟶ₚ Get (∀ x, p x)) := by
  pt_intro α _ p e _
  pt_obtain l hl := e
  pt_via (∀ x ∈ l, p x)
  · pt
  · simp [hl.2]

@[pt_rule low] theorem enum_exists :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      EnumP α ⟶ₚ ApplyP p ⟶ₚ Get (∃ x, p x)) := by
  pt_intro α _ p e _
  pt_obtain l hl := e
  pt_via (∃ x ∈ l, p x)
  · pt
  · simp [hl.2]

theorem enumSearch :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop) (_ : ∃ x, p x),
      EnumP α ⟶ₚ ApplyP p ⟶ₚ FINDP x, p x) := by
  pt_intro α _ p h e _
  pt_obtain l hl := e
  pt_obtain x hx := searchList α l p (by simpa [hl.2])
  · pt
  · pt
  pt_use x
  · pt
  · exact hx.2

@[pt_rule] theorem eqTable :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      EqP α ⟶ₚ (INPUTP x, EqP (β x)) ⟶ₚ EqP (∀ x, β x)) := by
  pt_intro α β _ _ _ _ f g
  pt_have := tableEnumPT α β f
  · pt
  rw [funext_iff]
  pt

@[pt_rule] theorem enum_bool : CanPT (EnumP Bool) := by
  pt_use [false,true]
  · pt
  · exact ⟨by decide, by intro x; cases x <;> simp⟩

@[pt_rule] theorem enum_prop : CanPT (EnumP Prop) := by
  pt_use [False,True]
  · pt
  · exact ⟨by simp, fun p => by by_cases h : p <;> simp [h]⟩

@[pt_rule] theorem enum_punit : CanPT (EnumP PUnit.{u+1}) := by
  pt_use [.unit]
  · pt
  · exact ⟨by simp, by simp⟩

@[pt_rule] theorem enum_pempty : CanPT (EnumP PEmpty.{u+1}) := by
  pt_use []
  · pt
  · exact ⟨by simp, by simp⟩

@[pt_rule] theorem enum_empty : CanPT (EnumP Empty) := by
  pt_use []
  · pt
  · exact ⟨by simp, by simp⟩

theorem enum_transfer :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (f : α → β)
      (_ : Function.Bijective f), EnumP α ⟶ₚ ApplyP f ⟶ₚ EnumP β) := by
  pt_intro α β _ _ f h e _
  pt_obtain l hl := e
  pt_use l.map f
  · pt
  · refine ⟨hl.1.map h.1, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := h.2 y
    exact List.mem_map_of_mem (hl.2 x)

@[pt_rule] theorem enum_option :
    CanPT (ALLP (α : Type u) [PRep α], EnumP α ⟶ₚ EnumP (Option α)) := by
  pt_intro α _ e
  pt_obtain l hl := e
  pt_use none :: l.map some
  · pt
  · exact ⟨List.nodup_cons.mpr ⟨by simp,hl.1.map (Option.some_injective _)⟩,
       by intro x; cases x <;> simp [hl.2]⟩

@[pt_rule] theorem enum_sum :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      EnumP α ⟶ₚ EnumP β ⟶ₚ EnumP (α ⊕ β)) := by
  pt_intro α β _ _ e f
  pt_obtain l hl := e
  pt_obtain r hr := f
  pt_use l.map Sum.inl ++ r.map Sum.inr
  · pt
  · refine ⟨?_, by intro x; cases x <;> simp [hl.2,hr.2]⟩
    exact List.nodup_append.mpr
      ⟨hl.1.map Sum.inl_injective, hr.1.map Sum.inr_injective,by simp⟩

@[pt_rule] theorem enum_ulift :
    CanPT (ALLP (α : Type u) [PRep α], EnumP α ⟶ₚ EnumP (ULift.{v} α)) := by
  pt_intro α _ _
  pt_apply enum_transfer α _ ULift.up (Equiv.ulift.symm.bijective)
  · pt
  · pt

@[pt_rule] theorem enum_subtype :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      EnumP α ⟶ₚ ApplyP p ⟶ₚ EnumP (Subtype p)) := by
  classical
  pt_intro α _ p e _
  pt_obtain l hl := e
  pt_use (l.filter (fun x => decide (p x))).pmap Subtype.mk (by simp)
  · pt
  · refine ⟨(hl.1.filter _).pmap (fun _ _ _ _ => congrArg Subtype.val), ?_⟩
    rintro ⟨x,hx⟩
    exact List.mem_pmap.mpr ⟨x,by simp [hl.2,hx],rfl⟩

@[pt_rule] theorem enum_sigma :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      EnumP α ⟶ₚ (INPUTP x, EnumP (β x)) ⟶ₚ EnumP (Sigma β)) := by
  pt_intro α β _ _ e f
  pt_obtain l hl := e
  pt_obtain ys hy := can_choose_find (Fin l.length) (fun i => List (β (l.get i))) (fun _ => IsEnumP)
  · pt
  · pt_intro i
    pt_apply f (l.get i)
    pt
  pt_use (List.finRange l.length).flatMap (fun i => (ys i).map (Sigma.mk (l.get i)))
  · pt
  · constructor
    · refine List.nodup_flatMap.mpr ⟨?_,?_⟩
      · exact fun i _ => (hy i).1.map (by intro a b; simp)
      · refine List.Pairwise.imp ?_ (List.nodup_finRange _)
        intro i j ne x hi hj
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
        obtain ⟨_,_,e⟩ := List.mem_map.mp hj
        exact ne ((List.nodup_iff_injective_get.mp hl.1) (congrArg Sigma.fst e.symm))
    · rintro ⟨x,y⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (hl.2 x)
      exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map_of_mem ((hy i).2 y)⟩

@[pt_rule] theorem enum_prod :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      EnumP α ⟶ₚ EnumP β ⟶ₚ EnumP (α × β)) := by
  pt_intro α β _ _ _ _
  pt_apply enum_transfer (Sigma (fun _ : α => β)) _ (fun p => (p.1,p.2))
    ((Equiv.sigmaEquivProd α β).bijective)
  · pt
  · pt

/-- Realize as Fin; inverse algorithm needs equality. -/
theorem enum_equiv :
    CanPT (ALLP (α : Type u) [PRep α],
      EnumP α ⟶ₚ EqP α ⟶ₚ
      SOMEP (n : ℕ) (e : α ≃ Fin n), Get n ∧ₚ ApplyP e ∧ₚ ApplyP e.symm) := by
  pt_intro α _ enum _
  pt_obtain l hl := enum
  let e : Fin l.length ≃ α :=
    Equiv.ofBijective l.get
      ⟨List.nodup_iff_injective_get.mp hl.1, fun x => List.mem_iff_get.mp (hl.2 x)⟩
  pt_use l.length; pt_use e.symm
  pt_split
  · pt
  pt_split
  · pt_intro x
    pt_obtain i hi := enumSearch (Fin l.length) (fun i => l.get i = x)
      (e.surjective x)
    · pt
    · pt
    pt_via i
    · pt
    · exact e.injective (hi.trans (e.apply_symm_apply x).symm)
  · pt_intro i
    pt_change Get (l.get i)
    pt

@[pt_rule low] theorem enum_index :
    CanPT (ALLP (α : Type u) [PRep α],
      EnumP α ⟶ₚ EqP α ⟶ₚ IndexP α) := by
  pt_intro α _ _ _
  pt_obtain n e := enum_equiv α
  · pt
  · pt
  pt_use fun x => PWord.unary (e x).val
  pt_split
  · pt
  · pt_intro x h
    pt_change Get (e x) at h
    pt_via e.symm (e x)
    · pt
    · simp

/-- Uniformize little bounds over an enumerated domain. -/
theorem gatherEnum :
    CanPT (ALLP (α : Type u) [PRep α] (β : α → Sort v) (f : ∀ x, β x → ℕ),
      EnumP α ⟶ₚ (INPUTP x, ALLP y, Little (f x y)) ⟶ₚ
      ALLP (x : α) (y : β x), Little (f x y)) := by
  pt_intro α _ β f e _ x y
  pt_obtain l hl := e
  pt_apply gatherList α β f l x (hl.2 x) y <;> pt

theorem gatherShortEnum :
    CanPT (ALLP (α : Type u) [PRep α] (A : α → PTask wₚ),
      EnumP α ⟶ₚ (INPUTP x, ShortTask (A x)) ⟶ₚ
      ALLP x, ShortTask (A x)) := by
  pt_intro α _ A e _ x
  pt_obtain l hl := e
  pt_apply gatherShortList α A l x (hl.2 x) <;> pt

/-- Bound table size via entries. Don't need domain equality. -/
@[pt_rule] theorem shortTable :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)] (f : ∀ x, β x),
      EnumP α ⟶ₚ CompactP α ⟶ₚ (INPUTP x, ShortP (f x)) ⟶ₚ ShortP f) := by
  pt_intro α β _ _ f _ _ _
  pt_intro w hw
  obtain ⟨l,hl,hw⟩ := hw
  pt_apply shortListMem (Sigma β) (l.map fun x => ⟨x,f x⟩) w hw
  · rw [List.length_map, hl.length]
    pt
  · pt_intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    pt_apply gatherShortEnum α (fun t => Get (⟨t,f t⟩ : Sigma β)) x
    · pt
    · pt

theorem compactTable :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      EqP α ⟶ₚ CompactP α ⟶ₚ (INPUTP x, CompactP (β x)) ⟶ₚ CompactP (∀ x, β x)) := by
  pt_intro α β _ _ _ _ _ f
  pt_have := tableEnumPT α β f
  · pt
  pt

/-! ### Matrices -/

theorem matrixPT :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α] (M : Matrix m n α),
      EnumP m ⟶ₚ EnumP n ⟶ₚ (INPUTP (i : m) (j : n), Get (M i j)) ⟶ₚ Get M) := by
  pt_intro m n α _ _ _ M _ _ _
  pt_change Get (fun i j => M i j)
  pt

@[pt_rule] theorem matrix_of :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w) [PRep m] [PRep n] [PRep α],
      INPUTP f : m → n → α, Get (Matrix.of f)) := by
  pt_intro m n α _ _ _ f
  pt_change Get f
  pt

@[pt_rule] theorem matrix_eq :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α],
      EqP m ⟶ₚ EqP n ⟶ₚ EqP α ⟶ₚ EqP (Matrix m n α)) := by
  pt_intro m n α _ _ _ _ _ _
  pt_change EqP (m → n → α)
  pt

@[pt_rule] theorem shortMatrix :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α] (M : Matrix m n α),
      EnumP m ⟶ₚ EnumP n ⟶ₚ CompactP m ⟶ₚ CompactP n ⟶ₚ
      (INPUTP (i : m) (j : n), ShortP (M i j)) ⟶ₚ ShortP M) := by
  pt_intro m n α _ _ _ M _ _ _ _ _
  pt_apply shortTable m (fun _ => n → α) (fun i => M i) <;> pt

@[pt_rule] theorem matrix_row :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α],
      INPUTP M : Matrix m n α, Get M.row) := by
  pt_intro m n α _ _ _ M
  pt_change Get M
  pt

@[pt_rule] theorem matrix_transpose :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α],
      EqP m ⟶ₚ EqP n ⟶ₚ EnumP m ⟶ₚ EnumP n ⟶ₚ
      INPUTP M : Matrix m n α, Get M.transpose) := by
  pt_intro m n α _ _ _ _ _ _ _ M
  unfold Matrix.transpose; pt

@[pt_rule] theorem matrix_col :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w)
      [PRep m] [PRep n] [PRep α],
      EqP m ⟶ₚ EqP n ⟶ₚ EnumP m ⟶ₚ EnumP n ⟶ₚ
      INPUTP M : Matrix m n α, Get M.col) := by
  pt_intro m n α _ _ _ _ _ _ _ M
  pt_change Get M.transpose; pt

@[pt_rule] theorem matrix_diag :
    CanPT (ALLP (n : Type u) (α : Type v) [PRep n] [PRep α],
      EqP n ⟶ₚ EnumP n ⟶ₚ INPUTP M : Matrix n n α, Get M.diag) := by
  unfold Matrix.diag
  pt

@[pt_rule] theorem matrix_map :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w) (β : Type z)
      [PRep m] [PRep n] [PRep α] [PRep β],
      EqP m ⟶ₚ EqP n ⟶ₚ EnumP m ⟶ₚ EnumP n ⟶ₚ
      INPUTP M : Matrix m n α, ALLP f : α → β, ApplyP f ⟶ₚ Get (M.map f)) := by
  unfold Matrix.map
  pt

universe x'

@[pt_rule] theorem matrix_submatrix :
    CanPT (ALLP (m : Type u) (n : Type v) (α : Type w) (k : Type z) (l : Type x')
      [PRep m] [PRep n] [PRep α] [PRep k] [PRep l],
      EqP m ⟶ₚ EqP n ⟶ₚ EnumP k ⟶ₚ EnumP l ⟶ₚ
      INPUTP M : Matrix m n α, ALLP (r : k → m) (c : l → n),
      ApplyP r ⟶ₚ ApplyP c ⟶ₚ Get (M.submatrix r c)) := by
  unfold Matrix.submatrix
  pt

/-! ### Function operations -/

@[pt_rule] theorem function_update :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)] [DecidableEq α],
      EnumP α ⟶ₚ EqP α ⟶ₚ
      INPUTP (f : ∀ x, β x) (a : α) (y : β a), Get (Function.update f a y)) := by
  pt_intro α β _ _ _ _ _ f a y
  pt_apply tabulatePT
  · pt
  pt_intro x
  pt_cases h : x = a
  · pt
  · subst x; rw [Function.update_self]; pt
  · rw [Function.update_of_ne h]; pt

@[pt_rule] theorem function_comp :
    CanPT (ALLP (α : Type u) (β : Type v) (γ : Type w)
      [PRep α] [PRep β] [PRep γ] (f : β → γ) (g : α → β),
      EnumP α ⟶ₚ ApplyP f ⟶ₚ ApplyP g ⟶ₚ Get (f ∘ g)) := by
  unfold Function.comp
  pt

@[pt_rule] theorem fin_cons :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin (n+1) → Type u) [∀ i, PRep (α i)],
      ApplyP₂ (@Fin.cons n α)) := by
  pt_intro n α _ x f
  pt_apply tabulatePT
  · pt
  pt_intro i
  pt_cases h : i = 0
  · pt
  · subst i; rw [Fin.cons_zero]; pt
  · pt_obtain j hj : FINDP j : Fin n, j.succ = i
    · pt_use i.pred h
      · pt
      · simp
    subst i
    rw [Fin.cons_succ]
    pt

@[pt_rule] theorem fin_snoc :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin (n+1) → Type u) [∀ i, PRep (α i)],
      ApplyP₂ (@Fin.snoc n α)) := by
  pt_intro n α _ f x
  pt_apply tabulatePT
  · pt
  pt_intro i
  pt_cases h : i = Fin.last n
  · pt
  · subst i; rw [Fin.snoc_last]; pt
  · pt_obtain j hj : FINDP j : Fin n, j.castSucc = i
    · pt_use i.castPred h
      · pt
      · simp
    subst i
    rw [Fin.snoc_castSucc]
    pt

@[pt_rule] theorem fin_tail :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin (n+1) → Type u) [∀ i, PRep (α i)],
      ApplyP (@Fin.tail n α)) := by
  unfold Fin.tail
  pt

@[pt_rule] theorem fin_init :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin (n+1) → Type u) [∀ i, PRep (α i)],
      ApplyP (@Fin.init n α)) := by
  unfold Fin.init
  pt

@[pt_rule] theorem vec_cons :
    CanPT (INPUTP n : ℕ, ALLP (α : Type u) [PRep α], ApplyP₂ (@Matrix.vecCons α n)) := by
  unfold Matrix.vecCons
  pt

@[pt_rule] theorem vec_empty :
    CanPT (ALLP (α : Type u) [PRep α], Get (@Matrix.vecEmpty α)) := by
  pt_intro α _
  pt_apply tabulatePT
  · pt
  pt_intro i
  pt_abort; exact Fin.elim0 i

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
