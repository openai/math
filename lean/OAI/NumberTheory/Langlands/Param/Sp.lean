module

public import OAI.NumberTheory.Langlands.Param.SpDefs
public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.Param.Box
public import OAI.NumberTheory.Langlands.Param.Labelling.Decode
import OAI.NumberTheory.Langlands.SU2.Classification

/-!
# Decomposition into Sp blocks

Classification and the multiplicity operators `multSp`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

/-- The simple SU(2) parameter of highest weight `h`. -/
def sym (h : ℕ) : Param SU2 :=
  (SU2.sym h).toParam (SU2.isContinuous_sym h)

section
variable (h j : ℕ)

@[simp] theorem char_sym : (sym h).char = (SU2.sym h).char := rfl

@[simp] theorem dim_sym : (sym h).dim = h + 1 := by simp [sym]

@[simp] theorem simple_sym : (sym h).Simple := by
  simp [sym, SU2.simple_sym]

@[simp] theorem sym_ne_zero : sym h ≠ 0 := (simple_sym _).ne_zero

theorem sym_injective : Function.Injective sym := by
  intro h j e
  simpa using congrArg dim e

@[simp] theorem sym_inj : sym h = sym j ↔ h = j := sym_injective.eq_iff

theorem Simple.exists_sym {Y : Param SU2} (hy : Y.Simple) : ∃ h, Y = sym h := by
  obtain ⟨h, he, -⟩ := SU2.exists_sym Y.rep Y.isContinuous_rep hy
  exact ⟨h, ext (Y.char_rep.symm.trans he.char)⟩

@[simp] theorem sym_zero : sym 0 = 1 := by ext; simp

@[simp] theorem dual_sym : (sym h).dual = sym h := by
  obtain ⟨j, hj⟩ := ((simple_dual ..).mpr (simple_sym h)).exists_sym
  have : h = j := by simpa using congrArg dim hj
  exact hj.trans (congrArg _ this.symm)
end

variable {G : Type*} [Group G] [TopologicalSpace G]
  (A B : Param G) (P Q : Param (G × SU2)) (h j : ℕ)

theorem sp_eq_box : A.sp h = A.box (sym h) := rfl

/-- The additive map for `sp`. -/
def spHom : Param G →+ Param (G × SU2) where
  toFun x := x.sp h
  map_zero' := zero_sp ..
  map_add' _ _ := add_sp ..

@[simp] theorem spHom_apply (x : Param G) : (spHom h) x = x.sp h := rfl

@[simp] theorem sum_sp {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).sp h = ∑ i ∈ s, (p i).sp h :=
  map_sum (spHom h) p s

@[simp] theorem multiset_sum_sp (s : Multiset (Param G)) :
    s.sum.sp h = (s.map (·.sp h)).sum :=
  map_multiset_sum (spHom h) s

@[simp] theorem nsmul_sp (n : ℕ) (x : Param G) :
    (n • x).sp h = n • x.sp h :=
  map_nsmul (spHom h) n x

@[simp] theorem simple_sp : (A.sp h).Simple ↔ A.Simple := by simp [sp_eq_box]

@[simp] theorem sp_eq_zero : A.sp h = 0 ↔ A = 0 := by simp [sp_eq_box]

@[simp] theorem sp_inj_left : A.sp h = B.sp h ↔ A = B :=
  box_inj_left _ _ _ (sym_ne_zero _)

@[simp] theorem sp_le_sp_left : A.sp h ≤ B.sp h ↔ A ≤ B :=
  box_le_left _ _ _ (sym_ne_zero _)

theorem Simple.exists_sp {X : Param (G × SU2)} (hx : X.Simple) :
    ∃ (A : Param G) (h : ℕ), A.Simple ∧ X = A.sp h := by
  obtain ⟨A, Y, ha, hy, rfl⟩ := hx.exists_box
  obtain ⟨h, rfl⟩ := hy.exists_sym
  exact ⟨A, h, ha, rfl⟩

theorem sp_zero : A.sp 0 = A.comp (.fst ..) := by
  rw [sp_eq_box, sym_zero, box_one]

@[simp] theorem one_sp_zero : (1 : Param G).sp 0 = 1 := by simp [sp_zero]

@[simp] theorem dual_sp [ContinuousInv G] : (A.sp h).dual = A.dual.sp h := by
  simp [sp_eq_box]

theorem homDim_sp_sp :
    (A.sp h).homDim (B.sp j) = if h = j then A.homDim B else 0 := by
  classical
  simp [sp_eq_box, homDim_box, (simple_sym h).homDim (simple_sym j)]

theorem spLabelling :
    Labelling (fun b : Param G × ℕ => b.1.sp b.2) (fun b => b.1.Simple) where
  simple := (simple_sp ..).mpr
  inj := by
    rintro ⟨A, h⟩ ⟨B, j⟩ (ha : A.Simple) _ (e : A.box (sym h) = B.box (sym j))
    obtain ⟨rfl, he⟩ := (ha.box_inj (simple_sym h)).mp e
    rw [sym_injective he]
  surj hx := by
    obtain ⟨A, h, ha, rfl⟩ := hx.exists_sp
    exact ⟨(A, h), ha, rfl⟩

/-- Induction on Sp decomposition. -/
@[elab_as_elim]
theorem sp_induction {motive : Param (G × SU2) → Prop} (P : Param (G × SU2))
    (zero : motive 0) (sp : ∀ (A : Param G) h, A.Simple → motive (A.sp h))
    (add : ∀ X Y : Param (G × SU2), motive X → motive Y → motive (X + Y)) : motive P :=
  spLabelling.induction P zero (fun b => sp b.1 b.2) add

@[simp] theorem spFactors_zero : (0 : Param (G × SU2)).spFactors = 0 := spLabelling.decode_zero

@[simp] theorem spFactors_add : (P + Q).spFactors = P.spFactors + Q.spFactors :=
  spLabelling.decode_add P Q

/-- The additive map for `spFactors`. -/
def spFactorsHom : Param (G × SU2) →+ Multiset (Param G × ℕ) where
  toFun x := x.spFactors
  map_zero' := spFactors_zero ..
  map_add' _ _ := spFactors_add ..

@[simp] theorem spFactorsHom_apply (x : Param (G × SU2)) : spFactorsHom x = x.spFactors := rfl

@[simp] theorem spFactors_sum {ι : Type*} (s : Finset ι) (p : ι → Param (G × SU2)) :
    (∑ i ∈ s, p i).spFactors = ∑ i ∈ s, (p i).spFactors :=
  map_sum spFactorsHom p s

@[simp] theorem spFactors_multiset_sum (s : Multiset (Param (G × SU2))) :
    s.sum.spFactors = (s.map (·.spFactors)).sum :=
  map_multiset_sum spFactorsHom s

@[simp] theorem spFactors_nsmul (n : ℕ) (x : Param (G × SU2)) :
    (n • x).spFactors = n • x.spFactors :=
  map_nsmul spFactorsHom n x

theorem spFactors_le_iff : P.spFactors ≤ Q.spFactors ↔ P ≤ Q :=
  spLabelling.decode_le_iff P Q

theorem spFactors_injective : Function.Injective (fun P : Param (G × SU2) => P.spFactors) :=
  spLabelling.decode_injective

theorem map_spFactors :
    P.spFactors.map (fun b => b.1.sp b.2) = P.factors :=
  spLabelling.map_decode P

@[simp] theorem sum_spFactors :
    (P.spFactors.map (fun b => b.1.sp b.2)).sum = P :=
  spLabelling.sum_decode P

theorem spFactors_eq {m : Multiset (Param G × ℕ)} (hv : ∀ b ∈ m, b.1.Simple)
    (h : (m.map (fun b => b.1.sp b.2)).sum = P) : P.spFactors = m :=
  spLabelling.decode_eq P hv h

theorem mem_spFactors {b : (Param G × ℕ)} :
    b ∈ P.spFactors ↔ b.1.Simple ∧ b.1.sp b.2 ≤ P :=
  spLabelling.mem_decode P

theorem count_spFactors [DecidableEq (Param G × ℕ)] (b : (Param G × ℕ)) (hb : b.1.Simple) :
    P.spFactors.count b = (b.1.sp b.2).mult P :=
  spLabelling.count_decode P hb

theorem Simple.spFactors_sp {A : Param G} (ha : A.Simple) :
    (A.sp h).spFactors = {(A, h)} :=
  spLabelling.decode_block (i := (A, h)) ha

theorem spFactors_sp : (A.sp h).spFactors = A.factors.map (fun B => (B, h)) := by
  induction A using simple_induction with
  | zero => simp
  | simple A ha => simp [ha.spFactors_sp, ha.factors]
  | add => simp [*]

theorem lt_dim_of_mem_spFactors {P : Param (G × SU2)} {b : Param G × ℕ}
    (hb : b ∈ P.spFactors) : b.2 < P.dim := by
  obtain ⟨hs, hle⟩ := (P.mem_spFactors).mp hb
  apply lt_of_lt_of_le _ (dim_le hle)
  rw [dim_sp]
  exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hs.dim_pos)

/-! ### Multiplicity operators -/

@[simp] theorem multSp_zero : (0 : Param (G × SU2)).multSp h = 0 := by simp [multSp]

@[simp] theorem multSp_add : (P + Q).multSp h = P.multSp h + Q.multSp h := by simp [multSp]

/-- The additive map for `multSp`. -/
def multSpHom : Param (G × SU2) →+ Param G where
  toFun x := x.multSp h
  map_zero' := multSp_zero ..
  map_add' _ _ := multSp_add ..

@[simp] theorem multSpHom_apply (x : Param (G × SU2)) : (multSpHom h) x = x.multSp h := rfl

@[simp] theorem multSp_sum {ι : Type*} (s : Finset ι) (p : ι → Param (G × SU2)) :
    (∑ i ∈ s, p i).multSp h = ∑ i ∈ s, (p i).multSp h :=
  map_sum (multSpHom h) p s

@[simp] theorem multSp_multiset_sum (s : Multiset (Param (G × SU2))) :
    s.sum.multSp h = (s.map (·.multSp h)).sum :=
  map_multiset_sum (multSpHom h) s

@[simp] theorem multSp_nsmul (n : ℕ) (x : Param (G × SU2)) :
    (n • x).multSp h = n • x.multSp h :=
  map_nsmul (multSpHom h) n x

@[simp] theorem multSp_sp : (A.sp h).multSp j = if h = j then A else 0 := by
  by_cases e : h = j <;> simp [multSp, spFactors_sp, e]

@[simp] theorem multSp_one :
    (1 : Param (G × SU2)).multSp h = if h = 0 then 1 else 0 := by
  rw [← one_sp_zero, multSp_sp]
  simp only [eq_comm]

theorem homDim_sp : (A.sp h).homDim P = A.homDim (P.multSp h) := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp B j _ =>
    rw [homDim_sp_sp, multSp_sp]
    by_cases e : h = j
    · simp [e]
    · simp [e, Ne.symm e]

theorem mult_sp : (A.sp h).mult P = A.mult (P.multSp h) := by
  by_cases ha : A.Simple
  · rw [((simple_sp A h).mpr ha).mult_eq_homDim, ha.mult_eq_homDim, homDim_sp]
  · rw [mult_eq_zero_of_not_simple _ ha,
      mult_eq_zero_of_not_simple _ (mt (simple_sp A h).mp ha)]

theorem multSp_monotone : Monotone (fun P : Param (G × SU2) => P.multSp h) := by
  rintro X Y ⟨Z, rfl⟩
  exact ⟨_, multSp_add ..⟩

theorem le_iff_multSp : P ≤ Q ↔ ∀ h, P.multSp h ≤ Q.multSp h := by
  refine ⟨fun e h => multSp_monotone h e, fun e => (le_iff_mult ..).mpr ?_⟩
  intro X
  by_cases hx : X.Simple
  · obtain ⟨A, h, -, rfl⟩ := hx.exists_sp
    rw [mult_sp, mult_sp]
    exact (le_iff_mult ..).mp (e h) A
  · simp [mult_eq_zero_of_not_simple _ hx]

theorem ext_multSp {P Q : Param (G × SU2)} (e : ∀ h, P.multSp h = Q.multSp h) : P = Q :=
  le_antisymm ((le_iff_multSp ..).mpr (fun h => (e h).le))
    ((le_iff_multSp ..).mpr (fun h => (e h).ge))

theorem sp_le_iff : A.sp h ≤ P ↔ A ≤ P.multSp h := by
  rw [le_iff_multSp]
  refine ⟨fun e => by simpa using e h, fun e j => ?_⟩
  by_cases he : h = j
  · subst j; simpa
  · simp [he]

theorem sp_multSp_le : (P.multSp h).sp h ≤ P :=
  (sp_le_iff ..).mpr le_rfl

theorem sp_inj {A B : Param G} (ha : A ≠ 0) :
    A.sp h = B.sp j ↔ A = B ∧ h = j := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have := congrArg (·.multSp h) e
  by_cases he : j = h
  · simpa [he] using this
  · exact (ha (by simpa [he] using this)).elim

theorem multSp_eq_zero (hge : P.dim ≤ h) : P.multSp h = 0 := by
  by_contra hn
  have he := dim_le (P.sp_multSp_le h)
  rw [dim_sp] at he
  exact Nat.not_succ_le_self h
    (((Nat.le_mul_of_pos_left _ ((dim_pos_iff _).mpr hn)).trans he).trans hge)

theorem multSp_sum_sp (p : ℕ → Param G) (s : Finset ℕ) :
    (∑ j ∈ s, (p j).sp j).multSp h = if h ∈ s then p h else 0 := by
  simp

theorem sum_sp_multSp_of_support (s : Finset ℕ) (hs : ∀ h ∉ s, P.multSp h = 0) :
    ∑ h ∈ s, (P.multSp h).sp h = P := by
  apply ext_multSp
  intro j
  rw [multSp_sum_sp]
  split
  · rfl
  · exact (hs _ ‹_›).symm

theorem sum_range_sp_multSp (n : ℕ) (hn : P.dim ≤ n) :
    ∑ h ∈ Finset.range n, (P.multSp h).sp h = P :=
  sum_sp_multSp_of_support _ _ (fun h hh => P.multSp_eq_zero h
    (hn.trans (le_of_not_gt (mt Finset.mem_range.mpr hh))))

theorem sum_sp_multSp : ∑ h ∈ Finset.range P.dim, (P.multSp h).sp h = P :=
  P.sum_range_sp_multSp _ le_rfl

@[simp] theorem multSp_dual [ContinuousInv G] :
    P.dual.multSp h = (P.multSp h).dual := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => simp; split <;> simp

@[simp] theorem comp_sp_inl : (A.sp h).comp (.inl ..) = (h + 1) • A := by
  rw [sp_eq_box, comp_box_inl, dim_sym]

@[simp] theorem comp_sp_inr : (A.sp h).comp (.inr ..) = A.dim • sym h :=
  comp_box_inr ..

variable {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)

@[simp] theorem comp_sp : (A.sp h).comp (f.prodMap (.id _)) = (A.comp f).sp h := rfl

@[simp] theorem multSp_comp :
    (P.comp (f.prodMap (.id _))).multSp h = (P.multSp h).comp f := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => simp; split <;> simp

theorem sp_zero_mul_sp : A.sp 0 * B.sp h = (A * B).sp h := by
  simp [sp_eq_box, box_mul_box]

theorem multSp_mul : (A.sp 0 * P).multSp h = A * P.multSp h := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [mul_add, *]
  | sp =>
    rw [sp_zero_mul_sp, multSp_sp, multSp_sp]
    split <;> simp

variable [HasTime G] (s : ℂ)

theorem twist_sp : (A.sp h).twist s = (A.twist s).sp h := by
  rw [sp_eq_box, box_twist, sp_eq_box]

@[simp] theorem multSp_twist :
    (P.twist s).multSp h = (P.multSp h).twist s := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp =>
    rw [twist_sp, multSp_sp, multSp_sp]
    split <;> simp

end OAI.NumberTheory.Langlands.Param
