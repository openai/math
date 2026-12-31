module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pen
import Mathlib.Tactic.Abel

/-!
# Lengths of marker spans
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem card_submodule_pair (A B : Submodule R M) :
    Nat.card A * Nat.card B = Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by
  have h (z : ↥(A ⊔ B)) : ∃ x : A, ∃ y : B, (x:M) + y = z := by
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp z.prop
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, he⟩
  choose x y h using h
  rw [← Nat.card_prod, ← Nat.card_prod]
  symm
  let f (p : ↥(A ⊔ B) × ↥(A ⊓ B)) : A × B :=
    (x p.1 + ⟨p.2,p.2.prop.1⟩, y p.1 - ⟨p.2,p.2.prop.2⟩)
  have sum (p) : ((f p).1:M) + (f p).2 = p.1 := by dsimp [f]; rw [← h]; abel
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨z,t⟩ ⟨z',t'⟩ e
    have : z = z' := Subtype.ext ((sum (z,t)).symm.trans (by rw [e,sum]))
    subst z'
    have : (⟨t,t.prop.1⟩ : A) = ⟨t',t'.prop.1⟩ :=
      add_left_cancel (congrArg Prod.fst e)
    exact Prod.ext rfl (Subtype.ext (congrArg (fun u:A => (u:M)) this))

  · rintro ⟨u,v⟩
    let z : ↥(A ⊔ B) := ⟨u+v, Submodule.mem_sup.mpr ⟨u,u.prop,v,v.prop,rfl⟩⟩
    have hz : (u:M) - x z = y z - (v:M) := by
      have : (u:M) + v = x z + (y z:M) := (h z).symm
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    refine ⟨⟨z, (u:M) - x z, A.sub_mem u.prop (x z).prop, ?_⟩, ?_⟩
    · rw [hz]
      exact B.sub_mem (y z).prop v.prop
    · apply Prod.ext <;> apply Subtype.ext <;> dsimp [f]
      · abel
      · rw [hz]
        abel

abbrev spanLen (A : Submodule R M) := nlen R A

theorem spanLen_pair [Finite M] (A B : Submodule R M) :
    spanLen A + spanLen B = spanLen (A ⊔ B) + spanLen (A ⊓ B) := by
  simp only [spanLen,nlen]
  rw [← add_div, ← add_div, ← Real.log_mul, ← Real.log_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, card_submodule_pair]
  all_goals exact_mod_cast Nat.card_pos.ne'

@[simp] theorem spanLen_bot : spanLen (⊥ : Submodule R M) = 0 := by simp [spanLen,nlen]

theorem spanLen_sup [Finite M] {A B : Submodule R M} (h : Disjoint A B) :
    spanLen (A ⊔ B) = spanLen A + spanLen B := by
  rw [spanLen_pair, h.eq_bot, spanLen_bot, add_zero]

omit [CommRing R] in
theorem log_card_pos (R : Type) [Finite R] [Nontrivial R] : 0 < Real.log (Nat.card R) :=
  Real.log_pos (by exact_mod_cast Finite.one_lt_card)

theorem spanLen_mono [Finite M] [Finite R] [Nontrivial R] {A B : Submodule R M} (h : A ≤ B) :
    spanLen A ≤ spanLen B := by
  apply div_le_div_of_nonneg_right _ (log_card_pos R).le
  apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
  exact_mod_cast Nat.card_le_card_of_injective _ (Submodule.inclusion_injective h)

variable {k : ℕ} {s t : Set (Pen k)} {i : Pen k}

theorem block_mono (h : s ⊆ t) : (block s : Block R k) ≤ block t :=
  fun _ hv i hi => hv i (fun h' => hi (h h'))

theorem block_disjoint (h : Disjoint s t) : Disjoint (block s : Block R k) (block t) := by
  apply Submodule.disjoint_def.mpr
  intro x hs ht
  funext i
  by_cases hi : i ∈ s
  · exact ht _ (Set.disjoint_left.mp h hi)
  exact hs _ hi

@[simp] theorem nib_self (i : Pen k) : nib i i = (1:R) := Pi.single_eq_same ..

@[simp] theorem nib_other {l : Pen k} (h : l ≠ i) : nib i l = (0:R) := Pi.single_eq_of_ne h _

theorem nib_mem (hi : i ∈ s) : (nib i : Ink R k) ∈ block s :=
  fun _ hj => nib_other (fun e => hj (e.symm ▸ hi))

@[simp] theorem span_nib (i : Pen k) : (R ∙ nib i : Block R k) = block {i} := by
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem ..).mpr (nib_mem rfl)) ?_
  intro x hx
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x i, ?_⟩
  funext l
  by_cases h : l = i
  · subst l; simp
  · simp [h, hx l (by simpa)]

theorem spanLen_one [Finite R] [Nontrivial R] {x : Ink R k} (hx : x i = 1) :
    spanLen (R ∙ x) = 1 := by
  have e : R ≃ (R ∙ x) := {
    toFun := fun r => ⟨r • x, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
    invFun := fun y => y.val i
    left_inv := fun _ => by simp [hx]
    right_inv := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [hx] }
  simp [spanLen,nlen, ← Nat.card_congr e, (log_card_pos R).ne']

@[simp] theorem spanLen_axis [Finite R] [Nontrivial R] (i : Pen k) :
    spanLen (block {i} : Block R k) = 1 := by rw [← span_nib]; exact spanLen_one (nib_self _)

@[simp] theorem wav_w (a : WX R k) (i : Fin k) : wav a (.w i) = a i := rfl
@[simp] theorem wav_u (a : WX R k) : wav a .u = 0 := rfl
@[simp] theorem wav_j (a : WX R k) : wav a .j = 0 := rfl
@[simp] theorem wav_z (a : WX R k) : wav a .z = 0 := rfl

@[simp] theorem mark_w (a : WX R k) (u h i) : mark a u h (.w i) = a i := by
  cases h <;> simp [mark]
@[simp] theorem mark_u (a : WX R k) (u h) : mark a u h .u = u := by
  cases h <;> simp [mark]
@[simp] theorem mark_j (a : WX R k) (u h) : mark a u h .j = if h then 1 else 0 := by
  cases h <;> simp [mark]
@[simp] theorem mark_z (a : WX R k) (u h) : mark a u h .z = 1 := by
  cases h <;> simp [mark]

theorem wav_injective : Function.Injective (wav (R:=R) (k:=k)) :=
  fun _ _ e => funext fun i => congrFun e (.w i)

@[simp] theorem spanLen_wav (A : Submodule R (WX R k)) :
    spanLen (A.map wav) = spanLen A := by
  simp only [spanLen,nlen, ← Nat.card_congr (A.equivMapOfInjective wav wav_injective).toEquiv]

theorem disjoint_span {A : Block R k} {v : Ink R k} (hi : ∀ x ∈ A, x i = 0) (hv : v i = 1) :
    Disjoint A (R ∙ v) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx'
  have : r = 0 := by simpa [hv] using hi _ hx
  simp [this]

theorem span_pair_nib (i : Pen k) (x : Ink R k) :
    (R ∙ (nib i + x)) ⊔ block {i} = (R ∙ x) ⊔ block {i} := by
  apply le_antisymm
  all_goals refine sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr ?_) le_sup_right
  · exact Submodule.mem_sup.mpr ⟨x, Submodule.mem_span_singleton_self _, _, nib_mem rfl,
      add_comm ..⟩
  · exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton_self _, _, Submodule.neg_mem _ (nib_mem rfl), by abel⟩

theorem wav_mem {i : Pen k} (hi : i = .z ∨ i = .j) (a : WX R k) :
    wav a ∈ block ({i} : Set (Pen k))ᶜ := by
  simp only [mem_block, Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
  rcases hi with rfl|rfl <;> simp

theorem wav_map_le {i : Pen k} (hi : i = .z ∨ i = .j) (A : Submodule R (WX R k)) :
    A.map wav ≤ block ({i} : Set (Pen k))ᶜ := by
  rintro _ ⟨x,_,rfl⟩
  exact wav_mem hi x

theorem block_insert (i : Pen k) (s : Set (Pen k)) :
    block (insert i s) = (block {i} : Block R k) ⊔ block s := by
  refine le_antisymm ?_ (sup_le (block_mono (by simp)) (block_mono (by simp)))
  intro x hx
  refine Submodule.mem_sup.mpr ⟨x i • nib i, Submodule.smul_mem _ _ (nib_mem rfl),
    x - x i • nib i, ?_, by abel⟩
  intro l hl
  by_cases h : l = i
  · simp [h]
  · simp [h, hx l (by simp [h,hl])]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
