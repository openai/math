module

public import OAI.NumberTheory.Langlands.PagesBasic

/-!
# Realizing a chain of readings

`Page.ofSteps`: specify an encoding by giving a chain of prefix partitions and, at
each step, a way of encoding the increment. For nested balanced partitions an increment
always exists (`Partn.step`).

`Reading.chainPage`: code a chain exactly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω ι : Type}

namespace Partn

/-- Unconstrained letter changing one partition into another. -/
structure Step (p q : Partn Ω) where
  Letter : Type
  see : Ω → Letter
  gain (x y : Ω) : q.same x y ↔ p.same x y ∧ see x = see y
  free (x : Ω) (a : Letter) : ∃ y, p.same x y ∧ see y = a

section
variable {p q : Partn Ω}

/-- Map of labels under refinement. -/
def forget (h : p ≤ q) : q.Label → p.Label :=
  descend p.label (by simpa using h)

@[simp] theorem forget_label (h : p ≤ q) (x) : forget h (q.label x) = p.label x := rfl

theorem step_nonempty [Finite Ω] [Nonempty Ω] (hp : p.Balanced) (hq : q.Balanced)
    (h : p ≤ q) : Nonempty (Step p q) := by
  let d := p.size / q.size
  let F := fun i => {j | forget h j = i}
  let s := Partn.splitOfCard hq.fiber_eq
  have card (i) : Nat.card (F i) = d := by
    have hf (x : Ω) :
        x ∈ p.fiber i ↔ s x ∈ (F i ×ˢ Set.univ) := by simp [F, s]
    have hcard := Nat.card_congr (Equiv.subtypeEquiv s hf)
    have : p.size = (F i).ncard * q.size := by
      change Nat.card (p.fiber i) = Nat.card (F i ×ˢ Set.univ) at hcard
      rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_prod, Set.ncard_univ,
          hp.fiber_eq, Nat.card_fin] at hcard
    dsimp only [d]
    rw [this, Nat.mul_div_cancel _ hq.size_pos, Nat.card_coe_set_eq]
  let e : q.Label ≃ p.Label × Fin d :=
    (Equiv.sigmaFiberEquiv (forget h)).symm.trans
      ((Equiv.sigmaCongrRight fun i => Finite.equivFinOfCardEq (card i)).trans
        (Equiv.sigmaEquivProd _ _))
  have ef (x) : (e (q.label x)).1 = p.label x := rfl
  refine ⟨⟨_, fun x => (e (q.label x)).2, ?_, ?_⟩⟩
  · intro x y
    rw [← label_eq, ← e.injective.eq_iff, Prod.ext_iff, ef, ef, label_eq]
  · intro x a
    obtain ⟨j, hj⟩ := e.surjective (p.label x, a)
    obtain ⟨y, rfl⟩ := q.label_surjective j
    exact ⟨y, by rw [← label_eq, ← ef y, hj], congrArg Prod.snd hj⟩

/-- Arbitrary choice for an incremental digit. -/
def step [Finite Ω] [Nonempty Ω] (hp : p.Balanced) (hq : q.Balanced)
    (h : p ≤ q) : Step p q := Classical.choice (step_nonempty hp hq h)

end

variable [LinearOrder ι]

/-- Joint partition for preceding positions. -/
def prior (p : ι → Partn Ω) (i : ι) : Partn Ω := ⨆ j, ⨆ _ : j < i, p j

@[simp] theorem same_prior (p : ι → Partn Ω) (i) (x y) :
    (prior p i).same x y ↔ ∀ j < i, (p j).same x y := by simp [prior]

theorem prior_le (p : ι → Partn Ω) (hp : Monotone p) (i) : prior p i ≤ p i :=
  iSup_le fun _ => iSup_le fun hj => hp hj.le

theorem prior_balanced [Finite ι] (p : ι → Partn Ω) (hp : Monotone p)
    (hb : ∀ i, (p i).Balanced) (i) : (prior p i).Balanced := by
  by_cases h : (Set.Iio i).Nonempty
  · obtain ⟨j, hj, hj'⟩ := (Set.toFinite _).exists_maximalFor id _ h
    suffices prior p i = p j by rw [this]; exact hb j
    refine le_antisymm (iSup_le fun k => iSup_le fun hk => hp ?_) (le_iSup₂_of_le j hj le_rfl)
    exact (le_total k j).elim id (fun hz => hj' hk hz)
  · suffices prior p i = ⊥ by rw [this]; exact balanced_bot
    exact le_bot_iff.mp (iSup_le fun j => iSup_le fun hj => (h ⟨j, hj⟩).elim)

end Partn

namespace Page
variable [LinearOrder ι] [Finite ι] (p : ι → Partn Ω)
  (st : ∀ i, Partn.Step (Partn.prior p i) (p i))

private theorem step_same (x y) (i) :
    (p i).same x y ↔ ∀ j ≤ i, (st j).see x = (st j).see y := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [(st i).gain, Partn.same_prior]
    constructor
    · rintro ⟨h,h'⟩ j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact h'
      · exact ((st j).gain ..).mp (h j hj) |>.2
    intro h
    exact ⟨fun j hj => (ih j hj).mpr (fun _ hk => h _ (hk.trans hj.le)), h i le_rfl⟩

variable [Nonempty Ω]

theorem step_bijective (ht : (⨆ i, p i) = ⊤) :
    Function.Bijective (fun x i => (st i).see x) := by
  constructor
  · intro x y h
    rw [← Partn.same_top, ← ht, Partn.same_iSup]
    exact fun i => (step_same p st x y i).mpr (fun j _ => congrFun h j)
  · intro a
    have h (s : Finset ι) : ∃ x, ∀ i ∈ s, (st i).see x = a i := by
      induction s using Finset.induction_on_max with
      | empty => simp
      | insert j s hj ih =>
        obtain ⟨x, hx⟩ := ih
        obtain ⟨y, hy, hy'⟩ := (st j).free x (a j)
        refine ⟨y, ?_⟩
        rw [Partn.same_prior] at hy
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hy'
        rw [← hx i hi]
        exact (((st i).gain ..).mp (hy i (hj i hi))).2.symm
    let := Fintype.ofFinite ι
    obtain ⟨x, hx⟩ := h Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩

def ofSteps (ht : (⨆ i, p i) = ⊤) : Page Ω ι where
  Letter i := (st i).Letter
  enc := Equiv.ofBijective _ (step_bijective p st ht)

theorem enc_ofSteps (ht) (x i) : (ofSteps p st ht).enc x i = (st i).see x := rfl

theorem part_Iic_ofSteps (ht) (i) : (ofSteps p st ht).part (Set.Iic i) = p i := by
  ext
  rw [same_part]
  exact (step_same ..).symm

end Page

namespace Reading

variable [Finite Ω] [Nonempty Ω] [LinearOrder ι] [Finite ι] (r : ι → Reading Ω)

/-- Code a chain of balanced partitions with one digit per increment. -/
def chainPage (hm : Monotone r) (ht : (⨆ i, (r i).part) = ⊤) : Page Ω ι :=
  Page.ofSteps (fun i => (r i).part)
    (fun i => Partn.step (Partn.prior_balanced _ hm (fun j => (r j).balanced) i)
      (r i).balanced (Partn.prior_le _ hm i)) ht

theorem part_Iic_chainPage (hm ht) (i) :
    (chainPage r hm ht).part (Set.Iic i) = (r i).part :=
  Page.part_Iic_ofSteps ..

theorem read_Iic_chainPage (hm ht) (i) :
    (chainPage r hm ht).read (Set.Iic i) = r i :=
  Reading.ext (part_Iic_chainPage ..)

/-- Realize nested readings on the same page. -/
theorem exists_page_pair {u v : Reading Ω} (h : u ≤ v) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (s t : Set ι),
      s ⊆ t ∧ u = p.read s ∧ v = p.read t := by
  let r : Fin 3 → Reading Ω := ![u, v, ⊤]
  have hm : Monotone r := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact le_top
    · contradiction
    · exact le_rfl
    · exact le_top
    · contradiction
    · contradiction
    · exact le_rfl
  have ht : (⨆ i, (r i).part) = ⊤ := by
    apply top_unique
    exact le_iSup_of_le 2 le_rfl
  exact ⟨_, inferInstance, chainPage r hm ht, _, _,
    Set.Iic_subset_Iic.mpr (show (0 : Fin 3) ≤ 1 by decide),
    (read_Iic_chainPage r hm ht 0).symm, (read_Iic_chainPage r hm ht 1).symm⟩

end Reading

end OAI.NumberTheory.Langlands
