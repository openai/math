import OAI.CategoryTheory.DG.SlotProjections

/-!
Finite sets of slots and their restriction and decomposition along maps of indexing objects.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J}

structure SlotSystem (J : Type u) [Category.{v} J] [HasProjections J] where
  slotsAt (x : J) : Type
  loc {x y : J} (f : x ⟶ y) : slotsAt x → Option (slotsAt y)
  loc_id {x : J} (s : slotsAt x) : loc (𝟙 _) s = some s
  loc_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (s : slotsAt x) :
    loc (f ≫ g) s = (loc f s).bind (loc g)
  active {x y : J} {f : x ⟶ y} : Active f → ∀ s, ∃ t, loc f s = some t
  projects {x y : J} {p : x ⟶ y} : Projects p → ∀ t, ∃! s, loc p s = some t
  cuts {x a b : J} {p : x ⟶ a} {q : x ⟶ b} :
    Cuts p q → ∀ s, (loc p s = none ↔ loc q s ≠ none)
  empty_of_empty {x : J} : IsEmpty (Slot x) → IsEmpty (slotsAt x)

namespace SlotSystem
variable (L : SlotSystem J)

def targetSlot {f : x ⟶ y} (hf : Active f) (s : L.slotsAt x) : L.slotsAt y :=
  (L.active hf s).choose

theorem loc_active {f : x ⟶ y} (hf : Active f) (s : L.slotsAt x) :
    L.loc f s = some (L.targetSlot hf s) :=
  (L.active hf s).choose_spec

@[simp] theorem targetSlot_id (s : L.slotsAt x) : L.targetSlot (Active.id x) s = s := by
  simpa [L.loc_id] using (L.loc_active (Active.id x) s).symm

theorem targetSlot_comp {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g)
    (s : L.slotsAt x) :
    L.targetSlot (hf.comp hg) s = L.targetSlot hg (L.targetSlot hf s) := by
  simpa [L.loc_comp, L.loc_active hf, L.loc_active hg] using
    (L.loc_active (hf.comp hg) s).symm

def sourceSlot {p : x ⟶ y} (hp : Projects p) (t : L.slotsAt y) : L.slotsAt x :=
  (L.projects hp t).exists.choose

@[simp] theorem loc_sourceSlot {p : x ⟶ y} (hp : Projects p) (t : L.slotsAt y) :
    L.loc p (L.sourceSlot hp t) = some t :=
  (L.projects hp t).exists.choose_spec

theorem loc_projects {p : x ⟶ y} (hp : Projects p) (s : L.slotsAt x) (t : L.slotsAt y) :
    L.loc p s = some t ↔ s = L.sourceSlot hp t :=
  ⟨fun e => (L.projects hp t).unique e (L.loc_sourceSlot hp t), by rintro rfl; simp⟩

theorem sourceSlot_injective {p : x ⟶ y} (hp : Projects p) :
    Function.Injective (L.sourceSlot hp) := by
  intro _ _ e
  simpa using congrArg (L.loc p) e

@[simp] theorem sourceSlot_id (s : L.slotsAt x) : L.sourceSlot (Projects.id_mem x) s = s :=
  ((L.loc_projects _ _ _).mp (L.loc_id s)).symm

theorem sourceSlot_comp {p : x ⟶ y} {q : y ⟶ z} (hp : Projects p) (hq : Projects q)
    (t : L.slotsAt z) :
    L.sourceSlot (Projects.comp_mem p q hp hq) t = L.sourceSlot hp (L.sourceSlot hq t) := by
  symm; apply (L.loc_projects ..).mp
  simp [L.loc_comp]

theorem square {f : x ⟶ y} {p : x ⟶ a} {q : y ⟶ b} {g : a ⟶ b}
    (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q)
    (e : f ≫ q = p ≫ g) (s : L.slotsAt a) :
    L.targetSlot hf (L.sourceSlot hp s) = L.sourceSlot hq (L.targetSlot hg s) := by
  rw [← L.loc_projects hq]
  simpa [L.loc_comp, L.loc_active hf, L.loc_active hg] using
    congrArg (fun u => L.loc u (L.sourceSlot hp s)) e

variable {p : x ⟶ a} {q : x ⟶ b}

theorem disjoint (c : Cuts p q) (s : L.slotsAt a) : L.loc q (L.sourceSlot c.fst s) = none :=
  (L.cuts c.flip _).mpr (by simp)

def sum (c : Cuts p q) : (L.slotsAt a ⊕ L.slotsAt b) ≃ L.slotsAt x :=
  Equiv.ofBijective (Sum.elim (L.sourceSlot c.fst) (L.sourceSlot c.snd)) (by
    constructor
    · have h (s : L.slotsAt a) (t : L.slotsAt b) : L.sourceSlot c.fst s ≠ L.sourceSlot c.snd t := by
        intro e
        have := L.disjoint c s
        rw [e, L.loc_sourceSlot] at this
        cases this
      rintro (s|s) (t|t) e
      · exact congrArg _ (L.sourceSlot_injective c.fst e)
      · exact False.elim (h _ _ e)
      · exact False.elim (h _ _ e.symm)
      · exact congrArg _ (L.sourceSlot_injective c.snd e)
    · intro s
      cases e : L.loc p s with
      | some t => exact ⟨.inl t, ((L.loc_projects c.fst _ _).mp e).symm⟩
      | none =>
        cases h : L.loc q s with
        | none => exact False.elim ((L.cuts c s).mp e h)
        | some t => exact ⟨.inr t, ((L.loc_projects c.snd _ _).mp h).symm⟩)

@[simp] theorem sum_inl (c : Cuts p q) (s : L.slotsAt a) :
    L.sum c (.inl s) = L.sourceSlot c.fst s := rfl

@[simp] theorem sum_inr (c : Cuts p q) (s : L.slotsAt b) :
    L.sum c (.inr s) = L.sourceSlot c.snd s := rfl

variable {G : Type}

abbrev pull {f : x ⟶ y} (hf : Active f) (g : L.slotsAt y → G) : L.slotsAt x → G :=
  fun i => g (L.targetSlot hf i)

abbrev part (hp : Projects p) (g : L.slotsAt x → G) : L.slotsAt a → G :=
  fun i => g (L.sourceSlot hp i)

def parts (c : Cuts p q) :
    (L.slotsAt x → G) ≃ (L.slotsAt a → G) × (L.slotsAt b → G) where
  toFun g := (L.part c.fst g, L.part c.snd g)
  invFun z i := Sum.elim z.1 z.2 ((L.sum c).symm i)
  left_inv g := by
    funext i
    obtain ⟨j, rfl⟩ := (L.sum c).surjective i
    dsimp only
    rw [Equiv.symm_apply_apply]; cases j <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      dsimp [part]
      rw [← L.sum_inl c, Equiv.symm_apply_apply]; rfl
    · funext i
      dsimp [part]
      rw [← L.sum_inr c, Equiv.symm_apply_apply]; rfl

def slots (J : Type u) [Category.{v} J] [HasProjections J] : SlotSystem J where
  slotsAt := Slot
  loc := slotMap
  loc_id := slotMap_id
  loc_comp := slotMap_comp
  active h := h
  projects h := HasProjections.proj_inert h
  cuts := by
    intro _ _ _ p q c s
    have : s ∈ live q ↔ s ∉ live p := by rw [c.compl]; rfl
    simp only [live, Set.mem_ofPred_eq] at this
    cases h : slotMap p s <;> cases e : slotMap q s <;> simp_all
  empty_of_empty h := h

end SlotSystem

end

end OAI.RepresentationTheory.Graded
