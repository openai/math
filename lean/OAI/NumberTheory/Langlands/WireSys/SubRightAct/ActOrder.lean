module

public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Actions ordered by extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G H K : Type*} [Monoid G] [Monoid H] [Monoid K] {X : C}

instance : Nonempty (S.SubRightAct G) :=
  ⟨⊤, fun _ => .id _, rfl, fun _ _ => rfl⟩

instance : PartialOrder (S.SubRightAct G) where
  le a b := a.sub ≤ b.sub ∧ ∀ g ⦃X⦄ ⦃p : S.pred X⦄, a.sub.mem p → a.eval g p = b.eval g p
  le_refl _ := ⟨le_rfl, fun _ _ _ _ => rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, fun g _ _ hp => (h.2 g hp).trans (h'.2 g (h.1 hp))⟩
  le_antisymm _ _ h h' := ext (h.1.antisymm h'.1) (fun g _ _ hp => h.2 g hp)

theorem le_iff {a b : S.SubRightAct G} :
    a ≤ b ↔ a.sub ≤ b.sub ∧
      ∀ g ⦃X⦄ ⦃p : S.pred X⦄, a.sub.mem p → a.eval g p = b.eval g p := Iff.rfl

theorem sub_mono : Monotone (sub : S.SubRightAct G → _) :=
  fun _ _ h => h.1

theorem eval_eq_of_le {a b : S.SubRightAct G} (h : a ≤ b) (g : G) {p : S.pred X}
    (hp : a.sub.mem p) : a.eval g p = b.eval g p :=
  h.2 g hp

theorem fix_le (a : S.SubRightAct G) (s : Set G) : a.fix s ≤ a.sub :=
  fun _ _ hp => ((a.mem_fix).mp hp).1

theorem fix_of_le {a b : S.SubRightAct G} (h : a ≤ b) (s : Set G) :
    a.fix s = b.fix s ⊓ a.sub := by
  ext X p
  rw [Sub.mem_inf, mem_fix, mem_fix]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨⟨h.1 hp, fun g hg => (h.2 g hp).symm.trans (he g hg)⟩, hp⟩
  · rintro ⟨⟨_, he⟩, hp⟩
    exact ⟨hp, fun g hg => (h.2 g hp).trans (he g hg)⟩

theorem fix_le_fix {a b : S.SubRightAct G} (h : a ≤ b) (s : Set G) :
    a.fix s ≤ b.fix s := by
  rw [fix_of_le h]
  exact inf_le_left

variable (a : S.SubRightAct G)

/-- Restrict the acting monoid along a homomorphism. -/
@[instance_reducible] def comp (f : H →* G) : S.SubRightAct H :=
  ⟨a.sub, a.action.comp f⟩

@[simp] theorem sub_comp (f : H →* G) : (a.comp f).sub = a.sub := rfl

@[simp] theorem eval_comp (f : H →* G) (g : H) (p : S.pred X) :
    (a.comp f).eval g p = a.eval (f g) p := rfl

theorem comp_comp (f : H →* G) (g : K →* H) : (a.comp f).comp g = a.comp (f.comp g) :=
  rfl

@[simp] theorem comp_id : a.comp (.id G) = a := rfl

theorem comp_mono (f : H →* G) : Monotone (fun a : S.SubRightAct G => a.comp f) :=
  fun _ _ h => ⟨h.1, fun g => h.2 (f g)⟩

theorem comp_le_comp_iff {a b : S.SubRightAct G} (f : H →* G) (hf : Function.Surjective f) :
    a.comp f ≤ b.comp f ↔ a ≤ b := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => comp_mono f h⟩
  intro g X p hp
  obtain ⟨g, rfl⟩ := hf g
  exact h.2 g hp

theorem comp_inj {a b : S.SubRightAct G} (f : H →* G) (hf : Function.Surjective f) :
    a.comp f = b.comp f ↔ a = b := by
  rw [le_antisymm_iff, comp_le_comp_iff _ hf, comp_le_comp_iff _ hf, ← le_antisymm_iff]

theorem fix_comp (f : H →* G) (s : Set H) : (a.comp f).fix s = a.fix (f '' s) := by
  ext X p
  simp only [mem_fix, sub_comp, eval_comp, Set.forall_mem_image]

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
