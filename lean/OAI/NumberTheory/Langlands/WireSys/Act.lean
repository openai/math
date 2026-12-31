module

public import OAI.NumberTheory.Langlands.WireSys.Image

/-!
# Right actions on wire systems

Action by embeddings, and action on just a subsystem. The latter also gets a totalized
evaluation function, which can shorten some compatibility statements in applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C]

/-- Right action on a wire system. -/
structure RightAct (S : WireSys C) (G : Type*) [Monoid G] where
  act : G → S.Emb S
  act_one : act 1 = .id S
  act_mul (g h : G) : act (g * h) = (act h).comp (act g)

variable {S : WireSys C}

namespace RightAct

variable {G : Type*} {X : C}

section Monoid
variable [Monoid G]

@[ext] theorem ext {a b : S.RightAct G} (h : ∀ g, a.act g = b.act g) : a = b := by
  have : a.act = b.act := funext h
  cases a; cases b
  cases this
  rfl

variable (a : S.RightAct G)

attribute [simp] act_one

theorem act_one_app (p : S.pred X) : a.act 1 p = p := by
  rw [act_one, Emb.id_app]

theorem act_mul_app (g h : G) (p : S.pred X) :
    a.act (g * h) p = a.act h (a.act g p) := by
  rw [act_mul, Emb.comp_app]

/-- Continuity of the action, expressed on orbit maps. -/
def IsContinuous [TopologicalSpace G] : Prop :=
  ∀ ⦃X⦄ (p : S.pred X), Continuous fun g => a.act g p

/-- Subsystem fixed by specified elements. -/
def fix (s : Set G) : S.Sub :=
  (⨅ g ∈ s, (a.act g).eqLocus (.id S)).copy
    (fun p => ∀ g ∈ s, a.act g p = p)
    (fun _ => by simp only [Sub.mem_iInf, Emb.mem_eqLocus, Emb.id_app])

@[simp] theorem mem_fix {s : Set G} {p : S.pred X} :
    (a.fix s).mem p ↔ ∀ g ∈ s, a.act g p = p := Iff.rfl

/-- Invariance of a subsystem under the action. -/
def Stable (U : S.Sub) : Prop :=
  ∀ g ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → U.mem (a.act g p)

/-- Restrict action to an invariant subsystem. -/
def restrict {U : S.Sub} (h : a.Stable U) : U.sys.RightAct G where
  act g := U.lift ((a.act g).comp U.incl) (fun p => h g (U.incl_mem p))
  act_one := Emb.ext fun _ => U.incl.injective (a.act_one_app _)
  act_mul g k := Emb.ext fun _ => U.incl.injective (a.act_mul_app g k _)

@[simp] theorem incl_restrict {U : S.Sub} (h : a.Stable U)
    (g : G) (p : U.sys.pred X) :
    U.incl ((a.restrict h).act g p) = a.act g (U.incl p) := rfl

variable {H : Type*} [Monoid H]

/-- Action along a homomorphism. -/
def comp (f : H →* G) : S.RightAct H where
  act g := a.act (f g)
  act_one := by rw [map_one, act_one]
  act_mul g k := by rw [map_mul, act_mul]

@[simp] theorem act_comp (f : H →* G) (g : H) :
    (a.comp f).act g = a.act (f g) := rfl

end Monoid

variable [Group G] (a : S.RightAct G)

@[simp] theorem act_act_inv (g : G) (p : S.pred X) :
    a.act g (a.act g⁻¹ p) = p := by
  rw [← act_mul_app, inv_mul_cancel, act_one_app]

@[simp] theorem act_inv_act (g : G) (p : S.pred X) :
    a.act g⁻¹ (a.act g p) = p := by
  rw [← act_mul_app, mul_inv_cancel, act_one_app]

end RightAct

/-- Action defined only on a subsystem (included as data). -/
structure SubRightAct (S : WireSys C) (G : Type*) [Monoid G] where
  sub : S.Sub
  action : sub.sys.RightAct G

namespace SubRightAct

variable {G : Type*} [Monoid G] {X : C} (a : S.SubRightAct G)

/-- Evaluate the action. Returns bottom if applied outside the subsystem. -/
def eval (g : G) (p : S.pred X) : S.pred X := by
  classical
  exact if h : a.sub.mem p then a.sub.incl (a.action.act g ⟨p, h⟩) else ⊥

theorem eval_of_mem (g : G) {p : S.pred X} (hp : a.sub.mem p) :
    a.eval g p = a.sub.incl (a.action.act g ⟨p, hp⟩) :=
  dite_eq_left hp

@[simp] theorem eval_incl (g : G) (p : a.sub.sys.pred X) :
    a.eval g (a.sub.incl p) = a.sub.incl (a.action.act g p) :=
  a.eval_of_mem g (a.sub.incl_mem p)

theorem eval_of_notMem (g : G) {p : S.pred X} (hp : ¬a.sub.mem p) :
    a.eval g p = ⊥ :=
  dite_eq_right hp

@[simp] theorem eval_mem (g : G) (p : S.pred X) : a.sub.mem (a.eval g p) := by
  by_cases h : a.sub.mem p
  · rw [eval_of_mem _ _ h]
    exact a.sub.incl_mem _
  · rw [eval_of_notMem _ _ h]
    exact a.sub.bot

theorem eval_one {p : S.pred X} (hp : a.sub.mem p) : a.eval 1 p = p := by
  erw [eval_of_mem _ _ hp, RightAct.act_one_app]; rfl

@[simp] theorem eval_bot (g : G) : a.eval g (⊥ : S.pred X) = ⊥ := by
  simpa only [RawPP.Hom.app_bot] using a.eval_incl g (⊥ : a.sub.sys.pred X)

theorem eval_mul (g h : G) (p : S.pred X) :
    a.eval (g * h) p = a.eval h (a.eval g p) := by
  by_cases hp : a.sub.mem p
  · erw [eval_of_mem _ _ hp, eval_of_mem _ _ hp, eval_incl, RightAct.act_mul_app]
  · rw [eval_of_notMem _ _ hp, eval_of_notMem _ _ hp, eval_bot]

theorem ext {a b : S.SubRightAct G} (hs : a.sub = b.sub)
    (h : ∀ g {X} (p : S.pred X), a.sub.mem p → a.eval g p = b.eval g p) :
    a = b := by
  obtain ⟨s, a⟩ := a
  obtain ⟨t, b⟩ := b
  change s = t at hs
  subst t
  congr 1
  refine RightAct.ext fun g => Emb.ext fun p => s.incl.injective ?_
  have e := h g (s.incl p) (s.incl_mem p)
  rw [eval_of_mem _ _ (s.incl_mem p), eval_of_mem _ _ (s.incl_mem p)] at e
  exact e

/-- Subsystem fixed by specified elements, as subsystem of the ambient. -/
def fix (s : Set G) : S.Sub :=
  a.sub.incl.image (a.action.fix s)

theorem mem_fix {s : Set G} {p : S.pred X} :
    (a.fix s).mem p ↔ a.sub.mem p ∧ ∀ g ∈ s, a.eval g p = p := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨a.sub.incl_mem q, fun g hg => by rw [eval_incl, hq g hg]⟩
  · rintro ⟨hp, h⟩
    refine ⟨⟨p, hp⟩, fun g hg => a.sub.incl.injective ?_, rfl⟩
    exact (a.eval_of_mem g hp).symm.trans (h g hg)

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
