module

public import OAI.NumberTheory.Langlands.Lens
public import OAI.NumberTheory.Langlands.UltraBasic

/-!
# Cursor representatives

Some conveniences for working with cursors, used in the ultralimit construction
and the transfer of control. Includes raw representatives as in `Lab.Reps`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LabLens.Cursor

open Lab Filter

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
variable {A B C D : Lab K} (a : E.Cursor A) (b : E.Cursor B) (c : E.Cursor C) (d : E.Cursor D)

lemma exists_map (f : Map A B) :
    ∃ fs : (i : I) → Map (a.seq i) (b.seq i), a.Reps b f (fun i => fs i) :=
  (a.map b f).exists_reps

lemma exists_endo (g : Gate A A) :
    ∃ gs : (i : I) → Gate (a.seq i) (a.seq i), a.Reps a g (fun i => gs i) :=
  (a.gate a g).exists_reps (fun _ => .refl _)

namespace Reps

variable {a b c d}

/-- Almost-everywhere gate property. -/
lemma eventually_gate {g : Gate A B} {fs : (i : I) → Map (a.seq i) (b.seq i)}
    (h : a.Reps b g (fun i => fs i)) :
    ∀ᶠ i in F.U.f, ∃ e : Gate (a.seq i) (b.seq i), fs i = e.toMap := by
  filter_upwards [h.bijective_iff.mp g.toEquiv.bijective] with i hi
  exact ⟨⟨Equiv.ofBijective _ hi, (fs i).isMap⟩, rfl⟩


lemma eventually_fun_eq {f g : A → B} {fs gs}
    (hf : a.Reps b f fs) (hg : a.Reps b g gs) (e : ∀ x, f x = g x) :
    ∀ᶠ i in F.U.f, ∀ x, fs i x = gs i x :=
  ((hf.eq_iff hg).mp (funext e)).mono fun _ hi => congrFun hi

lemma eventually_map_eq {f : A → B} {fs gs : (i : I) → Map (a.seq i) (b.seq i)}
    (hf : a.Reps b f (fun i => fs i)) (hg : a.Reps b f (fun i => gs i)) :
    ∀ᶠ i in F.U.f, fs i = gs i :=
  (hf.eventually_fun_eq hg (fun _ => rfl)).mono fun _ hi => Map.ext hi

lemma cls {f : A → B} {fs} (h : a.Reps b f fs) (x) :
    f (a.cls x) = b.cls (fun i => fs i (x i)) :=
  h x

lemma comp {f : A → B} {g : B → C} {fs gs}
    (hg : b.Reps c g gs) (hf : a.Reps b f fs) :
    a.Reps c (fun x => g (f x)) (fun i x => gs i (fs i x)) :=
  Lab.Reps.comp hg hf

lemma pair {f : A → B} {g : A → C} {fs gs}
    (hf : a.Reps b f fs) (hg : a.Reps c g gs) :
    a.Reps (b.prod c) (fun x => (f x, g x)) (fun i x => (fs i x, gs i x)) := by
  intro x
  change (f (a.cls x), g (a.cls x)) = (b.prod c).cls _
  rw [cls_prod, hf.cls, hg.cls]


end Reps

lemma reps_fst : (a.prod b).Reps a Prod.fst (fun _ => Prod.fst) := by
  intro x; change ((a.prod b).cls x).1 = _
  rw [cls_prod]

lemma reps_snd : (a.prod b).Reps b Prod.snd (fun _ => Prod.snd) := by
  intro x; change ((a.prod b).cls x).2 = _
  rw [cls_prod]

lemma reps_swap :
    (a.prod b).Reps (b.prod a) (Gate.swap A B) (fun _ => Gate.swap _ _) :=
  (a.reps_snd b).pair (a.reps_fst b)

lemma reps_assoc :
    ((a.prod b).prod c).Reps (a.prod (b.prod c))
      (Gate.assoc A B C) (fun _ => Gate.assoc _ _ _) :=
  have h := (a.prod b).reps_fst c
  ((a.reps_fst b).comp h).pair (((a.reps_snd b).comp h).pair ((a.prod b).reps_snd c))

variable {a b c d}

lemma Reps.prod {f : A → B} {g : C → D} {fs gs}
    (hf : a.Reps b f fs) (hg : c.Reps d g gs) :
    (a.prod c).Reps (b.prod d) (fun x => (f x.1, g x.2)) (fun i x => (fs i x.1, gs i x.2)) :=
  (hf.comp (a.reps_fst c)).pair (hg.comp (a.reps_snd c))

lemma Reps.eventually_fst {f : A.prod B → A.prod C} {fs}
    (hf : (a.prod b).Reps (a.prod c) f fs) (he : ∀ x, (f x).1 = x.1) :
    ∀ᶠ i in F.U.f, ∀ x, (fs i x).1 = x.1 :=
  ((a.reps_fst c).comp hf).eventually_fun_eq (a.reps_fst b) he

end OAI.NumberTheory.Langlands.LabLens.Cursor
