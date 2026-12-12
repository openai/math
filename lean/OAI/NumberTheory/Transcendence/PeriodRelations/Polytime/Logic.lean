module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Computation

/-!
# The logic's basic deduction rules; foundation for tactics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v

variable {s t : Shape}

theorem Plot.reindex (f : PWord → R s) {r : PWord → PWord} (hr : Quick r)
    (hf : Plot s f) : Plot s (f ∘ r) := by
  induction s with
  | word => exact Quick.comp hf hr
  | frozen =>
    exact ⟨hf.1.subset (Set.range_comp_subset_range _ _), fun g => Quick.comp (hf.2 g) hr⟩
  | both _ _ ih jh => exact ⟨ih _ hf.1, jh _ hf.2⟩
  | arr => exact fun _ h => hf _ (Quick.comp hr h)

theorem Plot.branch {b : PWord → PWord} (hb : Quick b) {f g : PWord → R s}
    (hf : Plot s f) (hg : Plot s g) :
    Plot s (fun i => if b i = .nil then f i else g i) := by
  induction s generalizing b with
  | word =>
    change Quick _
    convert! Quick.cond (f := fun i => ULift.down (f i)) (g := fun i => ULift.down (g i)) hb hf hg using 1
    funext i
    dsimp only
    split <;> rfl
  | frozen =>
    refine ⟨(hf.1.union hg.1).subset ?_, fun k => ?_⟩
    · rintro _ ⟨i,rfl⟩
      dsimp only
      split
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · convert! Quick.cond hb (hf.2 k) (hg.2 k) using 1
      funext i
      dsimp only
      split <;> rfl
  | both s t ih jh =>
    constructor
    · change Plot s _
      convert! ih hb hf.1 hg.1 using 1
      apply iff_of_eq
      apply congrArg (Plot s)
      funext i
      dsimp only
      by_cases h : b i = .nil <;> simp [h]
    · change Plot t _
      convert! jh hb hf.2 hg.2 using 1
      apply iff_of_eq
      apply congrArg (Plot t)
      funext i
      dsimp only
      by_cases h : b i = .nil <;> simp [h]
  | arr _ t _ jh =>
    intro r hr x hx
    change Plot t _
    convert! jh (Quick.comp hb hr) (hf r hr x hx) (hg r hr x hx) using 1
    apply iff_of_eq
    apply congrArg (Plot t)
    funext i
    simp only [Function.comp_apply]
    by_cases h : b (r i) = .nil <;> simp [h]

def blank : (s : Shape) → R s
| .word => ULift.up PWord.nil
| .frozen => (⟨PUnit, .unit⟩ : Key)
| .both s t => (blank s, blank t)
| .arr _ t => fun _ => blank t

theorem Plot.fixed_key (k : Key) : Plot sₚ (fun _ => k) :=
  ⟨(Set.finite_singleton k).subset (by rintro _ ⟨_,rfl⟩; exact rfl), fun _ => Quick.const _⟩

theorem blank_plot : Plot s (fun _ => blank s) := by
  induction s with
  | word => exact Quick.const _
  | frozen => exact Plot.fixed_key _
  | both _ _ ih jh =>
    simp only [blank]
    exact ⟨ih,jh⟩
  | arr _ _ _ jh =>
    simp only [blank]
    exact fun _ _ _ _ => jh

theorem Plot.freeze {k : PWord → R sₚ} (hk : Plot sₚ k)
    (f : R sₚ → PWord → R s) (hf : ∀ j, Plot s (f j)) :
    Plot s (fun i => f (k i) i) := by
  classical
  suffices ∀ u : Set (R sₚ), u.Finite → Plot s (fun i => if k i ∈ u then f (k i) i else blank s) by
    simpa only [Set.mem_range_self, ↓reduceIte] using this _ hk.1
  intro u hu
  induction u, hu using Set.Finite.induction_on with
  | empty =>
    simp only [Set.notMem_empty, ↓reduceIte]
    exact blank_plot
  | @insert j u _ _ ih =>
    have hb := hk.2 (fun j' => if j' = j then PWord.nil else .pair .nil .nil)
    convert! Plot.branch hb (hf j) ih using 1
    funext i
    by_cases h : k i = j
    · subst j
      simp
      exact fun h => (h rfl).elim
    · simp [h]
      exact fun e => (h e).elim

/-- A morphism of shapes. -/
structure Prog (s t : Shape) where
  run : R s → R t
  plot : ∀ f, Plot s f → Plot t (fun i => run (f i))

namespace Prog

variable {e : Shape}

def id (s) : Prog s s := ⟨fun x => x, fun _ h => h⟩

def abort (e s) : Prog e s := ⟨fun _ => blank s, fun _ _ => blank_plot⟩

def word (e) (w : PWord) : Prog e wₚ := ⟨fun _ => ULift.up w, fun _ _ => Quick.const _⟩
def num (e) (n : ℕ) : Prog e wₚ := word e (PWord.unary n)

def comp (a : Prog s t) (b : Prog e s) : Prog e t :=
  ⟨fun x => a.run (b.run x), fun _ h => a.plot _ (b.plot _ h)⟩

def pair (e s t) (a : Prog e s) (b : Prog e t) : Prog e (s ⊗ₚ t) :=
  ⟨fun x => (a.run x, b.run x), fun _ h => ⟨a.plot _ h, b.plot _ h⟩⟩

def fst (e s t) (a : Prog e (s ⊗ₚ t)) : Prog e s :=
  ⟨fun x => (a.run x).1, fun _ h => (a.plot _ h).1⟩

def snd (e s t) (a : Prog e (s ⊗ₚ t)) : Prog e t :=
  ⟨fun x => (a.run x).2, fun _ h => (a.plot _ h).2⟩

def lam (e s t) (a : Prog (e ⊗ₚ s) t) : Prog e (s ⇒ₚ t) :=
  ⟨fun x y => a.run (x,y), fun _ h _ hr _ hy => a.plot _ ⟨Plot.reindex _ hr h, hy⟩⟩

def app (e s t) (a : Prog e (s ⇒ₚ t)) (b : Prog e s) : Prog e t :=
  ⟨fun x => ((show _ → _ from a.run x) (b.run x)),
   fun _ h => a.plot _ h _ Quick.identity _ (b.plot _ h)⟩

def here (e s) : Prog (e ⊗ₚ s) s := snd _ _ _ (id _)

def lift (e s t) (a : Prog e s) : Prog (e ⊗ₚ t) s :=
  ⟨fun x => a.run x.1, fun _ h => a.plot _ h.1⟩

def pack (e) (a b : Prog e wₚ) : Prog e wₚ :=
  ⟨fun x => ULift.up (PWord.pair (ULift.down (a.run x)) (ULift.down (b.run x))),
   fun _ h => Quick.pair (a.plot _ h) (b.plot _ h)⟩

def pleft (e) (a : Prog e wₚ) : Prog e wₚ :=
  ⟨fun x => ULift.up (PWord.left (ULift.down (a.run x))),
   fun _ h => Quick.comp Quick.left (a.plot _ h)⟩

def pright (e) (a : Prog e wₚ) : Prog e wₚ :=
  ⟨fun x => ULift.up (PWord.right (ULift.down (a.run x))),
   fun _ h => Quick.comp Quick.right (a.plot _ h)⟩

def cases (e s) (test : Prog e wₚ) (a b : Prog e s) : Prog e s :=
  ⟨fun x => if ULift.down (test.run x) = PWord.nil then b.run x else a.run x,
   fun _ h => Plot.branch (test.plot _ h) (b.plot _ h) (a.plot _ h)⟩

end Prog

def envNil : R wₚ := ULift.up PWord.nil
def envMore (e s) (x : R e) (y : R s) : R (e ⊗ₚ s) := (x,y)

/-- Internal tactic goal, s and x environment shape and value,
p uniform algorithm hole. -/
structure Runs (e s) (x : R e) (p : Prog e s) (A : PTask s) : Prop where
  proof : A.solves (p.run x)

theorem runs_can (s) (A : PTask s) (p : Prog wₚ s)
    (h : Runs wₚ s envNil p A) : CanPT A :=
  ⟨p.run envNil, p.plot _ (Quick.const _), h.proof⟩

namespace Ev

def obtainCan (e s) (A : PTask s) (h : CanPT A) : Prog e s :=
  ⟨fun _ => h.choose, fun _ _ => h.choose_spec.1⟩

theorem can (e s) (x) (A : PTask s) (h : CanPT A) :
    A.solves ((obtainCan e s A h).run x) := h.choose_spec.2

theorem lift (e s t) (x : R e) (y : R t) (p : Prog e s) (A : PTask s)
    (h : A.solves (p.run x)) :
    A.solves ((Prog.lift _ _ _ p).run (envMore _ _ x y)) := h

theorem apply (e s t) (x) (p) (q) (A : PTask s) (B : PTask t)
    (h : (A ⟶ₚ B).solves (Prog.run p x)) (g : A.solves (Prog.run q x)) :
    B.solves ((Prog.app e s t p q).run x) := h _ g

theorem lam (e s t) (x) (p) (A : PTask s) (B : PTask t)
    (h : ∀ y, Runs _ _ (envMore _ _ x y) (Prog.here _ _) A →
      B.solves (Prog.run p (envMore _ _ x y))) :
    (A ⟶ₚ B).solves ((Prog.lam e s t p).run x) :=
  fun y g => h y ⟨g⟩

theorem pair (e s t) (x) (p q) (A : PTask s) (B : PTask t)
    (h : A.solves (Prog.run p x)) (g : B.solves (Prog.run q x)) :
    (A ∧ₚ B).solves ((Prog.pair e s t p q).run x) := ⟨h,g⟩

theorem fst (e s t) (x) (p) (A : PTask s) (B : PTask t)
    (h : (A ∧ₚ B).solves (Prog.run p x)) :
    A.solves ((Prog.fst e s t p).run x) := h.1

theorem snd (e s t) (x) (p) (A : PTask s) (B : PTask t)
    (h : (A ∧ₚ B).solves (Prog.run p x)) :
    B.solves ((Prog.snd e s t p).run x) := h.2

theorem pack (e) (x) (p q) (A B : PTask wₚ)
    (h : A.solves (Prog.run p x)) (g : B.solves (Prog.run q x)) :
    (A ⋏ₚ B).solves ((Prog.pack e p q).run x) :=
  ⟨_,_,h,g,rfl⟩

theorem pleft (e) (x) (p) (A B : PTask wₚ)
    (h : (A ⋏ₚ B).solves (Prog.run p x)) :
    A.solves ((Prog.pleft e p).run x) := by
  obtain ⟨a,b,ha,_,hab⟩ := h
  change A.accepts (PWord.left (ULift.down (p.run x)))
  rw [hab]; exact ha

theorem pright (e) (x) (p) (A B : PTask wₚ)
    (h : (A ⋏ₚ B).solves (Prog.run p x)) :
    B.solves ((Prog.pright e p).run x) := by
  obtain ⟨a,b,_,hb,hab⟩ := h
  change B.accepts (PWord.right (ULift.down (p.run x)))
  rw [hab]; exact hb

theorem ensure (e s) (x) (p : Prog e s) (P : Prop) (A : PTask s)
    (h : A.solves (p.run x)) (hP : P) :
    (Ensure P A).solves (p.run x) := ⟨hP,h⟩

theorem someEv (e s) (x) (p : Prog e s) (α : Sort u) (A : α → PTask s)
    (a : α) (h : (A a).solves (p.run x)) :
    (SomeP A).solves (p.run x) := ⟨a,h⟩

theorem abort (e s) (x) (A : PTask s) (h : False) :
    A.solves ((Prog.abort e s).run x) := h.elim

theorem num (e) (x) (n : ℕ) : (Get n).solves ((Prog.num e n).run x) := rfl

theorem yes (e) (x) (P : Prop) (h : P) :
    (Get P).solves ((Prog.num e 1).run x) := by
  classical
  change (Get (decide P)).solves _
  rw [decide_eq_true h]
  exact num ..

theorem no (e) (x) (P : Prop) (h : ¬P) :
    (Get P).solves ((Prog.num e 0).run x) := by
  classical
  change (Get (decide P)).solves _
  rw [decide_eq_false h]
  exact num ..

theorem cases (e s) (x) (test p q) (P : Prop) (A : PTask s)
    (ht : (Get P).solves (Prog.run test x))
    (hp : P → A.solves (Prog.run p x))
    (hq : ¬P → A.solves (Prog.run q x)) :
    A.solves ((Prog.cases e s test p q).run x) := by
  classical
  change ULift.down (test.run x) = PWord.unary (decide P).toNat at ht
  change A.solves (if ULift.down (test.run x) = PWord.nil then _ else _)
  rw [ht]
  by_cases h : P
  · rw [decide_eq_true h, ite_eq_right]; exact hp h; decide
  · rw [decide_eq_false h]; exact hq h

theorem unpackSome (e s) (x) (p) (C : Prop) (α : Sort u) (A : α → PTask s)
    (k : ∀ a, Runs e s x p (A a) → C) : Runs e s x p (SomeP A) → C :=
  fun h => Exists.elim h.proof fun a ha => k a ⟨ha⟩

theorem unpackEnsure (e s) (x) (p) (C P : Prop) (A : PTask s)
    (k : P → Runs e s x p A → C) : Runs e s x p (Ensure P A) → C :=
  fun h => k h.proof.1 ⟨h.proof.2⟩

theorem viaVal (e) (x) (p) (α : Sort u) [PRep α] (a b : α)
    (h : Runs e _ x p (Get b)) (eq : b = a) : Runs e _ x p (Get a) :=
  eq ▸ h

end Ev

/-- Static/enumerable finite type package (PT task). -/
def StaticFin (α : Type) [PRep α] :=
  StaticHigh α ∧ₚ EnumP α ∧ₚ EqP α ∧ₚ
    (INPUTP x : α, Static x) ∧ₚ (ALLP x : α, Static x ⟶ₚ Get x)

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
