module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Tableau
public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Terms
public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Fairness

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Tableau

open Effective

universe u
variable {S : Sig.{u}} {Γ : S.Ctx} {i : S.I}

section Scope

/-!
# Semantics of conditions and of rule applications

A condition is the conjunction of a finite number of equations, using
our supplies of variables at each sort. It's **realized** in a structure
if it holds at some valuation.

Key lemmas about `child` (result of adjoining an alternative with fresh
variables):

* When applying a rule, if realized, there's a realized child.
* Given a homomorphism lifting at that rule, if a condition has
  the property that its solutions lift, so do its children.
-/

abbrev Valuation (M : Str S) := ∀ i, NL i → M.X i

variable {M N : Str S}

def push (h : Hom M N) (v : Valuation M) : Valuation N :=
  fun i k => h.f i (v i k)

def ev (v : Valuation M) (i) (t : Word S i) : M.X i :=
  t.eval M v

/-- Truth of a condition at a valuation. -/
def TrueAt (v : Valuation M) (c : Cond S) : Prop :=
  ∀ b ∈ c, b.Holds M v

def Realized (M : Str S) (c : Cond S) : Prop :=
  ∃ v : Valuation M, TrueAt v c

def Lifts (h : Hom M N) (c : Cond S) : Prop :=
  ∀ v, TrueAt v c → ∃ w, TrueAt w c ∧ push h w = v

theorem ev_push (h : Hom M N) (v : Valuation M) (x : Bundle S Γ) :
    x.map (ev (push h v)) = (x.map (ev v)).map h.f := by
  apply Tup.ext
  intro j
  simp only [Tup.get_map, ev]
  exact (h.eval v _).symm

theorem TrueAt.push {v : Valuation M} {c} (hv : TrueAt v c) (h : Hom M N) :
    TrueAt (push h v) c :=
  fun _ ha => h.holds (hv _ ha)

theorem TrueAt.of_sub {v : Valuation M} {c c'} (hv : TrueAt v c) (sub : c' ⊆ c) :
    TrueAt v c' :=
  fun _ ha => hv _ (sub ha)

theorem trueAt_plug (v : Valuation M) (g : Guard S Γ) (x : Bundle S Γ) :
    TrueAt v (plug g x) ↔ M.sat g (x.map (ev v)) := by
  simp [TrueAt, plug, Str.sat, ev]

theorem trueAt_nil (v : Valuation M) : TrueAt v [] := by simp [TrueAt]

theorem trueAt_append (v : Valuation M) (c c') :
    TrueAt v (c ++ c') ↔ TrueAt v c ∧ TrueAt v c' := by
  simp [TrueAt, or_imp, forall_and]

theorem realized_nil (M : Str S) : Realized M [] :=
  ⟨fun _ _ => Classical.ofNonempty, trueAt_nil _⟩

theorem lifts_nil (h : Hom M N) (surj : ∀ i, Function.Surjective (h.f i)) : Lifts h [] := by
  intro v _
  choose w hw using fun i k => surj i (v i k)
  exact ⟨w, trueAt_nil _, by funext i k; exact hw i k⟩

section Support

theorem occ_op {Γ} (f : S.Op Γ i) (x : Bundle S Γ) :
    occ (.op f x) = bundleOcc x := by
  unfold bundleOcc occ
  rw [Term.fold_op]
  exact congrArg (fun F => (List.ofFn F).flatten) (funext (Tup.get_map _ x))

theorem mem_bundleOcc (x : Bundle S Γ) (j) :
    occ (x.get j) ⊆ bundleOcc x := by
  intro k hk
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, hk⟩

theorem ev_congr (t : Word S i) (v w : Valuation M)
    (eq : ∀ k ∈ occ t, v k.1 k.2 = w k.1 k.2) :
    t.eval M v = t.eval M w := by
  induction t using Term.inductionOp with
  | var k => exact eq ⟨_,k⟩ List.mem_cons_self
  | op f x ih =>
    rw [occ_op] at eq
    rw [Term.eval_op, Term.eval_op]
    apply congrArg
    apply Tup.ext
    intro j
    rw [Tup.get_map, Tup.get_map]
    exact ih j fun k hk => eq k (mem_bundleOcc x j hk)

theorem map_ev_congr (x : Bundle S Γ) (v w : Valuation M)
    (eq : ∀ k ∈ bundleOcc x, v k.1 k.2 = w k.1 k.2) :
    x.map (ev v) = x.map (ev w) := by
  apply Tup.ext
  intro j
  rw [Tup.get_map, Tup.get_map]
  exact ev_congr _ v w fun k hk => eq k (mem_bundleOcc x j hk)

theorem TrueAt.congr {v w : Valuation M} {c} (hv : TrueAt v c)
    (eq : ∀ k ∈ condOcc c, v k.1 k.2 = w k.1 k.2) :
    TrueAt w c := by
  rintro ⟨x,y⟩
  intro ha
  have mem : glyphOcc (.eq x y) ⊆ condOcc c :=
    fun _ hk => List.mem_flatMap.mpr ⟨_,ha,hk⟩
  rw [Atom.holds_eq, ← ev_congr x v w, ← ev_congr y v w]
  · exact hv _ ha
  · exact fun k hk => eq k (mem (List.mem_append_right _ hk))
  · exact fun k hk => eq k (mem (List.mem_append_left _ hk))

theorem lt_bound (c : Cond S) (x : Bundle S Γ) (k)
    (hk : k ∈ condOcc c ∨ k ∈ bundleOcc x) :
    k.2.down < bound c x := by
  have aux (m : ℕ) (l : List ℕ) (hm : m ∈ l) : m ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hm with rfl|h
      · exact le_max_left ..
      · exact le_trans (ih h) (le_max_right ..)
  apply aux
  exact List.mem_map.mpr ⟨k,List.mem_append.mpr hk,rfl⟩

end Support

section Fresh

open Classical in
/-- Alterations a valuation at a tuple of fresh variables. -/
def patch (v : Valuation M) (n : ℕ) (x : Tup M.X Γ) : Valuation M :=
  fun i k =>
    if h : ∃ p : Var Γ i, k.down = n + p.ix.val then x.atVar i h.choose else v i k

theorem patch_lt (v : Valuation M) (n) (x : Tup M.X Γ) (i) (k : NL i) (lt : k.down < n) :
    patch v n x i k = v i k := by
  unfold patch
  rw [dite_eq_right]
  rintro ⟨p,e⟩
  omega

theorem patch_fresh (v : Valuation M) (n) (x : Tup M.X Γ) :
    (fresh Γ n).map (ev (patch v n x)) = x := by
  apply Tup.ext
  intro j
  rw [Tup.get_map, fresh, Tup.get_tab, ev, Term.eval_var, patch]
  split
  next h =>
    have e : h.choose = ⟨j,rfl⟩ :=
      Var.ext (Fin.ext (Nat.add_left_cancel h.choose_spec).symm)
    rw [e]
    rfl
  next h => exact (h ⟨⟨j,rfl⟩,rfl⟩).elim

theorem push_patch (h : Hom M N) (v : Valuation M) (n) (x : Tup M.X Γ) :
    push h (patch v n x) = patch (push h v) n (x.map h.f) := by
  funext i k
  simp [push, patch, apply_dite (h.f i)]

theorem patch_self (v : Valuation M) (n) (Γ) :
    patch v n ((fresh Γ n).map (ev v)) = v := by
  funext i k
  unfold patch
  split
  next h =>
    have aux (p : Var Γ i) (e : k.down = n + p.ix.val) :
        ((fresh Γ n).map (ev v)).atVar i p = v i k := by
      obtain ⟨j,rfl⟩ := p
      have eq : k = ⟨n + j.val⟩ := ULift.ext _ _ e
      rw [Tup.atVar_mk, Tup.get_map, fresh, Tup.get_tab, ev, Term.eval_var, eq]
    exact aux _ h.choose_spec
  rfl

end Fresh

section Child

theorem trueAt_child (v : Valuation M) (c) (x : Bundle S Γ) (a : Alt S Γ) :
    TrueAt v (child c x a) ↔
      TrueAt v c ∧ M.sat a.post
        (((fresh a.ctx (bound c x)).map (ev v)).append (x.map (ev v))) := by
  rw [child, trueAt_append, trueAt_plug, Tup.map_append]

theorem patch_child {v : Valuation M} {c} (hv : TrueAt v c)
    (x : Bundle S Γ) (a : Alt S Γ)
    (y : Tup M.X a.ctx) (post : M.sat a.post (y.append (x.map (ev v)))) :
    TrueAt (patch v (bound c x) y) (child c x a) := by
  rw [trueAt_child, patch_fresh]
  constructor
  · exact hv.congr fun k hk => (patch_lt _ _ _ _ _ (lt_bound _ _ k (.inl hk))).symm
  rw [map_ev_congr x _ v fun k hk => patch_lt _ _ _ _ _ (lt_bound _ _ k (.inr hk))]
  exact post

theorem Realized.some_child {c : Cond S} (hc : Realized M c)
    (r : Rule S) (holds : M.Obeys r)
    (x : Bundle S r.ctx) (sub : plug r.pre x ⊆ c) :
    ∃ a, r.alts a ∧ Realized M (child c x a) := by
  obtain ⟨v, hv⟩ := hc
  obtain ⟨a, ha, y, hy⟩ := holds _ ((trueAt_plug _ _ _).mp (hv.of_sub sub))
  exact ⟨a, ha, _, patch_child hv x a y hy⟩

theorem Lifts.child (h : Hom M N) {c} (hc : Lifts h c)
    (r : Rule S) (lifts : h.Lifts r)
    (x : Bundle S r.ctx) (sub : plug r.pre x ⊆ c)
    (a : Alt S r.ctx) (ha : r.alts a) : Lifts h (child c x a) := by
  intro v hv
  obtain ⟨hv', post⟩ := (trueAt_child _ _ _ _).mp hv
  obtain ⟨w, hw, rfl⟩ := hc v hv'
  rw [ev_push h w x] at post
  obtain ⟨z, hz, eq⟩ := lifts _ ((trueAt_plug _ _ _).mp (hw.of_sub sub)) a ha _ post
  refine ⟨_, patch_child hw x a z hz, ?_⟩
  rw [push_patch, eq, patch_self]

end Child

section Logical

private theorem obeys_horn (M : Str S) (g : Guard S Γ) (q : Atom S (Var Γ))
    (h : ∀ x, M.sat g x → q.Holds M x.atVar) :
    M.Obeys (horn g q).rule := by
  intro x hx
  refine ⟨⟨[],[q]⟩, List.mem_cons_self, Tup.nil, ?_⟩
  change M.sat [q] x
  intro a ha
  have : a = q := List.mem_singleton.mp ha
  subst a
  exact h x hx

private theorem lifts_horn (f : Hom M N) (g : Guard S Γ) (q : Atom S (Var Γ))
    (h : M.Obeys (horn g q).rule) :
    f.Lifts (horn g q).rule := by
  intro x hx a ha y _
  rcases List.mem_singleton.mp ha with rfl
  obtain ⟨a',ha',z,hz⟩ := h x hx
  rcases List.mem_singleton.mp ha' with rfl
  exact ⟨z, hz, rfl⟩

theorem logic_sound (M : Str S) : M.Models logic := by
  rintro l (⟨i,rfl⟩|⟨i,rfl⟩|⟨Γ,i,f,rfl⟩)
  · apply obeys_horn
    simp
  · apply obeys_horn
    intro x hx
    simp only [Str.sat_cons, Atom.holds_eq] at hx
    exact hx.1.symm.trans hx.2.1
  · apply obeys_horn
    intro x hx
    rw [Atom.holds_eq, Term.eval_op, Term.eval_op]
    apply congrArg
    apply Tup.ext
    intro j
    rw [Tup.get_map, Tup.get_map]
    exact hx _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem lifts_logic (f : Hom M N) : f.LiftsAll logic := by
  intro l hl
  have h := logic_sound M _ hl
  rcases hl with ⟨i,rfl⟩|⟨i,rfl⟩|⟨Γ,i,r,rfl⟩ <;>
    exact lifts_horn f _ _ h

theorem models_aug {T : Thy S} (h : M.Models T) : M.Models (aug T) :=
  fun l hl => hl.elim (h l) (logic_sound M l)

theorem lifts_aug {T : Thy S} {f : Hom M N} (h : f.LiftsAll T) :
    f.LiftsAll (aug T) :=
  fun l hl => hl.elim (h l) (lifts_logic f l)

end Logical

end Scope

section TermModel

/-!
# Saturation yields a model

An increasing chain of conditions induces a set of facts (= atomic
equations) on terms. Suppose the chain is saturated with respect to all
instances of a rule: when an instance becomes applicable, some conclusion
(one of the alternatives, with witnesses) eventually holds among the facts.

* Saturation w.r.t. equality axioms makes the facts into a congruence;
  we form the structure of terms modulo that congruence.
* This structure obeys any additional rules with respect to which the
  chain is saturated.

This construction doesn't require constraints like local consistency or
satisfiability on the individual conditions.
-/

/-- Inclusion. -/
def inc (c d : Cond S) : Prop := c ⊆ d

/-- Chain. -/
def Increasing (f : ℕ → Cond S) : Prop :=
  ∀ i j, i ≤ j → inc (f i) (f j)

/-- An instance of a rule has been answered. -/
def Answered (c : Cond S) (r : Rule S) (x : Bundle S r.ctx) : Prop :=
  ∃ a, r.alts a ∧ ∃ y, inc (plug a.post (Tup.append y x)) c

/-- Instances eventually answered whenever premises met. -/
def Saturated (f : ℕ → Cond S) (r : Rule S) : Prop :=
  ∀ i x, inc (plug r.pre x) (f i) → ∃ j, Answered (f j) r x

def SaturatedT (f : ℕ → Cond S) (T : Thy S) : Prop :=
  ∀ l, T l → Saturated f l.rule

def FactAt (f : ℕ → Cond S) (b : Glyph S) : Prop :=
  ∃ i, b ∈ f i

theorem inc_refl (c : Cond S) : inc c c := fun _ h => h

theorem inc_trans {c d e : Cond S} (h : inc c d) (k : inc d e) : inc c e :=
  fun _ u => k (h u)

theorem inc_child (c : Cond S) (x : Bundle S Γ) (a : Alt S Γ) :
    inc c (child c x a) :=
  fun _ h => List.mem_append_left _ h

theorem answered_child (c : Cond S) (r : Rule S) (x : Bundle S r.ctx)
    (a : Alt S r.ctx) (ha : r.alts a) :
    Answered (child c x a) r x :=
  ⟨a, ha, fresh a.ctx (bound c x), fun _ h => List.mem_append_right _ h⟩

theorem Increasing.facts {f : ℕ → Cond S} (hf : Increasing f)
    (c : Cond S) (h : ∀ b ∈ c, FactAt f b) : ∃ i, inc c (f i) := by
  induction c with
  | nil => exact ⟨0, List.nil_subset _⟩
  | cons b c ih =>
    obtain ⟨i, hi⟩ := h b List.mem_cons_self
    obtain ⟨j, hj⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨max i j, List.cons_subset.mpr
      ⟨hf _ _ (le_max_left ..) hi, inc_trans hj (hf _ _ (le_max_right ..))⟩⟩

/-- Data sufficient to build the term structure. -/
structure Branch (S : Sig.{u}) where
  f : ℕ → Cond S
  mono : Increasing f
  log : SaturatedT f logic

namespace Branch

variable (D : Branch S)

/-- Congruence. -/
def rel (x y : Word S i) : Prop :=
  FactAt D.f (.eq x y)

private theorem via_horn (g : Guard S Γ) (q : Atom S (Var Γ))
    (axiom_ : logic (horn g q)) (x : Bundle S Γ)
    (pre : ∀ b ∈ g, FactAt D.f (b.sub x.atVar)) :
    FactAt D.f (q.sub x.atVar) := by
  obtain ⟨n, hn⟩ := D.mono.facts (plug g x) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact pre _ hb)
  obtain ⟨j, a, ha, y, hy⟩ := D.log _ axiom_ n x hn
  rcases List.mem_singleton.mp ha with rfl
  exact ⟨j, hy List.mem_cons_self⟩

theorem refl (x : Word S i) : D.rel x x :=
  D.via_horn _ _ (Or.inl ⟨i,rfl⟩) (Tup.cons x Tup.nil) (by simp)

theorem cancel {x y z : Word S i} (h : D.rel x y) (k : D.rel x z) : D.rel y z :=
  D.via_horn _ _ (Or.inr (Or.inl ⟨i,rfl⟩)) (.cons x (.cons y (.cons z .nil))) (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · exact h
    · rcases List.mem_singleton.mp h' with rfl
      exact k)

theorem symm {x y : Word S i} (h : D.rel x y) : D.rel y x :=
  D.cancel h (D.refl _)

theorem trans {x y z : Word S i} (h : D.rel x y) (k : D.rel y z) : D.rel x z :=
  D.cancel (D.symm h) k

private theorem map_vars (x : Bundle S Γ) :
    (vars Γ).map (fun _ => Term.sub x.atVar) = x := by
  apply Tup.ext
  intro j
  rw [Tup.get_map, vars, Tup.get_tab, Term.sub_var]
  rfl

theorem op_rel (r : S.Op Γ i) (x y : Bundle S Γ)
    (h : ∀ j, D.rel (x.get j) (y.get j)) : D.rel (.op r x) (.op r y) := by
  let v := vars (Γ ++ Γ)
  let z := x.append y
  let θ := fun j => Term.sub z.atVar (i := j)
  have L : v.left.map θ = x := by
    rw [← Tup.left_map]
    exact (congrArg Tup.left (map_vars z)).trans (Tup.left_append x y)
  have R : v.right.map θ = y := by
    rw [← Tup.right_map]
    exact (congrArg Tup.right (map_vars z)).trans (Tup.right_append x y)
  let g : Guard S (Γ ++ Γ) := List.ofFn fun j => .eq (v.left.get j) (v.right.get j)
  have pre : ∀ b ∈ g, FactAt D.f (b.sub z.atVar) := by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    change D.rel (θ _ (v.left.get j)) (θ _ (v.right.get j))
    rw [← Tup.get_map θ, ← Tup.get_map θ, L, R]
    exact h j
  have post := D.via_horn g (.eq (.op r v.left) (.op r v.right))
    (.inr (.inr ⟨_,_,r,rfl⟩)) z pre
  rw [Atom.sub_eq, Term.sub_op, Term.sub_op] at post
  rwa [L, R] at post

def congr (i : S.I) : Setoid (Word S i) where
  r := D.rel
  iseqv := ⟨D.refl, D.symm, D.trans⟩

def carrier (i : S.I) : Type u := Quotient (D.congr i)

def project (i) : Word S i → D.carrier i := Quotient.mk _

theorem surj (i) : Function.Surjective (D.project i) := Quotient.mk_surjective

theorem project_eq (x y : Word S i) :
    D.project i x = D.project i y ↔ D.rel x y :=
  ⟨Quotient.exact, @Quotient.sound _ (D.congr i) x y⟩

def rep (i) (x : D.carrier i) : Word S i := (D.surj i x).choose

/-- Term structure. -/
@[implicit_reducible] def object : Str S where
  X := D.carrier
  ne _ := ⟨D.project _ (.var ⟨0⟩)⟩
  op r x := D.project _ (.op r (x.map D.rep))

theorem op_project (r : S.Op Γ i) (x : Bundle S Γ) :
    D.object.op r (x.map D.project) = D.project i (.op r x) := by
  apply Quotient.sound
  apply D.op_rel
  intro j
  rw [Tup.get_map, Tup.get_map, ← D.project_eq]
  exact (D.surj _ _).choose_spec

/-- Canonical valuation. -/
def valuation : Valuation D.object :=
  fun i k => D.project i (.var k)

theorem eval (t : Word S i) :
    t.eval D.object D.valuation = D.project i t := by
  induction t using Term.inductionOp with
  | var k => rfl
  | op r x ih =>
    rw [Term.eval_op, ← D.op_project]
    apply congrArg
    apply Tup.ext
    intro j
    rw [Tup.get_map, Tup.get_map]
    exact ih j

theorem holds (b : Glyph S) :
    b.Holds D.object D.valuation ↔ FactAt D.f b := by
  cases b
  rw [Atom.holds_eq, D.eval, D.eval]
  exact D.project_eq _ _

theorem truth (c : Cond S) :
    TrueAt D.valuation c ↔ ∃ n, inc c (D.f n) :=
  ⟨fun h => D.mono.facts _ (fun _ ha => (D.holds _).mp (h _ ha)),
    fun ⟨n,h⟩ a ha => (D.holds a).mpr ⟨n,h ha⟩⟩

theorem sat (g : Guard S Γ) (x : Bundle S Γ) :
    D.object.sat g (x.map D.project) ↔ ∃ n, inc (plug g x) (D.f n) := by
  rw [← D.truth, trueAt_plug, show ev D.valuation = D.project by funext j t; exact D.eval t]

theorem obeys (r : Rule S) (h : Saturated D.f r) : D.object.Obeys r := by
  intro xs pre
  obtain ⟨x,rfl⟩ := Tup.surjective_map D.project D.surj xs
  obtain ⟨n, hn⟩ := (D.sat _ x).mp pre
  obtain ⟨j,a,ha,y,hy⟩ := h n x hn
  exact ⟨a, ha, y.map D.project, by rw [← Tup.map_append]; exact (D.sat _ _).mpr ⟨j,hy⟩⟩

theorem models (T : Thy S) (h : SaturatedT D.f T) : D.object.Models T :=
  fun l hl => D.obeys l.rule (h l hl)

theorem countable (i) (h : Countable (Word S i)) : Countable (D.object.X i) :=
  Function.Surjective.countable (D.surj i)

end Branch

end TermModel

section Complete

/-!
# Tableau completeness and semantic part of chase

Used with two kinds of conclusions: existential closures and realizability
of a condition. Both amount to the same finite existential-positive logic.

The chase taking an additional infinitary rule *doesn't* need completeness
for infinitary logic. To stay on track, the chase tests (by proof search
in the finitary theory) whether the condition it wants to move to is
guaranteed realized in every model of the finitary theory.
-/

variable {W : Type u}

/-- Criterion for a leaf format expressing a conclusion Q. -/
structure Leaf (Q : Str S → Prop) (target : W → Cond S) : Prop where
  sound : ∀ M w, Realized M (target w) → Q M
  full : ∀ D : Branch S, Q D.object → ∃ w n, inc (target w) (D.f n)

theorem leaf_plug (g : Guard S Γ) :
    Leaf (fun M => ∃ x, M.sat g x) (plug g) where
  sound M w := by
    rintro ⟨v,hv⟩
    exact ⟨_, (trueAt_plug _ _ _).mp hv⟩
  full D := by
    rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := Tup.surjective_map D.project D.surj x
    exact ⟨w, (D.sat _ _).mp hx⟩

variable {T : Thy S} {target : W → Cond S}

theorem soundness {Q : Str S → Prop} (leaf : Leaf Q target)
    {p} (cert : Cert T target [] p) (M : Str S) (m : M.Models T) :
    Q M := by
  have step (r : Line S W) (mem : r ∈ p) (real : Realized M r.2.1) : Q M := by
    induction hn : r.1 using Nat.strong_induction_on generalizing r with
    | h n ih =>
      rcases r with ⟨h, c, w | j⟩
      · obtain ⟨v,hv⟩ := real
        exact leaf.sound M w ⟨v, hv.of_sub (cert.1 _ mem)⟩
      · obtain ⟨law,pre,children⟩ := cert.1 _ mem
        obtain ⟨a,ha,ra⟩ := real.some_child j.1.rule (models_aug m _ law) j.2 pre
        obtain ⟨r',hr',eq,lt⟩ := children a ha
        exact ih r'.1 (hn ▸ lt) r' hr' (eq.symm ▸ ra) rfl
  obtain ⟨r,hr,e⟩ := cert.2
  exact step r hr (e.symm ▸ realized_nil M)

theorem sound (T : Thy S) (g : Guard S Γ) (p) (ok : Proves T g p) :
    Valid T g :=
  soundness (leaf_plug g) ok

section Derivation

/-- Admits a derivation. -/
def Der (T : Thy S) (target : W → Cond S) (c : Cond S) : Prop :=
  ∃ p, Cert T target c p

theorem der_leaf {c} (w : W) (h : inc (target w) c) : Der T target c := by
  refine ⟨[(0,c,.inl w)], ?_, _, List.mem_cons_self, rfl⟩
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact h

private theorem Justified.mono {p p' r} (h : Justified T target p r) (sub : p ⊆ p') :
    Justified T target p' r := by
  rcases r with ⟨_, _, w | j⟩
  · exact h
  · refine ⟨h.1,h.2.1,?_⟩
    intro a ha
    obtain ⟨r,hr,ha⟩ := h.2.2 a ha
    exact ⟨_,sub hr,ha⟩

/-- Amalgamate derivations for finitely many conditions. -/
private theorem combine (cs : List (Cond S)) (h : ∀ c ∈ cs, Der T target c) :
    ∃ p, Checked T target p ∧
      ∃ n, ∀ c ∈ cs, ∃ r ∈ p, r.2.1 = c ∧ r.1 < n := by
  induction cs with
  | nil =>
    exact ⟨[], by simp [Checked], 0, by simp⟩
  | cons c cs ih =>
    obtain ⟨p, ok, r, mem, eq⟩ := h c List.mem_cons_self
    obtain ⟨p', ok', n, hn⟩ := ih fun _ hc => h _ (List.mem_cons_of_mem _ hc)
    refine ⟨p ++ p', ?_, max (r.1+1) n, ?_⟩

    · intro s hs
      rcases List.mem_append.mp hs with hs|hs
      · exact (ok _ hs).mono (fun _ hx => List.mem_append_left _ hx)
      · exact (ok' _ hs).mono (fun _ hx => List.mem_append_right _ hx)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ⟨r, List.mem_append_left _ mem, eq, Nat.lt_of_succ_le (le_max_left ..)⟩
      · obtain ⟨s,hs,e,lt⟩ := hn _ hd
        exact ⟨s, List.mem_append_right _ hs, e, lt.trans_le (le_max_right ..)⟩

theorem der_apply {c} (j : Inst S) (law : aug T j.1)
    (sub : inc (plug j.1.pre j.2) c)
    (alts : ∀ a ∈ j.1.alts, Der T target (child c j.2 a)) :
    Der T target c := by
  obtain ⟨p,ok,n,hn⟩ := combine (T := T) (target := target)
    (j.1.alts.map (child c j.2)) (by simpa using alts)
  refine ⟨(n,c,.inr j) :: p, ?_, _, List.mem_cons_self, rfl⟩
  intro r hr
  apply Justified.mono (p := p) _ (fun _ hx => List.mem_cons_of_mem _ hx)
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨law, sub, fun a ha => hn _ (List.mem_map.mpr ⟨_,ha,rfl⟩)⟩
  · exact ok _ hr

end Derivation

section Completeness

def wanted (T : Thy S) (c : Cond S) (j : Inst S) : Prop :=
  aug T j.1 ∧ inc (plug j.1.pre j.2) c

def answered (c : Cond S) (j : Inst S) : Prop :=
  Answered c j.1.rule j.2

theorem mono_wanted (T : Thy S) : Fair.Mono inc (wanted T) :=
  ⟨inc_refl, fun _ _ _ => inc_trans,
    fun _ _ _ h d => ⟨d.1, inc_trans d.2 h⟩⟩

/-- Conditions of smallness in this argument. -/
structure Slim (S : Sig.{u}) : Prop where
  instances : Countable (Inst S)
  terms : ∀ i, Countable (Word S i)

def ValidCount (T : Thy S) (Q : Str S → Prop) : Prop :=
  ∀ M : Str S, M.Models T → (∀ i, Countable (M.X i)) → Q M

/-- If a suitable conclusion is valid in countable models, derive it. -/
theorem completeness (slim : Slim S) {Q : Str S → Prop} (leaf : Leaf Q target)
    (valid : ValidCount T Q) :
    Der T target [] := by
  by_contra bad
  have := slim.instances
  -- Stay underivable: when an obligation arises, at least one choice
  -- of child preserves underivability.
  obtain ⟨f,hf⟩ := Fair.exists_chain inc (fun c => ¬ Der T target c)
    (wanted T) answered (mono_wanted T) [] bad (by
      intro c j hc want
      by_contra blocked
      exact hc (der_apply j want.1 want.2 fun a ha => by
        by_contra contra
        exact blocked ⟨_, inc_child .., contra, answered_child _ _ _ _ ha⟩))

  have sat : SaturatedT f (aug T) :=
    fun l hl i x sub => hf.met i ⟨l,x⟩ ⟨hl,sub⟩
  let D : Branch S := ⟨f,hf.mono,fun l hl => sat l (.inr hl)⟩
  obtain ⟨w,n,sub⟩ := leaf.full D <|
    valid _ (D.models T (fun l hl => sat l (.inl hl)))
      (fun i => D.countable i (slim.terms i))
  exact hf.valid n (der_leaf w sub)

theorem valid_iff (slim : Slim S) (T : Thy S) (g : Guard S Γ) :
    Valid T g ↔ ∃ p, Proves T g p :=
  ⟨fun h => completeness slim (leaf_plug g) (fun M m _ => h M m),
   fun ⟨p,h⟩ => sound T g p h⟩

end Completeness

section Realization

abbrev Names (c : Cond S) := {k // k ∈ condOcc c}

/-- A witness supplies terms to substitute at each occurring variable. -/
abbrev Solutions (c : Cond S) := (k : Names c) → Word S k.1.1

open Classical in
def θ (c : Cond S) (x : Solutions c) (i) (k : NL i) : Word S i :=
  if h : ⟨i,k⟩ ∈ condOcc c then x ⟨_,h⟩ else .var k

def solution (c : Cond S) (x : Solutions c) : Cond S :=
  c.map (Atom.sub (θ c x))

theorem trueAt_solution {M : Str S} (v : Valuation M) (c : Cond S) (x : Solutions c) :
    TrueAt v (solution c x) ↔ TrueAt (fun i k => ev v i (θ c x i k)) c := by
  simp [solution,TrueAt,ev]

theorem leaf_solution (c : Cond S) : Leaf (Realized · c) (solution c) where
  sound _ w := by
    rintro ⟨v,hv⟩
    exact ⟨_, (trueAt_solution _ _ _).mp hv⟩
  full D := by
    rintro ⟨v,hv⟩
    choose x hx using fun k : Names c => D.surj _ (v k.1.1 k.1.2)
    refine ⟨x, (D.truth _).mp ((trueAt_solution _ _ _).mpr (hv.congr ?_))⟩
    rintro ⟨i,k⟩ hk
    simp only [ev, D.eval, θ, dite_eq_left hk]
    exact (hx ⟨_,hk⟩).symm

/-- Finitary theory guarantees realization. -/
def Safe (T : Thy S) (c : Cond S) : Prop :=
  ∀ M : Str S, M.Models T → Realized M c

theorem safe_of_count (slim : Slim S) {c}
    (h : ValidCount T (Realized · c)) : Safe T c := by
  obtain ⟨p,hp⟩ := completeness slim (leaf_solution _) h
  exact soundness (leaf_solution _) hp

theorem safe_iff (slim : Slim S) (T : Thy S) (c : Cond S) :
    Safe T c ↔ Der T (solution c) [] :=
  ⟨fun h => completeness slim (leaf_solution _) (fun M m _ => h M m),
   fun ⟨_,h⟩ => soundness (leaf_solution _) h⟩

end Realization

section Mobile

variable (T : Thy S) (r : Rule S)

def GoodMap {M N : Str S} (h : Hom M N) : Prop :=
  (∀ i, Function.Surjective (h.f i)) ∧ h.LiftsAll T ∧ h.Lifts r

/-- Solutions lift along all the backward maps. -/
def Mobile (c : Cond S) : Prop :=
  ∀ (M N : Str S) (h : Hom M N), GoodMap T r h → Lifts h c

def Good (c : Cond S) : Prop :=
  Mobile T r c ∧ Safe T c

theorem good_nil : Good T r [] :=
  ⟨fun _ _ _ h => lifts_nil _ h.1, fun _ _ => realized_nil _⟩

/-- Eligible rules of the chase. -/
def Enabled (s : Rule S) : Prop :=
  s = r ∨ ∃ l, aug T l ∧ s = l.rule

variable {T r}

theorem Mobile.map {c : Cond S} (hc : Mobile T r c)
    {M N : Str S} (h : Relation.ReflTransGen (Step T r) M N)
    (real : Realized M c) :
    Realized N c := by
  induction h with
  | refl => exact real
  | tail _ h ih =>
    obtain ⟨v,hv⟩ := ih
    rcases h with ⟨g⟩ | ⟨g,hg⟩
    · exact ⟨_, hv.push (Classical.choice g)⟩
    · obtain ⟨w,hw,-⟩ := hc _ _ g hg _ hv
      exact ⟨w,hw⟩

theorem mobile_child {c : Cond S} (hc : Mobile T r c)
    (s : Rule S) (hs : Enabled T r s)
    (x : Bundle S s.ctx) (sub : inc (plug s.pre x) c)
    (a) (ha : s.alts a) :
    Mobile T r (child c x a) := by
  intro M N h g
  refine Lifts.child _ (hc _ _ h g) s ?_ x sub a ha
  rcases hs with eq|⟨l,hl,rfl⟩
  · exact eq.symm ▸ g.2.2
  · exact lifts_aug g.2.1 l hl

/-- If the condition is good, there is always a *safe* child (hence
again good, since all children are mobile). This uses all the hypotheses
of the chase lemma together, notably both existence of the chosen model
(satisfying even the infinitary rule) and propagation across zigzags.
The search to choose a child needn't have access to that model or to
any zigzag. -/
theorem safe_child (slim : Slim S) (reach : Reach T r)
    {c : Cond S} (good : Good T r c)
    (s : Rule S) (hs : Enabled T r s)
    (x : Bundle S s.ctx) (sub : inc (plug s.pre x) c) :
    ∃ a, s.alts a ∧ Safe T (child c x a) := by
  obtain ⟨U,m,ob,zig⟩ := reach
  have obey : U.Obeys s := by
    rcases hs with eq|⟨l,hl,rfl⟩
    · exact eq.symm ▸ ob
    · exact models_aug m l hl
  obtain ⟨a, ha, ra⟩ := (good.2 U m).some_child s obey x sub
  refine ⟨a, ha, safe_of_count slim ?_⟩
  intro N mN count
  exact (mobile_child good.1 s hs x sub a ha).map (zig N mN count) ra

end Mobile

end Complete
