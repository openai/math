module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster.Checks
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Finite support of checks and folding through small rosters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
open ArithmeticIntersections.Packet Filter

/- A tree level X over finite-recoded Y. If parent recoding preserves the
set of colors above each parent, we can recode X preserving given colors. -/

section Tree

variable {X Y C : Type}

private structure Fold (X : Type) where
  n : ℕ
  put : X → Fin n
  get : Fin n → X

private def Fold.Keeps (p : Fold X) (c : X → C) : Prop :=
  ∀ x, c (p.get (p.put x)) = c x

private theorem factor [Finite C] (f : X → C) :
    ∃ (n : ℕ) (a : X → Fin n) (b : Fin n → X),
      (∀ x, f (b (a x)) = f x) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let e := Fintype.equivFin (Set.range f)
  let b (y : Set.range f) := y.2.choose
  refine ⟨_, fun x => e ⟨f x, x, rfl⟩, fun i => b (e.symm i), ?_⟩
  intro x
  beta_reduce
  rw [Equiv.symm_apply_apply]
  exact (show ∀ y : Set.range f, f (b y) = y.val from
    fun y => y.2.choose_spec) ⟨f x,x,rfl⟩

private theorem fold_exists [Finite C] (c : X → C) :
    ∃ p : Fold X, p.Keeps c := by
  obtain ⟨n,a,b,h⟩ := factor c
  exact ⟨⟨n,a,b⟩,h⟩

private def colors (f : X → Y) (c : X → C) (y : Y) : Set C :=
  c '' {x | f x = y}

private theorem fold_over [Finite C] (f : X → Y) (c : X → C) (p : Fold Y)
    (h : p.Keeps (colors f c)) :
    ∃ (q : Fold X) (r : Fin q.n → Fin p.n), q.Keeps c ∧
      (∀ x, p.put (f x) = r (q.put x)) ∧ (∀ i, p.get (r i) = f (q.get i)) := by
  have lift (x : X) : ∃ x', f x' = p.get (p.put (f x)) ∧ c x' = c x := by
    change c x ∈ colors f c _
    rw [h]
    exact ⟨x,rfl,rfl⟩
  choose b hb hb' using lift
  obtain ⟨n,a,e,h⟩ := factor (fun x => (p.put (f x), c x))
  refine ⟨⟨n,a,fun i => b (e i)⟩,fun i => p.put (f (e i)), ?_, ?_, ?_⟩
  · exact fun x => (hb' _).trans (Prod.mk.inj (h x)).2
  · exact fun x => (Prod.mk.inj (h x)).1.symm
  · exact fun i => (hb _).symm

private def tag (s : Finset X) (x : X) : Set ↥s := {y | x = y.val}

private theorem of_tag {s : Finset X} {x y} (hy : y ∈ s)
    (h : tag s x = tag s y) : x = y := by
  change (⟨y,hy⟩ : ↥s) ∈ tag s x
  rw [h]
  exact rfl

end Tree

private abbrev Marks (σ : Roster) :=
  (∀ a, Finset (σ.V a)) × (∀ a, Finset (σ.S a))

variable {σ : Roster} {t : Terrain}

private theorem fix_marks (i : Marks σ) :
    ∃ (c : Code) (f : σ.Map c.book) (g : c.book.Map σ),
      (∀ a, ∀ x ∈ i.1 a, g.v (f.v x) = x) ∧ (∀ a, ∀ x ∈ i.2 a, g.s (f.s x) = x) := by
  let h a (_ : σ.H a) := ()
  let s a x := (tag (i.2 a) x, colors σ.hs (h a) x)
  let v a x := (tag (i.1 a) x, colors σ.sv (s a) x)
  choose V hV using fun a => fold_exists (v a)
  choose S sv hS sv₁ sv₂ using fun a =>
    fold_over σ.sv (s a) (V a) (fun x => (Prod.mk.inj (hV a x)).2)
  choose H hs _ hs₁ hs₂ using fun a =>
    fold_over σ.hs (h a) (S a) (fun x => (Prod.mk.inj (hS a x)).2)
  refine ⟨⟨fun a => (V a).n, fun a => (S a).n, fun a => (H a).n, sv _, hs _⟩,
    ⟨(V _).put,(S _).put,(H _).put, sv₁ _, hs₁ _⟩,
    ⟨(V _).get,(S _).get,(H _).get, sv₂ _, hs₂ _⟩, ?_, ?_⟩
  · exact fun a x hx => of_tag hx (Prod.mk.inj (hV a x)).1
  · exact fun a x hx => of_tag hx (Prod.mk.inj (hS a x)).1

private theorem term_fixed {I : Type} {l : Filter I} {V : Mat → Type}
    (f : I → ∀ {a}, V a → V a) (h : ∀ {a} (x : V a), ∀ᶠ i in l, f i x = x)
    {a} (e : PPTerm V a) :
    ∀ᶠ i in l, e.rename (f i) = e := by
  induction e with
  | var x => filter_upwards [h x]; simp +contextual
  | top | bot => simp
  | sup _ _ ih jh | inf _ _ ih jh => filter_upwards [ih, jh]; simp +contextual
  | map _ _ ih | pre _ _ ih => filter_upwards [ih]; simp +contextual

private theorem check_fixed {I : Type} {l : Filter I} {τ : I → Roster}
    (f : ∀ i, σ.Map (τ i)) (g : ∀ i, (τ i).Map σ)
    (hv : ∀ {a} (x : σ.V a), ∀ᶠ i in l, (g i).v ((f i).v x) = x)
    (hs : ∀ {a} (x : σ.S a), ∀ᶠ i in l, (g i).s ((f i).s x) = x)
    (t : σ.Check t) : ∀ᶠ i in l, (g i).check ((f i).check t) = t := by
  cases t with
  | pay ε c x =>
    filter_upwards [hv x] with i hi
    rw [Map.check, Map.check, hi]
  | split p j u v x =>
    filter_upwards [hs u, hs v, hv x] with i hu hv hx
    rw [Map.check, Map.check, hu, hv, hx]
  | gen w e c =>
    filter_upwards [eventually_all.mpr fun j =>
      term_fixed (fun i {_} x => (g i).v ((f i).v x)) hv (e j)] with i hi
    simp only [Map.check, PPTerm.rename_rename, hi]
  | joint p w e c =>
    have hp {a} (x : σ.Local a) :
        ∀ᶠ i in l, (g i).pitched ((f i).pitched x) = x := by
      filter_upwards [hs x.2] with i hi
      exact Prod.ext rfl hi
    filter_upwards [eventually_all.mpr fun j =>
      term_fixed (fun i {_} x => (g i).pitched ((f i).pitched x)) hp (e j)] with i hi
    simp only [Map.check, PPTerm.rename_rename, hi]

theorem fold_checks (s : Set (σ.Check t)) (hs : s.Finite) :
    ∃ (c : Code) (f : σ.Map c.book) (g : c.book.Map σ),
      ∀ x ∈ s, g.check (f.check x) = x := by
  classical
  choose c f g hv ha using (fix_marks (σ := σ))
  have h (x : σ.Check t) :
      ∀ᶠ i in atTop, (g i).check ((f i).check x) = x := by
    refine check_fixed f g ?_ ?_ x
    · intro a y
      filter_upwards [eventually_ge_atTop ((Function.update ⊥ a {y}, ⊥) : Marks σ)] with i hi
      exact hv i a y (hi.1 a (by simp))
    · intro a y
      filter_upwards [eventually_ge_atTop ((⊥, Function.update ⊥ a {y}) : Marks σ)] with i hi
      exact ha i a y (hi.2 a (by simp))
  obtain ⟨i, hi⟩ := ((eventually_all_finite hs).mpr fun x _ => h x).exists
  exact ⟨c i,f i,g i,hi⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
