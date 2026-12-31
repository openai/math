module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-! # Single-carrier certificates giving coverage and budgets -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk
open Collapse

variable (P : Desk)

inductive Binder (s : P.Script) (n : ℕ) (pay : Set P.E) :
    Set (P.ι → ℝ) → P.E → Prop
  | null {V} : Binder s n pay V 0
  | leaf {V d x c} (h : (d,x) ∈ s) (k : Cost V n x c) : Binder s n pay V d
  | mono {V d e} (h : Dom d e) : Binder s n pay V e → Binder s n pay V d
  | add {V d e} :
    Binder s n pay V d → Binder s n pay V e → Binder s n pay V (d+e)
  | spend {V d e} (h : d ∈ pay) :
    Binder s n pay V d → Binder s n pay (insert (P.v d) V) e → Binder s n pay V e

variable {P} {s : P.Script} {n : ℕ} {pay : Set P.E}
  {V : Set (P.ι → ℝ)} {d : P.E}

lemma Binder.cover (h : P.Binder s n pay V d) :
    Dom d (s.map Prod.fst).sum := by
  induction h with
  | null => exact .zero _
  | leaf h => exact .of_mem (List.mem_map_of_mem h)
  | mono h _ i => exact h.trans i
  | add _ _ l r => exact l.add_left r
  | spend _ _ _ _ i => exact i

lemma Binder.extend (h : P.Binder s n pay V d) {t} (l : s ⊆ t) :
    P.Binder t n pay V d := by
  induction h with
  | null => exact .null
  | leaf h k => exact .leaf (l h) k
  | mono h _ i => exact .mono h i
  | add _ _ a b => exact a.add b
  | spend h _ _ a b => exact .spend h a b

lemma Binder.pull (h : P.Binder s n pay V d) {Q : Desk}
    (f : P.Hom Q) {q} (x : Set.MapsTo f.depth pay q) {W} (y : Set.MapsTo f.route.vec V W) :
    Q.Binder (f.script s) n q W (f.depth d) := by
  induction h generalizing W with
  | null => rw [map_zero]; exact .null
  | leaf h k => exact .leaf (f.mem_script.mpr ⟨_,_,h,rfl,rfl⟩) (f.cost y k)
  | mono h _ i => exact .mono (f.dom h) (i y)
  | add _ _ a b => rw [map_add]; exact (a y).add (b y)
  | spend h _ _ a b =>
    refine .spend (x h) (a y) (b ?_)
    rw [f.v]; exact y.insert _

open Filter

lemma stableCost {ι : Type} [Finite ι] {n V} {x : MvPolynomial ι ℂ} {c}
    (h : Cost V n x c) {I : Type*} {l : Filter I} {a : I → Set (ι → ℝ)}
    (s : ∀ y ∈ V, ∀ᶠ i in l, y ∈ a i) :
    ∀ᶠ i in l, Cost (a i) n x c := by
  induction h with
  | zero => exact .of_forall fun _ => .zero
  | one => exact .of_forall fun _ => .one
  | step _ y h => exact (h.and (s _ y)).mono fun _ g => g.1.step g.2
  | add _ _ a b => exact (a.and b).mono fun _ g => g.1.add g.2
  | smul _ _ a => exact a.mono fun _ g => g.smul _
  | mono _ h a => exact a.mono fun _ g => g.mono h

lemma Binder.stable (h : P.Binder s n pay V d)
    {I : Type*} {l : Filter I} {b : I → Set P.E}
    (g : ∀ e ∈ pay, ∀ᶠ i in l, e ∈ b i)
    {a : I → Set (P.ι → ℝ)}
    (x : ∀ y ∈ V, ∀ᶠ i in l, y ∈ a i) :
    ∀ᶠ i in l, P.Binder s n (b i) (a i) d := by
  induction h generalizing a with
  | null => exact .of_forall fun _ => .null
  | leaf h k => exact (stableCost k x).mono fun _ u => .leaf h u
  | mono h _ w => exact (w x).mono fun _ u => .mono h u
  | add _ _ w r => exact ((w x).and (r x)).mono fun _ u => u.1.add u.2
  | @spend _ d _ h _ _ w r =>
    refine (((g _ h).and (w x)).and (r (a:=fun i => insert (P.v d) (a i)) ?_)).mono
      fun _ u => .spend u.1.1 u.1.2 u.2
    rintro y (rfl|c)
    · exact .of_forall fun _ => .inl rfl
    · exact (x y c).mono fun _ => Or.inr

lemma Binder.widen (h : P.Binder s n pay V d) {W} (w : V ⊆ W) :
    P.Binder s n pay W d :=
  (h.stable (l:=pure ()) (b:=fun _ => pay) (fun _ h => .of_forall fun _ => h)
    (a:=fun _ => W) (fun _ h => .of_forall fun _ => w h)).exists.choose_spec

lemma Binder.wholesale {t : Set P.E}
    (h : P.Binder s n pay (V ∪ P.v '' t) d)
    (g : ∀ e ∈ t, e ∈ pay ∧ P.Binder s n pay V e) :
    P.Binder s n pay V d := by
  classical
  let v (e : ↥t) := P.v e
  obtain ⟨F,b⟩ := (h.stable (l:=atTop) (b:=fun _ => pay) (fun _ h => .of_forall fun _ => h)
    (a:=fun F : Finset ↥t => V ∪ v '' F) (by
      rintro y (a|⟨e,c,rfl⟩)
      · exact .of_forall fun _ => .inl a
      · exact (eventually_ge_atTop ({⟨e,c⟩} : Finset ↥t)).mono
          fun _ r => .inr ⟨_,r (Finset.mem_singleton_self _),rfl⟩)).exists
  induction F using Finset.induction_on with
  | empty => simpa using b
  | @insert e F _ ih =>
    refine ih (.spend (g _ e.property).1 ((g _ e.property).2.widen Set.subset_union_left) ?_)
    simpa [v, Set.image_insert_eq] using b

lemma Binder.budget_aux (h : P.Binder s n pay V d) (u : P.Sound s) :
    ∃ k m, ∀ c ≥ k, ∀ a ≥ m, P.Budget s n c pay [d] V a := by
  induction h with
  | null =>
    refine ⟨0,0,fun _ c _ _ => .leaf (Cost.zero.mono c) ?_⟩
    exact fun _ _ _ => (ZeroOn.empty _).mono (by simp)
  | leaf h k =>
    exact ⟨_,0,fun _ c _ _ => .leaf (k.mono c) fun _ _ e => u.overlap e h⟩
  | mono h _ g =>
    obtain ⟨_,_,r⟩ := g
    exact ⟨_,_,fun _ c _ a => (r _ c _ a).mono (by simpa)⟩
  | @add _ d e _ _ p q =>
    obtain ⟨k,m,r⟩ := p
    obtain ⟨l,v,t⟩ := q
    refine ⟨max k l,max m v,fun _ c _ a => ?_⟩
    simp only [ge_iff_le,max_le_iff] at c a
    exact .cover (d:=d) (e:=e) (by simp) ((r _ c.1 _ a.1).mono (by simp))
      ((t _ c.2 _ a.2).mono (by simp))
  | spend h _ _ p q =>
    obtain ⟨k,m,r⟩ := p
    obtain ⟨l,v,t⟩ := q
    refine ⟨max k l,max m v + 1,?_⟩
    simp only [ge_iff_le,max_le_iff]
    rintro _ ⟨x,y⟩ (_|a) b
    · omega
    exact .spend h ((r _ x a (by omega)).mono (by simp)) (t _ y a (by omega))

lemma Binder.budget (h : P.Binder s n pay V d) (u : P.Sound s) :
    ∃ c a, P.Budget s n c pay [d] V a :=
  let ⟨_,_,t⟩ := h.budget_aux u; ⟨_,_,t _ le_rfl _ le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Desk
