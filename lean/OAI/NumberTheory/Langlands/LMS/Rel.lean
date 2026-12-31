module

public import OAI.NumberTheory.Langlands.LMS.Determine
public import OAI.NumberTheory.Langlands.LMS.Generation

/-!
# Determination up to isometry

The family normal form and determination lemma applied to pairs.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.Rel

universe u
variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C} {A B : Row C}

instance : PartialOrder (Rel S T) where
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ hx := k (h hx)
  le_antisymm _ _ h k := by ext; exact ⟨fun hx => h hx, fun hx => k hx⟩

/-- Closure under joins/meets and grading. -/
structure Full (F : Rel S T) : Prop where
  sup {A : Row C} {x x' : S A} {y y' : T A} :
    F.has x y → F.has x' y' → F.has (x ⊔ x') (y ⊔ y')
  inf {A : Row C} {x x' : S A} {y y' : T A} :
    F.has x y → F.has x' y' → F.has (x ⊓ x') (y ⊓ y')
  proj {A B : Row C} (h : Row.Same A B) {x y} :
    F.has x y → F.has (S.proj h x) (T.proj h y)
  rest {A B : Row C} (h : Row.Same A B) {x y} :
    F.has x y → F.has (S.rest h x) (T.rest h y)

variable (F : Rel S T)

def systems (S T : LMS C) : Bool → LMS C := fun b => cond b T S

def family : Family (systems S T) where
  has z := F.has (z false) (z true)
  zero := F.zero
  act hx := F.act hx
  shift hx := F.shift hx
  sum hx hy := F.sum hx hy
  mul hx hy := F.mul hx hy

def pair (x : S A) (y : T A) : ∀ b, systems S T b A
  | false => x
  | true => y

def hull : Rel S T where
  has x y := ∃ z, F.family.hull.has z ∧ z false = x ∧ z true = y
  zero A := ⟨_, F.family.hull.zero A, rfl, rfl⟩
  act := by
    rintro _ _ _ _ ⟨_, hz, rfl, rfl⟩ e
    exact ⟨_, F.family.hull.act hz e, rfl, rfl⟩
  shift := by
    rintro _ _ _ ⟨_, hz, rfl, rfl⟩ t
    exact ⟨_, F.family.hull.shift hz t, rfl, rfl⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨_, hz, rfl, rfl⟩ ⟨_, hw, rfl, rfl⟩ h
    exact ⟨_, F.family.hull.sum hz hw h, rfl, rfl⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, hz, rfl, rfl⟩ ⟨_, hw, rfl, rfl⟩
    exact ⟨_, F.family.hull.mul hz hw, rfl, rfl⟩

theorem le_hull : F ≤ F.hull :=
  fun _ x y h => ⟨pair x y, F.family.le_hull h, rfl, rfl⟩

theorem hull_full : F.hull.Full where
  sup := by
    rintro _ _ _ _ _ ⟨_, hz, rfl, rfl⟩ ⟨_, hw, rfl, rfl⟩
    exact ⟨_, F.family.hull_full.sup hz hw, rfl, rfl⟩
  inf := by
    rintro _ _ _ _ _ ⟨_, hz, rfl, rfl⟩ ⟨_, hw, rfl, rfl⟩
    exact ⟨_, F.family.hull_full.inf hz hw, rfl, rfl⟩
  proj := by
    rintro _ _ h _ _ ⟨_, hz, rfl, rfl⟩
    exact ⟨_, F.family.hull_full.proj h hz, rfl, rfl⟩
  rest := by
    rintro _ _ h _ _ ⟨_, hz, rfl, rfl⟩
    exact ⟨_, F.family.hull_full.rest h hz, rfl, rfl⟩

theorem hull_normal_iff {x : S A} {y : T A} :
    F.hull.has x y ↔ ∃ B D, ∃ h : Row.Same B A, ∃ k : h.sum.Same D, ∃ z w,
      F.has z w ∧ x = S.rest h (S.proj k z) ∧ y = T.rest h (T.proj k w) := by
  constructor
  · rintro ⟨_, hz, rfl, rfl⟩
    obtain ⟨_, _, h, k, _, hw, rfl⟩ := F.family.hull_normal_iff.mp hz
    exact ⟨_, _, h, k, _, _, hw, rfl, rfl⟩
  · rintro ⟨_, _, h, k, _, _, hz, rfl, rfl⟩
    exact F.hull_full.rest h (F.hull_full.proj k (F.le_hull hz))

open Filter Topology in
private theorem read : Readable (fun f : Bool → ℝ => f false = f true) where
  const _ := rfl
  op _ _ _ _ hx hy := by dsimp only; rw [hx, hy]
  lim hd hl := tendsto_nhds_unique ((hl false).congr hd) (hl true)

theorem Isometric.hull {F : Rel S T} (h : F.Isometric) : F.hull.Isometric := by
  have hd : ReadDist (fun f => f false = f true) F.family :=
    fun _ _ _ hx hy => h hx hy
  rintro _ _ _ _ _ ⟨_, hz, rfl, rfl⟩ ⟨_, hw, rfl, rfl⟩
  exact hd.hull_dist read hz hw

/-! Closure of a relation. -/

def graph (A : Row C) : Set (S A × T A) := {p | F.has p.1 p.2}

theorem closure_has_unary {x y} (h : (x, y) ∈ closure (F.graph A))
    {f : S A → S B} {g : T A → T B}
    (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ x y, F.has x y → F.has (f x) (g y)) :
    (f x, g y) ∈ closure (F.graph B) :=
  map_mem_closure (f := Prod.map f g) (hf.prodMap hg) h fun _ hx => hm _ _ hx

theorem closure_has_binary {x y x' y'} {D : Row C}
    (h : (x, y) ∈ closure (F.graph A)) (k : (x', y') ∈ closure (F.graph B))
    {f : S A → S B → S D} {g : T A → T B → T D}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hm : ∀ x y x' y', F.has x y → F.has x' y' → F.has (f x x') (g y y')) :
    (f x x', g y y') ∈ closure (F.graph D) :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, g p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hg.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
    h k fun _ hp _ hq => hm _ _ _ _ hp hq

open BTMetric

def close : Rel S T where
  has x y := (x, y) ∈ closure (F.graph _)
  zero A := subset_closure (F.zero A)
  act h e := F.closure_has_unary h (S.continuous_act e) (T.continuous_act e)
    (fun _ _ hx => F.act hx e)
  shift h t := F.closure_has_unary h (isometry_shift t).continuous (isometry_shift t).continuous
    (fun _ _ hx => F.shift hx t)
  sum h k l := F.closure_has_binary h k (S.continuous_sum l) (T.continuous_sum l)
    (fun _ _ _ _ hx hx' => F.sum hx hx' l)
  mul h k := F.closure_has_binary h k (S.continuous_mul ..) (T.continuous_mul ..)
    (fun _ _ _ _ hx hx' => F.mul hx hx')

theorem le_close : F ≤ F.close := fun _ _ _ h => subset_closure h

variable {F}

theorem Full.close (hf : F.Full) : F.close.AllClosed where
  sup h k := F.closure_has_binary h k lipschitz_sup.continuous lipschitz_sup.continuous
    (fun _ _ _ _ => hf.sup)
  inf h k := F.closure_has_binary h k lipschitz_inf.continuous lipschitz_inf.continuous
    (fun _ _ _ _ => hf.inf)
  proj h _ _ hx := F.closure_has_unary hx (S.continuous_proj h) (T.continuous_proj h)
    (fun _ _ => hf.proj h)
  rest h _ _ hx := F.closure_has_unary hx (S.continuous_rest h) (T.continuous_rest h)
    (fun _ _ => hf.rest h)
  closed _ := isClosed_closure

theorem Isometric.close (hi : F.Isometric) : F.close.Isometric := by
  intro A x x' y y' h h'
  have hc : IsClosed {z : (S A × T A) × (S A × T A) |
      dist z.1.1 z.2.1 = dist z.1.2 z.2.2} :=
    isClosed_eq (continuous_fst.fst.dist continuous_snd.fst)
      (continuous_fst.snd.dist continuous_snd.snd)
  have hm : ((x, y), (x', y')) ∈ closure (F.graph A ×ˢ F.graph A) := by
    rw [closure_prod_eq]
    exact ⟨h, h'⟩
  exact closure_minimal (fun _ hz => hi hz.1 hz.2) hc hm

theorem Isometric.right_unique (hi : F.Isometric) {x : S A} {y z}
    (hy : F.has x y) (hz : F.has x z) : y = z := by rw [← dist_eq_zero, ← hi hy hz, dist_self]

theorem AllClosed.isClosed_dom (hc : F.AllClosed) (hi : F.Isometric) (A : Row C) :
    IsClosed {x : S A | ∃ y, F.has x y} := by
  let : CompleteSpace (F.graph A) := (hc.closed A).completeSpace_coe
  have h : Isometry (fun p : F.graph A => p.val.1) :=
    Isometry.of_dist_eq (fun p q => by
      rw [Subtype.dist_eq, Prod.dist_eq, ← hi p.property q.property, max_self])
  convert h.isClosedEmbedding.isClosed_range using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨⟨(x, y), hy⟩, rfl⟩, by rintro ⟨p, rfl⟩; exact ⟨_, p.property⟩⟩

def AllClosed.dom (hc : F.AllClosed) (hi : F.Isometric) : Subsys S where
  has x := ∃ y, F.has x y
  zero A := ⟨_, F.zero A⟩
  act := by rintro _ _ _ ⟨_, h⟩ e; exact ⟨_, F.act h e⟩
  shift := by rintro _ _ ⟨_, h⟩ t; exact ⟨_, F.shift h t⟩
  sum := by rintro _ _ _ _ ⟨_, h⟩ ⟨_, k⟩ l; exact ⟨_, F.sum h k l⟩
  mul := by rintro _ _ _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, F.mul h k⟩
  sup := by rintro _ _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, hc.sup h k⟩
  inf := by rintro _ _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, hc.inf h k⟩
  proj := by rintro _ _ l _ ⟨_, h⟩; exact ⟨_, hc.proj l h⟩
  rest := by rintro _ _ l _ ⟨_, h⟩; exact ⟨_, hc.rest l h⟩
  closed := hc.isClosed_dom hi

theorem Isometric.extend (hi : F.Isometric) :
    ∃ G : Rel S T, F ≤ G ∧ G.Isometric ∧ G.AllClosed :=
  ⟨_, F.le_hull.trans F.hull.le_close, hi.hull.close, F.hull_full.close⟩

theorem Isometric.embedding (hi : F.Isometric)
    (gen : S.Generates fun x => ∃ y, F.has x y) :
    ∃! g : S.Embedding T, ∀ ⦃A⦄ ⦃x : S A⦄ ⦃y⦄, F.has x y → g x = y := by
  obtain ⟨G, hle, hg, hc⟩ := hi.extend
  have ha (A : Row C) (x : S A) : ∃ y, G.has x y :=
    gen (hc.dom hg) (fun _ _ ⟨_, h⟩ => ⟨_, hle h⟩) x
  choose f hf using ha
  let e : S.Embedding T :=
    { toFun := f _
      dist_map := fun _ _ => (hg (hf _ _) (hf _ _)).symm
      map_zero := fun _ => hg.right_unique (hf _ _) (G.zero _)
      map_act := fun i x => hg.right_unique (hf _ _) (G.act (hf _ x) i)
      map_shift := fun x t => hg.right_unique (hf _ _) (G.shift (hf _ x) t)
      map_sum := fun h x y => hg.right_unique (hf _ _) (G.sum (hf _ x) (hf _ y) h)
      map_mul := fun x y => hg.right_unique (hf _ _) (G.mul (hf _ x) (hf _ y)) }
  have he : ∀ ⦃A⦄ ⦃x : S A⦄ ⦃y⦄, F.has x y → e x = y :=
    fun _ _ _ h => hg.right_unique (hf _ _) (hle h)
  exact ⟨e, he, fun _ he' => Embedding.ext_of_generates gen fun _ _ ⟨_, h⟩ =>
    (he' h).trans (he h).symm⟩

theorem _root_.OAI.NumberTheory.Langlands.LMS.relTheory : RelTheory.{u} where
  extend _ h := h.extend
  embedding _ h := h.embedding

end OAI.NumberTheory.Langlands.LMS.Rel
