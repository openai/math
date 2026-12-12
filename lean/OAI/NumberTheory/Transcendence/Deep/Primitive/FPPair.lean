module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.CellDescent
public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Colimit

/-!
# Approximation by finitely presented algebras

We realize a ring as the colimit (apex) of a direct system over
a given base, with stages of finite presentation. The construction
uses finite fragments of the ring operations. This makes naturality
in a square easy, yielding the approximation also for affine pairs.
See `Spread.FPApprox.standard`, `PairAffine.hasFPModel`.

Then we deduce a statement on vanishing of cohomology classes after
base change, in valuation sites (`ValCellDescent`), from continuity
in such towers. The result applies to cells in an entire diagram
such as a cohomological pair.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.FPApprox

open MvPolynomial

universe u

variable {R A S B : CommRingCat.{u}} (a : R ⟶ A)

/-- Index by finite sets to be marked in both rings. -/
abbrev Index (R A : CommRingCat.{u}) := Finset R × Finset A

variable (i : Index R A)

/-- Graph relations for ring operations on finite subsets. -/
inductive Rel : MvPolynomial i.2 R → Prop
| plus (x y z : i.2) (h : x.val + y.val = z.val) : Rel (X x + X y - X z)
| times (x y z : i.2) (h : x.val * y.val = z.val) : Rel (X x * X y - X z)
| base (r : i.1) (x : i.2) (h : a r = x.val) : Rel (C r.val - X x)

def ideal : Ideal (MvPolynomial i.2 R) := Ideal.span {p | Rel a i p}

abbrev stage := CommRingCat.of (MvPolynomial i.2 R ⧸ ideal a i)

def base : R ⟶ stage a i :=
  CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)

def mark (x : i.2) : stage a i :=
  Ideal.Quotient.mk (ideal a i) (X x)

lemma rel_finite : {p | Rel a i p}.Finite := by
  let addFn (p : i.2 × i.2 × i.2) : MvPolynomial i.2 R := X p.1 + X p.2.1 - X p.2.2
  let mulFn (p : i.2 × i.2 × i.2) : MvPolynomial i.2 R := X p.1 * X p.2.1 - X p.2.2
  let baseFn (p : i.1 × i.2) : MvPolynomial i.2 R := C p.1.val - X p.2
  refine ((Set.finite_range addFn).union
    ((Set.finite_range mulFn).union (Set.finite_range baseFn))).subset ?_
  intro p hp
  cases hp with
  | plus x y z _ => exact .inl ⟨⟨x, y, z⟩, rfl⟩
  | times x y z _ => exact .inr (.inl ⟨⟨x, y, z⟩, rfl⟩)
  | base r x _ => exact .inr (.inr ⟨⟨r, x⟩, rfl⟩)

lemma fp_base : (base a i).hom.FinitePresentation := by
  have : (ideal a i).FG := Submodule.fg_span (rel_finite a i)
  change (algebraMap R (MvPolynomial i.2 R ⧸ ideal a i)).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.quotient this)

/-- Solutions of the graph relations. -/
structure Piece (S : CommRingCat.{u}) where
  f : R ⟶ S
  g : i.2 → S
  add (x y z : i.2) (h : x.val + y.val = z.val) : g x + g y = g z
  mul (x y z : i.2) (h : x.val * y.val = z.val) : g x * g y = g z
  base (r : i.1) (x : i.2) (h : a r = x.val) : f r = g x

lemma rel_eq {x y : MvPolynomial i.2 R} (h : Rel a i (x - y)) :
    Ideal.Quotient.mk (ideal a i) x = Ideal.Quotient.mk (ideal a i) y :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span h)

abbrev piece : Piece a i (stage a i) where
  f := base a i
  g := mark a i
  add x y z h := (map_add _ _ _).symm.trans (rel_eq a i (.plus x y z h))
  mul x y z h := (map_mul _ _ _).symm.trans (rel_eq a i (.times x y z h))
  base r x h := rel_eq a i (.base r x h)

variable {a i}

lemma hom_ext (f g : stage a i ⟶ S)
    (hb : base a i ≫ f = base a i ≫ g) (hm : ∀ x, f (mark a i x) = g (mark a i x)) :
    f = g :=
  CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (ringHom_ext (ConcreteCategory.congr_hom hb) hm))

def Piece.lift (p : Piece a i S) : stage a i ⟶ S :=
  CommRingCat.ofHom <| Ideal.Quotient.lift _ (eval₂Hom p.f.hom p.g) <| by
    have : ideal a i ≤ RingHom.ker (eval₂Hom p.f.hom p.g) := by
      rw [ideal, Ideal.span_le]
      intro z hz
      change eval₂Hom p.f.hom p.g z = 0
      cases hz with
      | plus x y z h => simp [p.add x y z h]
      | times x y z h => simp [p.mul x y z h]
      | base r x h => simpa [sub_eq_zero] using p.base r x h
    exact fun _ hz => this hz

lemma lift_base (p : Piece a i S) :
    base a i ≫ p.lift = p.f := by
  ext r
  exact eval₂Hom_C _ _ _

lemma lift_mark (p : Piece a i S) (x) :
    p.lift (mark a i x) = p.g x :=
  eval₂Hom_X' _ _ _

variable (a i)

def aug : stage a i ⟶ A :=
  Piece.lift ⟨a, Subtype.val, fun _ _ _ => id, fun _ _ _ => id, fun _ _ => id⟩

lemma aug_base : base a i ≫ aug a i = a := lift_base _

lemma aug_mark (x) : aug a i (mark a i x) = x := lift_mark _ _

variable {a i} {b : S ⟶ B} {j : Index S B}

section

variable {f : R ⟶ S} {g : A ⟶ B}

def map (w : CommSq f a b g) (hf : Set.MapsTo f i.1 j.1) (hg : Set.MapsTo g i.2 j.2) :
    stage a i ⟶ stage b j :=
  Piece.lift {
    f := f ≫ base b j
    g x := mark b j ⟨g x, hg x.2⟩
    add x y _ h := (piece b j).add _ _ _
      ((map_add g.hom x.val y.val).symm.trans (congrArg g h))
    mul x y _ h := (piece b j).mul _ _ _
      ((map_mul g.hom x.val y.val).symm.trans (congrArg g h))
    base r _ h := (piece b j).base ⟨_, hf r.2⟩ _
      ((ConcreteCategory.congr_hom w.w r).trans (congrArg g h)) }

variable (w : CommSq f a b g) (hf : Set.MapsTo f i.1 j.1) (hg : Set.MapsTo g i.2 j.2)

@[reassoc]
lemma map_base : base a i ≫ map w hf hg = f ≫ base b j := lift_base _

lemma map_mark (x) :
    map w hf hg (mark a i x) = mark b j ⟨g x, hg x.2⟩ := lift_mark _ _

lemma map_aug : map w hf hg ≫ aug b j = aug a i ≫ g := by
  apply hom_ext
  · rw [map_base_assoc, aug_base, w.w, ← Category.assoc (base a i), aug_base]
  · intro x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, map_mark, aug_mark, aug_mark]

end

variable (a)

section
variable {j : Index R A}

def step (h : i ≤ j) : stage a i ⟶ stage a j :=
  map (show CommSq (𝟙 _) a a (𝟙 _) from ⟨by simp⟩) (fun _ hx => h.1 hx) (fun _ hx => h.2 hx)

@[reassoc]
lemma step_base (h : i ≤ j) : base a i ≫ step a h = base a j :=
  (map_base ..).trans (Category.id_comp _)

lemma step_mark (h : i ≤ j) (x) :
    step a h (mark a i x) = mark a j ⟨x, h.2 x.2⟩ := map_mark ..

lemma step_aug (h : i ≤ j) : step a h ≫ aug a j = aug a i :=
  (map_aug ..).trans (Category.comp_id _)

end

@[implicit_reducible]
def sequence : RingTower (Index R A) where
  obj := stage a
  map := step a
  map_refl i :=
    hom_ext _ _ ((step_base ..).trans (Category.comp_id _).symm) (fun _ => step_mark ..)
  map_comp _ _ := by
    apply hom_ext
    · rw [step_base_assoc, step_base, step_base]
    · intro x
      rw [ConcreteCategory.comp_apply, step_mark, step_mark, step_mark]

lemma stage_induction {P : stage a i → Prop}
    (base : ∀ r, P (base a i r))
    (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P (x * mark a i y))
    (z) : P z := by
  obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := ideal a i)) z
  induction p using MvPolynomial.induction_on with
  | C => exact base _
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | mul_X _ _ hx => rw [map_mul]; exact mul _ _ hx

open Filter Classical

lemma indexDirected (R A : CommRingCat.{u}) : IsDirectedOrder (Index R A) := by
  unfold Index
  exact inferInstance

lemma eventual_fst (r : R) : ∀ᶠ i : Index R A in atTop, r ∈ i.1 :=
  (eventually_ge_atTop (({r}, ∅) : Index R A)).mono fun _ h => h.1 (Finset.mem_singleton_self _)

lemma eventual_snd (x : A) : ∀ᶠ i : Index R A in atTop, x ∈ i.2 :=
  (eventually_ge_atTop ((∅, {x}) : Index R A)).mono fun _ h => h.2 (Finset.mem_singleton_self _)

/-- Every element reduces to a marked element after finitely many stages. -/
lemma eventual_mark (x : stage a i) :
    ∀ᶠ j in atTop, ∃ (h : i ≤ j) (y : j.2),
      y.val = aug a i x ∧ step a h x = mark a j y := by
  revert x; apply stage_induction
  · intro r
    filter_upwards [eventually_ge_atTop i, eventual_fst r, eventual_snd (a r)]
      with j h hr hx
    refine ⟨h, ⟨_, hx⟩, (ConcreteCategory.congr_hom (aug_base a i) r).symm, ?_⟩
    exact (ConcreteCategory.congr_hom (step_base a h) r).trans
      ((piece a j).base ⟨_, hr⟩ _ rfl)
  · intro x y hx hy
    filter_upwards [hx, hy, eventual_snd (aug a i (x + y))] with j hx hy hz
    obtain ⟨h, t, ht, et⟩ := hx
    obtain ⟨_, u, hu, eu⟩ := hy
    refine ⟨h, ⟨_, hz⟩, rfl, ?_⟩
    rw [map_add, et, eu]
    exact (piece a j).add _ _ _ (by simp [ht, hu])
  · intro x y hx
    filter_upwards [hx, eventual_snd (aug a i (x * mark a i y))] with j hx hz
    obtain ⟨h, t, ht, et⟩ := hx
    refine ⟨h, ⟨_, hz⟩, rfl, ?_⟩
    rw [map_mul, et, step_mark]
    exact (piece a j).mul _ _ _ (by dsimp only; rw [ht, map_mul, aug_mark])

variable {I : Type u} [Preorder I]

@[implicit_reducible]
def tower {r : I → Index R A} (hr : Monotone r) : RingTower (WithTop I) :=
  ((sequence a).reindex r hr).withTop (fun _ => aug a _)
    (fun _ _ h => step_aug a (hr h))

variable {r : I → Index R A} (hr : Monotone r)

lemma good [Nonempty I] [IsDirectedOrder I] (hc : Tendsto r atTop atTop) :
    (tower a hr).Good := by
  apply RingTower.good_withTop
  · intro x
    obtain ⟨j, hj⟩ := (hc.eventually (eventual_snd x)).exists
    exact ⟨j, _, aug_mark a _ ⟨x, hj⟩⟩
  · intro i x y e
    obtain ⟨j, hj, ⟨_, t, ht, et⟩, _, u, hu, eu⟩ :=
      ((eventually_ge_atTop i).and
        (hc.eventually ((eventual_mark a x).and (eventual_mark a y)))).exists
    obtain rfl : t = u := Subtype.ext (ht.trans (e.trans hu.symm))
    exact ⟨j, hj, et.trans eu.symm⟩

@[implicit_reducible]
def fromBase : ∀ k, R ⟶ (tower a hr).obj k :=
  WithTop.recTopCoe a (fun _ => base a _)

lemma fromBase_natural {k l} (h : k ≤ l) :
    fromBase a hr k ≫ (tower a hr).map h = fromBase a hr l := by
  cases k using WithTop.recTopCoe with
  | top =>
    cases l using WithTop.recTopCoe
    · simp
    · exact (WithTop.not_top_le_coe _ h).elim
  | coe k =>
    cases l using WithTop.recTopCoe
    · exact aug_base a _
    · exact step_base a (hr (WithTop.coe_le_coe.mp h))

lemma fp_fromBase {k} (hk : k ≠ ⊤) :
    (fromBase a hr k).hom.FinitePresentation := by
  obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hk
  exact fp_base a _

/-- Canonical tower, with no reindexing. -/
abbrev standard := tower a (I := Index R A) (r := id) monotone_id

instance : (standard a).Good := good a _ tendsto_id

variable {a}
  {s : I → Index S B} (hs : Monotone s)
  {f : R ⟶ S} {g : A ⟶ B} (w : CommSq f a b g)
  (hf : ∀ k, Set.MapsTo f (r k).1 (s k).1)
  (hg : ∀ k, Set.MapsTo g (r k).2 (s k).2)

@[implicit_reducible]
def towerMap : ∀ k, (tower a hr).obj k ⟶ (tower b hs).obj k :=
  WithTop.recTopCoe g (fun k => map w (hf k) (hg k))

lemma towerMap_base (k) :
    fromBase a hr k ≫ towerMap hr hs w hf hg k = f ≫ fromBase b hs k := by
  cases k using WithTop.recTopCoe
  · exact w.w.symm
  · exact map_base w (hf _) (hg _)

lemma towerMap_natural {k l} (h : k ≤ l) :
    towerMap hr hs w hf hg k ≫ (tower b hs).map h =
      (tower a hr).map h ≫ towerMap hr hs w hf hg l := by
  cases k using WithTop.recTopCoe with
  | top =>
    cases l using WithTop.recTopCoe
    · simp
    · exact (WithTop.not_top_le_coe _ h).elim
  | coe k =>
    cases l using WithTop.recTopCoe with
    | top => exact map_aug w (hf k) (hg k)
    | coe l =>
      have e := WithTop.coe_le_coe.mp h
      change map w (hf k) (hg k) ≫ step b (hs e) = step a (hr e) ≫ map w (hf l) (hg l)
      apply hom_ext
      · rw [map_base_assoc, step_base, step_base_assoc, map_base]
      · intro x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, step_mark, map_mark,
          map_mark, step_mark]

lemma exists_indices (f : R ⟶ S) (g : A ⟶ B) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (r : I → Index R A) (s : I → Index S B), Monotone r ∧ Tendsto r atTop atTop ∧
      Monotone s ∧ Tendsto s atTop atTop ∧
      (∀ k, Set.MapsTo f (r k).1 (s k).1) ∧ (∀ k, Set.MapsTo g (r k).2 (s k).2) := by
  let I := Index R A × Index S B
  let s : I → Index S B := fun i =>
    (i.1.1.image f ∪ i.2.1, i.1.2.image g ∪ i.2.2)
  have hs : Monotone s := fun _ _ h =>
    ⟨Finset.union_subset_union (Finset.image_subset_image h.1.1) h.2.1,
     Finset.union_subset_union (Finset.image_subset_image h.1.2) h.2.2⟩
  have hr : Monotone (Prod.fst (α := Index R A) (β := Index S B)) := fun _ _ h => h.1
  exact ⟨I, _, inferInstance, inferInstance, Prod.fst, s, hr,
    hr.tendsto_atTop_atTop (fun i => ⟨(i, ∅, ∅), le_rfl⟩), hs,
    hs.tendsto_atTop_atTop (fun i => ⟨((∅, ∅), i), Finset.subset_union_right,
      Finset.subset_union_right⟩),
    fun k _ hx => Finset.subset_union_left (Finset.mem_image_of_mem _ hx),
    fun k _ hx => Finset.subset_union_left (Finset.mem_image_of_mem _ hx)⟩

end OAI.NumberTheory.Transcendence.Spread.FPApprox

namespace OAI.NumberTheory.Transcendence.Deep

open Spread FPApprox

variable {X Y X' Y' : PairScheme}

/-- Approximation by affine pairs, fp at each stage. -/
def HasFPModel (a : X ⟶ Y) : Prop :=
  ∃ (I : Type) (_ : Preorder I) (_ : OrderTop I) (_ : Stages I)
    (T : PairTower I) (p : ∀ i, T.obj i ⟶ Y) (e : X ≅ T.obj ⊤),
    T.Good ∧ (∀ ⦃i j⦄ (h : i ≤ j), T.map h ≫ p i = p j) ∧
    e.hom ≫ p ⊤ = a ∧
    (∀ i, PairAffine (T.obj i)) ∧ (∀ i, i ≠ ⊤ → pairFP (p i))

lemma HasFPModel.of_iso (a : X ⟶ Y) {a' : X' ⟶ Y'} (h : HasFPModel a')
    (x : X ≅ X') (y : Y ≅ Y') (w : x.hom ≫ a' = a ≫ y.hom) :
    HasFPModel a := by
  obtain ⟨I, _, _, s, T, p, e, good, hp, he, aff, fp⟩ := h
  refine ⟨I, _, _, s, T, fun i => p i ≫ y.inv, x ≪≫ e, good,
    fun _ _ h => by rw [← Category.assoc, hp h], ?_, aff,
    fun i hi => pairFP.comp_mem _ _ (fp i hi) (pairFP.of_isIso y.inv)⟩
  rw [Iso.trans_hom, Category.assoc, ← Category.assoc e.hom, he, ← Category.assoc, w,
    Category.assoc, y.hom_inv_id, Category.comp_id]

section

variable {R A S B : CommRingCat.{0}}

abbrev pairSpecMap {f : R ⟶ S} {a : R ⟶ A} {b : S ⟶ B} {g : A ⟶ B}
    (w : CommSq f a b g) :
    Arrow.mk (Spec.map g) ⟶ Arrow.mk (Spec.map f) :=
  Arrow.homMk (Spec.map b) (Spec.map a) <| (Spec.map_comp ..).symm.trans <|
    (congrArg Spec.map w.w).trans (Spec.map_comp ..)

private lemma fp_spec (a : R ⟶ A) (h : a.hom.FinitePresentation) :
    IsFP (Spec.map a) :=
  letI := (LocallyOfFinitePresentation.SpecMap_iff a).mpr h
  {}

lemma hasFPModel_spec {f : R ⟶ S} {a : R ⟶ A} {b : S ⟶ B} {g : A ⟶ B}
    (w : CommSq f a b g) : HasFPModel (pairSpecMap w) := by
  obtain ⟨I, _, _, _, r, s, hr, hr', hs, hs', hf, hg⟩ := exists_indices f g
  have := good a hr hr'
  have := good b hs hs'
  have hn : (tower b hs).spec.Natural (tower a hr).spec
      (fun k => Spec.map (towerMap hr hs w hf hg k)) := by
    intro k l h
    rw [RingTower.spec_map, RingTower.spec_map, ← Spec.map_comp, ← Spec.map_comp,
      towerMap_natural]
  let T := PairTower.ofNatural _ _ hn
  let p (k) : T.obj k ⟶ Arrow.mk (Spec.map f) :=
    pairSpecMap ⟨(towerMap_base hr hs w hf hg k).symm⟩
  exact ⟨WithTop I, _, _, inferInstance, T, p, Iso.refl _, inferInstance,
    (fun k l h => Arrow.hom_ext _ _
      ((Spec.map_comp ..).symm.trans (congrArg Spec.map (fromBase_natural b hs h)))
      ((Spec.map_comp ..).symm.trans (congrArg Spec.map (fromBase_natural a hr h)))),
    Category.id_comp (p ⊤),
    (fun k =>
      ⟨(inferInstance : IsAffine ((tower b hs).spec.obj k)),
        (inferInstance : IsAffine ((tower a hr).spec.obj k))⟩),
    fun k hk => ⟨fp_spec _ (fp_fromBase b hs hk), fp_spec _ (fp_fromBase a hr hk)⟩⟩

end

def PairAffine.isoSpec (hx : PairAffine X) :
    X ≅ Arrow.mk (Spec.map X.hom.appTop) :=
  letI := hx.left
  letI := hx.right
  Arrow.isoMk X.left.isoSpec X.right.isoSpec (Scheme.toSpecΓ_naturality _).symm

theorem PairAffine.hasFPModel (hx : PairAffine X) (hy : PairAffine Y) (a : X ⟶ Y) :
    HasFPModel a :=
  let w : CommSq Y.hom.appTop a.right.appTop a.left.appTop X.hom.appTop :=
    ⟨by rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, Arrow.w]⟩
  (hasFPModel_spec w).of_iso a hx.isoSpec hy.isoSpec (Arrow.hom_ext _ _
    (Scheme.toSpecΓ_naturality a.left).symm
    (Scheme.toSpecΓ_naturality a.right).symm)

end OAI.NumberTheory.Transcendence.Deep

namespace OAI.NumberTheory.Transcendence.Deep

open CategoryTheory.Limits Spread

universe u v w

/-! ## Application to valuation sites -/

variable {I : Type} [Preorder I]

namespace ValCellDescent

variable {J : Type u} [Category.{v} J]
    {A : PairScheme} {X : J ⥤ PairScheme}
    (x : X ⟶ (Functor.const J).obj A)
    (E : Coeffs.{1,w} (valSites.pre X))

/-- Base change of the diagram along a tower. -/
structure BaseChange (I : Type) [Preorder I] (A : PairScheme) where
  T : PairTower I
  a : ∀ i, T.obj i ⟶ A
  comm ⦃i j⦄ (h : i ≤ j) : T.map h ≫ a i = a j

abbrev π (j : J) : X.obj j ⟶ A := x.app j

variable (b : BaseChange I A)

@[implicit_reducible]
def diag (i : I) : J ⥤ PairScheme where
  obj j := pullback (π x j) (b.a i)
  map f := pullback.map _ _ _ _ (X.map f) (𝟙 _) (𝟙 _) (x.naturality f).symm (by simp)
  map_id _ := by apply pullback.hom_ext <;> simp
  map_comp _ _ := by
    apply pullback.hom_ext
    · simp [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp [pullback.map, pullback.lift_snd]

@[reassoc]
lemma diag_fst (i : I) {j k} (f : j ⟶ k) :
    (diag x b i).map f ≫ pullback.fst .. = pullback.fst .. ≫ X.map f :=
  pullback.lift_fst ..

@[reassoc]
lemma diag_snd (i : I) {j k} (f : j ⟶ k) :
    (diag x b i).map f ≫ pullback.snd .. = pullback.snd .. ≫ 𝟙 _ :=
  pullback.lift_snd ..

def fst (i : I) : diag x b i ⟶ X where
  app _ := pullback.fst ..
  naturality _ _ f := diag_fst x b i f

def snd (i : I) : diag x b i ⟶ (Functor.const J).obj (b.T.obj i) where
  app _ := pullback.snd ..
  naturality _ _ f := diag_snd x b i f

variable {i k l : I}

@[implicit_reducible]
def tr (h : i ≤ k) : diag x b k ⟶ diag x b i where
  app j := b.T.pbMap (π x j) b.comm h
  naturality j j' f := by
    apply pullback.hom_ext
    · simp [PairTower.pbMap_fst, PairTower.pbMap_fst_assoc, diag_fst]
    · simp [PairTower.pbMap_snd, diag_snd, diag_snd_assoc]

lemma tr_fst (h : i ≤ k) : tr x b h ≫ fst x b i = fst x b k :=
  NatTrans.ext (funext fun j => b.T.pbMap_fst (π x j) b.comm h)

lemma tr_refl (i : I) : tr x b (le_refl i) = 𝟙 _ :=
  NatTrans.ext (funext fun j => (b.T.pb (π x j) b.comm).map_refl i)

lemma tr_trans (h : i ≤ k) (e : k ≤ l) :
    tr x b (h.trans e) = tr x b e ≫ tr x b h :=
  NatTrans.ext (funext fun j => ((b.T.pb (π x j) b.comm).map_comp h e).symm)

/-- Pull the coefficients back to each stage. -/
@[implicit_reducible]
def obj (i : I) : Coeffs (valSites.pre (diag x b i)) :=
  (valSites.preMap (fst x b i)).pullCoeffs E

def cap (i : I) : E.Arrow (obj x E b i) :=
  (valSites.preMap (fst x b i)).pullArrow E

lemma pull_cap (i : I) : (cap x E b i).IsPull :=
  (valSites.preMap (fst x b i)).isPull_pullArrow E

lemma cap_base (i : I) : (cap x E b i).base = valSites.preMap (fst x b i) := rfl

@[implicit_reducible]
def step (h : i ≤ k) : (obj x E b i).Arrow (obj x E b k) :=
  (pull_cap x E b i).factor (cap x E b k) (valSites.preMap (tr x b h))
    (by rw [cap_base, cap_base, ← Sites.preMap_comp, tr_fst])

lemma step_base (h : i ≤ k) : (step x E b h).base = valSites.preMap (tr x b h) := rfl

lemma step_cap (h : i ≤ k) : (step x E b h).comp (cap x E b i) = cap x E b k :=
  Coeffs.Arrow.IsPull.factor_comp ..

lemma pull_step (h : i ≤ k) : (step x E b h).IsPull :=
  (pull_cap x E b i).of_comp (by rw [step_cap]; exact pull_cap _ _ _ _)

lemma step_refl (i : I) : step x E b (le_refl i) = .id _ :=
  (pull_cap x E b i).cancel (by simp [step_base, tr_refl]) (by simp [step_cap])

lemma step_trans (h : i ≤ k) (e : k ≤ l) :
    step x E b (h.trans e) = (step x E b e).comp (step x E b h) :=
  (pull_cap x E b i).cancel
    (by rw [Coeffs.Arrow.comp_base, step_base, step_base, step_base, tr_trans, Sites.preMap_comp])
    (by rw [step_cap, Coeffs.Arrow.comp_assoc, step_cap, step_cap])

variable [OrderTop I] [Stages I]

@[implicit_reducible]
def sys (j : J) :
    SiteTower.Sys (b.T.pb (π x j) b.comm).sites where
  obj i := (obj x E b i).obj j
  tip := (obj x E b ⊤).obj j
  step' h := ((step x E b h).app j).hom
  proj' _ := ((step x E b le_top).app j).hom
  step_refl' i := congrArg (fun u => u.app j) (step_refl x E b i)
  step_trans' h e := congrArg (fun u => u.app j) (step_trans x E b h e)
  step_proj' h := congrArg (fun u => u.app j) (step_trans x E b h le_top).symm

lemma stalk (j : J) : (sys x E b j).OnStalks :=
  (sys x E b j).onStalks_of_qiso fun _ p => Cx.Hom.qiso_of_bijective _ (pull_step x E b le_top j p)

omit [Stages I] in
lemma ge (j : J) {d} (bd : (E.obj j).IsGE d) : (sys x E b j).IsGE d :=
  ⟨fun _ _ => bd _, fun _ => bd _⟩

variable [ValCompactness] [Approximation.{0}] [SiteTower.Continuity.{1,1,0,w,w}]

lemma colim [b.T.Good]
    (ha : PairQCQS A) (hx : ∀ j, PairQCQS (X.obj j))
    (bd : ∀ j, (E.obj j).BoundedBelow) (c : Cell J) :
    Cx.IsHColim (I := Stage I)
      (fun i k h => c.cohNat (step x E b (h : i.val ≤ k.val)).rg)
      (fun _ => c.cohNat (step x E b le_top).rg) := by
  refine c.isHColim_cohNat _ _ (fun i => ?_) (fun h e => ?_) (fun h => ?_) ?_
  · rw [step_refl, Coeffs.Arrow.rg_id]
  · rw [← Coeffs.Arrow.rg_comp, ← step_trans]
  · rw [← Coeffs.Arrow.rg_comp, ← step_trans]
  · intro u
    obtain ⟨d, hd⟩ := bd (c.X u)
    have := b.T.good_pb (π x (c.X u)) b.comm (hx _) ha
    exact (b.T.pb (π x (c.X u)) b.comm).continuous
      (sys x E b (c.X u)) d (ge x E b _ hd) (stalk x E b _)

variable {x E}

/-- Descent of vanishing along a tower. -/
lemma killed_stage [b.T.Good]
    (ha : PairQCQS A) (hx : ∀ j, PairQCQS (X.obj j))
    (bd : ∀ j, (E.obj j).BoundedBelow)
    {c : Cell J} {n} {ξ : (c.coh E.Rsections).H n} (h : KilledOver x ξ (b.a ⊤)) :
    ∃ i ≠ ⊤, KilledOver x ξ (b.a i) := by
  let v i := (c.cohNat (cap x E b i).rg).H n ξ
  have kv i : KilledOver x ξ (b.a i) ↔ v i = 0 :=
    KilledOver.cartesian_iff (fst x b i) (snd x b i) (fun _ => IsPullback.of_hasPullback ..)
      (cap x E b i) rfl (pull_cap x E b i)
  have move {i k} (h : i ≤ k) : (c.cohNat (step x E b h).rg).H n (v i) = v k := by
    unfold v
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cell.cohNat_comp,
      ← Coeffs.Arrow.rg_comp, step_cap]
  obtain ⟨i, hi⟩ := exists_stage I
  obtain ⟨k, hik, hk⟩ := (colim x E b ha hx bd c n).eq_zero
    (i := ⟨i, hi⟩) (x := v i) ((move le_top).trans ((kv _).mp h))
  exact ⟨k, k.2, (kv _).mpr ((move hik).symm.trans hk)⟩

theorem assemblyStep : ValCellDescent.{u,v,w} where
  descends := by
    intro J _ A B X x E c n ξ a ha hb hx bd h
    obtain ⟨I, _, _, _, T, p, e, good, comm, rfl, aff, fp⟩ := hb.hasFPModel ha a
    have ht : KilledOver x ξ (e.inv ≫ e.hom ≫ p ⊤) := h.precomp e.inv
    rw [Iso.inv_hom_id_assoc] at ht
    let b : BaseChange I A := ⟨T, p, comm⟩
    have : b.T.Good := good
    obtain ⟨i, hi, hv⟩ := killed_stage b ha.qcqs hx bd ht
    exact ⟨_, p i, e.hom ≫ T.map le_top, aff i, fp i hi, by rw [Category.assoc, comm], hv⟩

end ValCellDescent
end OAI.NumberTheory.Transcendence.Deep
