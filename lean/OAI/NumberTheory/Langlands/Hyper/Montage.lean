module

public import OAI.NumberTheory.Langlands.Hyper.Stable
public import OAI.NumberTheory.Langlands.Hyper.Reel

/-!
# Assembling stable internal grades

Direct sum of compatible pieces of coefficient dgas.
Paper 3 §23 (for the remarks regarding hypercohomology
of all internal grades together). Not needed to interpret
any fixed internal grade.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory
variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {I : Type} [LinearOrder I]

/-- Bigraded assembly data. -/
structure Montage (k : Type) [Field k] (C : Type 1) [SmallCategory C]
    (I : Type) [LinearOrder I] where
  A (i : I) : CDGA k C
  gr (i) : InternalAlg (A i)
  f {i j} (h : i ≤ j) : (A j).Hom (A i)
  pres {i j} (h : i ≤ j) : (gr j).Pres (gr i).toInternal (f h).cycle
  id i X x : (f (le_refl i)).app X x = x
  comp {i j k} (h : i ≤ j) (g : j ≤ k) (X x) :
    (f h).app X ((f g).app X x) = (f (h.trans g)).app X x

namespace Montage

variable (M : Montage k C I) {X Y : C}

abbrev Prod (X) := ∀ i, (M.A i).obj X

structure Pure (m n : ℤ) (x : M.Prod X) : Prop where
  extl i : ((M.A i).str X).Homog m (x i)
  intl i : ((M.gr i).gr X).Homog n (x i)
  compat {i j} (h : i ≤ j) : (M.f h).app X (x j) = x i

inductive Finite : M.Prod X → Prop
  | pure {m n x} (hx : M.Pure m n x) : Finite x
  | add {x y} (hx : Finite x) (hy : Finite y) : Finite (x+y)

lemma pure_one : M.Pure 0 0 (1 : M.Prod X) where
  extl i := ((M.A i).str X).homog_one
  intl i t := by rw [Pi.one_apply, (M.gr i).one, zpow_zero, one_smul]
  compat _ := map_one _

variable {M} {m m' n n' : ℤ} {x y : M.Prod X}

lemma Pure.smul (hx : M.Pure m n x) (c : k) : M.Pure m n (c • x) where
  extl i := (((M.A i).str X).piece m).smul_mem _ (hx.extl i)
  intl i := (((M.gr i).gr X).piece n).smul_mem _ (hx.intl i)
  compat h := by rw [Pi.smul_apply, map_smul, hx.compat h, Pi.smul_apply]

lemma Pure.mul (hx : M.Pure m n x) (hy : M.Pure m' n' y) :
    M.Pure (m+m') (n+n') (x*y) where
  extl i := ((M.A i).str X).homog_mul (hx.extl i) (hy.extl i)
  intl i t := by
    rw [Pi.mul_apply, (M.gr i).mul, hx.intl i t, hy.intl i t, zpow_add₀ (Units.ne_zero t),
      smul_mul_assoc, mul_smul_comm, smul_smul]
  compat h := by rw [Pi.mul_apply, map_mul, hx.compat h, hy.compat h, Pi.mul_apply]

lemma Finite.mul (hx : M.Finite x) (hy : M.Finite y) : M.Finite (x*y) := by
  induction hx with
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | pure hx =>
    induction hy with
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | pure hy => exact .pure (hx.mul hy)

variable (M)

def frame (X) : Subalgebra k (M.Prod X) where
  carrier := {x | M.Finite x}
  add_mem' := Finite.add
  mul_mem' := Finite.mul
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact .pure (M.pure_one.smul c)

def lift (f : ∀ i, (M.A i).obj X →ₗ[k] (M.A i).obj Y)
    (hf : ∀ {m n x}, M.Pure m n x → M.Finite (fun i => f i (x i))) :
    M.frame X →ₗ[k] M.frame Y where
  toFun x := ⟨fun i => f i (x.val i), by
    obtain ⟨x, hx⟩ := x
    change M.Finite x at hx
    change M.Finite (fun i => f i (x i))
    induction hx with
    | pure hx => exact hf hx
    | add _ _ hx hy =>
      simp only [Pi.add_apply, map_add]
      exact hx.add hy⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (f i) ..)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (f i) ..)

def extScale (X) (t : kˣ) : M.frame X →ₗ[k] M.frame X :=
  M.lift (fun i => ((M.A i).str X).scale t) fun {m n x} hx => by
    simp only [hx.extl _ t]
    exact .pure (hx.smul _)

def intScale (X) (t : kˣ) : M.frame X →ₗ[k] M.frame X :=
  M.lift (fun i => ((M.gr i).gr X).scale t) fun hx => by
    simp only [hx.intl _ t]
    exact .pure (hx.smul _)

lemma induction {P : M.frame X → Prop}
    (pure : ∀ m n x, M.Pure m n x.val → P x)
    (add : ∀ x y, P x → P y → P (x+y))
    (x) : P x := by
  obtain ⟨x, hx⟩ := x
  change M.Finite x at hx
  induction hx with
  | pure hx => exact pure _ _ _ hx
  | add _ _ hx hy => exact add _ _ hx hy

def extGrade (X) : Grade k (M.frame X) where
  scale := M.extScale X
  spanning _ p := M.induction fun m _ x hx =>
    p m x (fun t => Subtype.ext (funext fun i => hx.extl i t))

def intGrade (X) : Grade k (M.frame X) where
  scale := M.intScale X
  spanning _ p := M.induction fun _ n x hx =>
    p n x (fun t => Subtype.ext (funext fun i => hx.intl i t))

lemma component {x : M.frame X} (hx : (M.extGrade X).Homog m x) (i) :
    ((M.A i).str X).Homog m (x.val i) :=
  fun t => congrFun (congrArg Subtype.val (hx t)) i

def d (X) : M.frame X →ₗ[k] M.frame X :=
  M.lift (fun i => ((M.A i).str X).d) fun hx =>
    .pure ⟨fun i => ((M.A i).str X).degree_d.homog (hx.extl i),
      fun i => ((M.gr i).d X).pres (hx.intl i),
      fun h => by rw [← DGA.Hom.commute, hx.compat]⟩

def str (X) : DGA k (M.frame X) where
  toGrade := M.extGrade X
  homog_one t := Subtype.ext (funext fun i => ((M.A i).str X).homog_one t)
  mult _ _ _ := Subtype.ext (funext fun i => ((M.A i).str X).mult ..)
  comm hx _ := Subtype.ext (funext fun i => ((M.A i).str X).comm (M.component hx i) _)
  d := M.d X
  degree_d _ _ := Subtype.ext (funext fun i => ((M.A i).str X).degree_d ..)
  dd _ := Subtype.ext (funext fun i => ((M.A i).str X).dd _)
  leibniz _ _ := Subtype.ext (funext fun i => ((M.A i).str X).leibniz ..)

def res (g : X ⟶ Y) : M.frame Y →ₗ[k] M.frame X :=
  M.lift (fun i => ((M.A i).res g).toLinearMap) fun hx =>
    .pure ⟨fun i => ((M.A i).res g).homog (hx.extl i),
      fun i => ((M.gr i).res g).pres (hx.intl i),
      fun h => ((M.f h).natural g _).symm.trans (congrArg _ (hx.compat h))⟩

/-- Direct sum of compatible bidegrees. -/
def sum : CDGA k C where
  obj X := M.frame X
  str := M.str
  res g := {
    toAlgHom := AlgHom.ofLinearMap (M.res g)
      (Subtype.ext (funext fun i => map_one ((M.A i).res g)))
      (fun _ _ => Subtype.ext (funext fun i => map_mul ((M.A i).res g) _ _))
    degree _ _ := Subtype.ext (funext fun i => ((M.A i).res g).degree ..)
    commute' _ := Subtype.ext (funext fun i => ((M.A i).res g).commute _)
  }
  res_id _ _ := Subtype.ext (funext fun i => (M.A i).res_id ..)
  res_comp _ _ _ := Subtype.ext (funext fun i => (M.A i).res_comp ..)

def internal : InternalAlg M.sum where
  gr := M.intGrade
  res _ _ _ := Subtype.ext (funext fun i => (M.gr i).res ..)
  spin _ _ _ _ := Subtype.ext (funext fun i => (M.gr i).spin ..)
  d _ _ _ := Subtype.ext (funext fun i => (M.gr i).d ..)
  one _ _ := Subtype.ext (funext fun i => (M.gr i).one ..)
  mul _ _ _ _ := Subtype.ext (funext fun i => (M.gr i).mul ..)

/-- Projection at a level. -/
def eval (i) : M.sum.Hom (M.A i) where
  app X := {
    toAlgHom := (Pi.evalAlgHom k _ i).comp (M.frame X).val
    degree := Grade.degree_zero_iff.mpr fun _ _ => rfl
    commute' _ := rfl
  }
  natural _ _ := rfl

lemma eval_app (i) (x : M.frame X) : (M.eval i).app X x = x.val i := rfl

lemma eval_pres (i) : M.internal.Pres (M.gr i).toInternal (M.eval i).cycle :=
  fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma compat (x : M.frame X) {i j} (h : i ≤ j) :
    (M.f h).app X (x.val j) = x.val i :=
  M.induction (fun _ _ _ hx => hx.compat h)
    (fun _ _ hx hy => (map_add _ _ _).trans (congrArg₂ _ hx hy)) x

lemma eval_comp {i j} (h : i ≤ j) : (M.f h).comp (M.eval j) = M.eval i := by
  ext X x
  exact M.compat x h

variable [CharZero k] (i : I) (d : ℤ)
  (s : ∀ j (h : i ≤ j), (M.gr j).Through (M.gr i).toInternal d (M.f h).cycle)
include s

private lemma pure_lift (hn : n ≤ d) {x}
    (hx : ((M.gr i).gr X).Homog n x) (hz : ((M.A i).str X).Homog m x) :
    ∃ y, (M.internal.gr X).Homog n y ∧ (M.eval i).app X y = x := by
  have aux j : ∃ y, ((M.gr j).gr X).Homog n y ∧ ((M.A j).str X).Homog m y ∧
      (∀ h : i ≤ j, (M.f h).app X y = x) ∧
      (∀ h : j ≤ i, (M.f h).app X x = y) := by
    rcases lt_or_ge i j with h|h
    · exact ⟨_, ((s j h.le).pres_back X).pres hx, ((s j h.le).back.degree X).pres hz,
        fun _ => (s j h.le X).back_right hn hx, fun k => (h.not_ge k).elim⟩
    · refine ⟨(M.f h).app X x, (M.pres h X).pres hx, ((M.f h).app X).homog hz,
        fun _ => ?_, fun _ => rfl⟩
      rw [M.comp, M.id]
  choose y hy hu hi hl using aux
  have p : M.Pure m n y := by
    refine ⟨hu, hy, ?_⟩
    intro j k h
    rcases le_total i j with a|a
    · refine (s j a X).inj hn ((M.pres h X).pres (hy _)) (hy _) ?_
      change (M.f a).app X ((M.f h).app X _) = (M.f a).app X _
      rw [M.comp, hi, hi]
    rcases le_total i k with b|b
    · rw [← hl j a, ← hi k b, M.comp]
    rw [← hl k b, M.comp, hl]
  exact ⟨⟨y, .pure p⟩, fun t => Subtype.ext (funext fun i => hy i t),
    (hl i le_rfl).symm.trans (M.id ..)⟩

/-- Projection is an isomorphism in the stable range, already on coefficients. -/
theorem through :
    M.internal.Through (M.gr i).toInternal d (M.eval i).cycle := by
  intro X
  refine ⟨M.eval_pres i X, ?_, ?_⟩
  · intro n x hn hx e
    change x.val i = 0 at e
    apply Subtype.ext
    funext j
    rcases le_total i j with h|h
    · exact (s j h X).mono hn ((M.eval_pres j X).pres hx) ((M.compat x h).trans e)
    · rw [← M.compat x h, e, map_zero]
      rfl
  · intro n x hn hx
    let pr := ((M.gr i).gr X).proj n
    rw [← show pr x = x from hx.proj_self]
    clear hx
    induction x using ((M.A i).str X).induction with
    | homog m x hx =>
      exact M.pure_lift i d s hn (((M.gr i).gr X).homog_proj n x)
        ((((M.gr i).proj n).degree X).pres hx)
    | add _ _ hx hy =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hy
      exact ⟨a+b, ((M.internal.gr X).piece n).add_mem ha hb, by rw [map_add, ea, eb, map_add]⟩

end Montage

namespace Montage
variable [CharZero k] (M : Montage k C I) (J : GrothendieckTopology C)

/-- Stable-diagonal transition system. -/
def reel : Reel k (fun i => RingH J (M.A i)) where
  signed i := RingH.signed J (M.A i)
  sub i := (M.gr i).diagonal J
  f h := RingH.post (M.f h)
  mem h x hx := (M.pres h).diag (x := RingH.ofH.symm x) hx
  id i x := by
    have e : M.f (le_refl i) = .id _ := by ext; exact M.id ..
    rw [e, RingH.post_id]
  comp h g x := by
    have e : (M.f h).comp (M.f g) = M.f (h.trans g) := by ext; exact M.comp ..
    rw [RingH.post_post, e]

abbrev diag := M.internal.diagonal J

/-- Map to stabilized diagonal. -/
def diagMap : (M.internal.signed J).Hom (M.reel J).structureMap :=
  (M.reel J).lift (fun i => (RingH.post (M.eval i)).comp (M.internal.incl J))
    (fun i x => (M.eval_pres i).diag (x := RingH.ofH.symm x.val) x.prop)
    (fun _ _ h x => by
      change RingH.post (M.f h) (RingH.post (M.eval _) x.val) = _
      rw [RingH.post_post, M.eval_comp]; rfl)

lemma diagMap_eval (x) (i) : (M.reel J).eval i (M.diagMap J x) =
    RingH.post (M.eval i) x.val := rfl


/-- Diagonal of hypercohomology of the whole dg-algebra
is exactly the stabilized diagonal. -/
theorem bijective
    (s : ∀ n : ℤ, ∃ i d, n ≤ d ∧ ∀ j (h : i ≤ j),
      (M.gr j).Through (M.gr i).toInternal d (M.f h).cycle) :
    Function.Bijective (M.diagMap J) := by
  constructor
  · intro x y e
    apply (M.internal.signed J).proj_ext
    intro n
    set a := M.internal.signed J
    obtain ⟨i, d, hd, h⟩ := s n
    have p x := (M.internal.incl J).homog (a.homog_proj n x)
    have u : M.diagMap J (a.proj n x) = M.diagMap J (a.proj n y) :=
      ((M.diagMap J).degree.proj_zero n x).symm.trans
        ((congrArg _ e).trans ((M.diagMap J).degree.proj_zero n y))
    exact Subtype.ext ((RingH.stable (J := J) _ (M.through i d h) hd).injOn
      ⟨(a.proj n x).prop, p x⟩ ⟨(a.proj n y).prop, p y⟩ (congrArg ((M.reel J).eval i) u))
  · intro x
    induction x using (M.reel J).structureMap.induction with
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨_, map_add _ x y⟩
    | homog n x hx =>
      obtain ⟨i, d, hd, h⟩ := s n
      have bij := (M.reel J).bij (m := n) i (fun j hij => RingH.stable _ (h j hij) hd)
      obtain ⟨y, ⟨hy, hz⟩, e⟩ := (RingH.stable _ (M.through i d h) hd).surjOn (bij.mapsTo hx)
      have hw : (M.internal.signed J).Homog n ⟨y, hy⟩ := fun t => Subtype.ext (hz t)
      exact ⟨_, bij.injOn ((M.diagMap J).homog hw) hx e⟩

end Montage
end OAI.NumberTheory.Langlands.Hyper
