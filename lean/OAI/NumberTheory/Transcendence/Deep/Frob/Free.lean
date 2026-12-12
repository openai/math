module

public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Charts by free monoids

For a pre-log structure, we say given log elements form a free chart
if they present the logification (the map from the free pre-log monoid is strict).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Multiplicative

universe u v

variable {ι : Type v}

/-- Free commutative monoid, indexing monomials. -/
abbrev FreeM (ι : Type*) := Multiplicative (ι →₀ ℕ)

namespace FreeM

def gen (i : ι) : FreeM ι := ofAdd (Finsupp.single i 1)

variable {M : Type*} [CommMonoid M]

def lift (x : ι → M) : FreeM ι →* M where
  toFun k := k.toAdd.prod fun i n => x i ^ n
  map_one' := Finsupp.prod_zero_index
  map_mul' _ _ := Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i))

lemma lift_fintype [Fintype ι] (x : ι → M) (k : FreeM ι) :
    lift x k = ∏ i, x i ^ k.toAdd i :=
  Finsupp.prod_pow _ _

@[simp]
lemma lift_gen (x : ι → M) (i : ι) : lift x (gen i) = x i :=
  (Finsupp.prod_single_index (h := fun i n => x i ^ n) (pow_zero _)).trans (pow_one _)
@[elab_as_elim]
lemma induction {motive : FreeM ι → Prop} (k : FreeM ι) (one : motive 1)
    (gen : ∀ i, motive (gen i))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) :
    motive k := by
  refine Finsupp.induction_linear (motive := fun n => motive (ofAdd n))
    k.toAdd one mul ?_
  intro i n
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [Finsupp.single_add]
    exact mul _ _ ih (gen i)

lemma hom_ext {f g : FreeM ι →* M} (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  refine MonoidHom.ext fun k => ?_
  induction k using induction with
  | one => simp
  | gen i => exact h i
  | mul a b ha hb => simp [ha, hb]

end FreeM

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]

/-- Pre-log structure on the free commutative monoid. -/
abbrev free (z : ι → A) : Prelog A where
  M := FreeM ι
  α := FreeM.lift z

@[simp]
lemma free_α_gen (z : ι → A) (i : ι) : (free z).α (FreeM.gen i) = z i :=
  FreeM.lift_gen z i

variable {P : Prelog A} {Q : Prelog B}
variable {z : ι → A} {f : A →+* B}
def freeHom (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) :
    (free z).Hom Q f where
  map := FreeM.lift x
  comm k := by
    induction k using FreeM.induction with
    | one => simp
    | gen i => simp [hx]
    | mul a b ha hb => simp [ha, hb]

@[simp]
lemma freeHom_gen (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) (i : ι) :
    (freeHom x hx).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The chart determined by these log elements. -/
def freeChart (x : ι → P.M) : (free (P.α ∘ x)).Hom P (RingHom.id A) :=
  freeHom x (fun _ => rfl)

@[simp]
lemma freeChart_gen (x : ι → P.M) (i : ι) :
    (freeChart x).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The given log elements generate after logification, with no extra relations. -/
def IsFreeChart (P : Prelog A) (x : ι → P.M) : Prop := (freeChart x).IsStrict

namespace IsFreeChart

variable {x : ι → P.M} (h : P.IsFreeChart x)

lemma strict (h : P.IsFreeChart x) : (freeChart x).IsStrict := h

/-- Defining a morphism by specified values on the chart. -/
def desc (h : P.IsFreeChart x) (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) :
    P.Hom Q f :=
  h.strict.desc hq f (freeHom y hy)
@[simp]
lemma desc_gen (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) (i : ι) :
    (h.desc hq y hy).map (x i) = y i := by
  have e := h.strict.desc_apply hq f (freeHom y hy) (FreeM.gen i)
  rw [freeChart_gen, freeHom_gen] at e
  exact e

include h

lemma ext (hq : Q.IsLog) {φ ψ : P.Hom Q f}
    (hx : ∀ i, φ.map (x i) = ψ.map (x i)) :
    φ = ψ :=
  h.strict.ext hq (DFunLike.congr_fun
    (show φ.map.comp (freeChart x).map = ψ.map.comp (freeChart x).map from
      FreeM.hom_ext (by
        intro i
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, freeChart_gen, hx])))

lemma surj (hp : P.IsLog) (m : P.M) :
    ∃ k u, m = FreeM.lift x k * hp.unit u :=
  h.strict.surj hp m

omit h

lemma iff_strict (φ : (free z).Hom Q f)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y ↔ φ.IsStrict := by
  let L : (free z).Hom (free (Q.α ∘ y)) f :=
    ⟨MonoidHom.id _, DFunLike.congr_fun
      (show (free (Q.α ∘ y)).α = f.toMonoidHom.comp (free z).α from
        FreeM.hom_ext fun i => by
          rw [free_α_gen, Function.comp_apply, ← hy, φ.comm]; rfl)⟩
  have e : (freeChart y).comp L = φ := Hom.ext (FreeM.hom_ext fun i =>
    (freeChart_gen _ _).trans (hy i).symm)
  rw [← e]
  have hl : L.IsStrict := .of_bijective Function.bijective_id
  exact ⟨fun a => a.strict.comp hl, fun a => a.of_comp hl⟩

lemma of_strict {φ : (free z).Hom Q f} (hφ : φ.IsStrict)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y :=
  (iff_strict φ y hy).2 hφ

include h in
lemma map {φ : P.Hom Q f} (hφ : φ.IsStrict) :
    Q.IsFreeChart (φ.map ∘ x) :=
  of_strict (hφ.comp h.strict) _ fun _ => congrArg φ.map (freeChart_gen _ _)

lemma gen (z : ι → A) : (free z).IsFreeChart FreeM.gen :=
  of_strict (.id _) _ fun _ => rfl

lemma trivial (hp : ∀ m, IsUnit (P.α m)) :
    P.IsFreeChart x :=
  Hom.IsStrict.of_trivial _ (fun m => ((freeChart x).comm m) ▸ hp _) hp

include h in
lemma strict_of_map {φ : P.Hom Q f} (hm : Q.IsFreeChart (φ.map ∘ x)) :
    φ.IsStrict := by
  refine .of_comp ?_ h.strict
  exact (iff_strict _ _ (fun _ => congrArg φ.map (freeChart_gen _ _))).mp hm

/-- A simple sufficient condition, applicable for a sharp chart. -/
lemma of_bijective (hp : P.IsLog)
    (hb : Function.Bijective
      (fun t : FreeM ι × Aˣ => FreeM.lift x t.1 * hp.unit t.2)) :
    P.IsFreeChart x := by
  apply (Hom.IsStrict.iff_lift_bijective hp).mpr
  let R := (free (P.α ∘ x)).push (RingHom.id A)
  let s (t : FreeM ι × Aˣ) := R.toAssoc.map t.1 * R.assoc_isLog.unit t.2
  have hs : Function.Surjective s := by
    intro r
    obtain ⟨k, u, rfl⟩ := R.assoc_surj r
    exact ⟨(k, u), rfl⟩
  suffices hb' : Function.Bijective (((freeChart x).push.liftAssoc hp).map ∘ s) from
    (Function.Bijective.of_comp_iff _ ⟨hb'.1.of_comp, hs⟩).mp hb'
  convert hb using 1
  funext t
  dsimp only [Function.comp_apply, s]
  rw [map_mul, Hom.liftAssoc_toAssoc, Hom.map_unit _ _ hp]
  rfl

include h in
lemma inj (hp : P.IsLog) (hx : ∀ i, ¬ IsUnit (P.α (x i)))
    {k l : FreeM ι} {u v : Aˣ}
    (he : FreeM.lift x k * hp.unit u = FreeM.lift x l * hp.unit v) :
    k = l ∧ u = v := by
  let R := free (P.α ∘ x)
  have e (a : R.M) (ha : IsUnit (R.α a)) : a = 1 := by
    induction a using FreeM.induction with
    | one => rfl
    | gen i =>
      rw [free_α_gen] at ha
      exact (hx i ha).elim
    | mul a b ia ib =>
      rw [map_mul, IsUnit.mul_iff] at ha
      rw [ia ha.1, ib ha.2, mul_one]
  obtain ⟨a, b, ha, hb, hk, hu⟩ := (h.strict.eq _ hp k l u v).mp he
  rw [e a ha, e b hb] at hk hu
  simp at hk hu
  exact ⟨hk, Units.ext hu⟩

variable {κ : Type*}

/-- Omitting unit generators. -/
lemma restrict (e : κ → ι) (he : Function.Injective e)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (P.α (x i))) :
    P.IsFreeChart (x ∘ e) ↔ P.IsFreeChart x := by
  let z := P.α ∘ x
  let φ : (free (z ∘ e)).Hom (free z) (RingHom.id A) :=
    freeHom (FreeM.gen ∘ e) fun j => free_α_gen z _
  have φ_gen (j) : φ.map (FreeM.gen j) = FreeM.gen (e j) := freeHom_gen ..
  suffices hφ : φ.IsStrict by
    rw [iff_strict ((freeChart x).comp φ) (x ∘ e)
      (fun j => by rw [Hom.comp_map, MonoidHom.comp_apply, φ_gen, freeChart_gen]; rfl)]
    exact ⟨fun h => h.of_comp hφ, fun h => h.strict.comp hφ⟩
  let R := (free (z ∘ e)).push (RingHom.id A)
  let g (j : κ) := R.toAssoc.map (FreeM.gen j)
  have ex (i : ι) : ∃ y : R.assoc.M, R.assoc.α y = z i ∧ ∀ j, e j = i → y = g j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨g j, (α_toAssoc ..).trans (free_α_gen _ _), fun j' h => congrArg g (he h).symm⟩
    · exact ⟨_, R.assoc_isLog.α_unit (hu i hi).unit, fun j h => (hi ⟨j, h⟩).elim⟩
  choose y hy hy' using ex
  let β : (free z).Hom R.assoc (RingHom.id A) := freeHom y hy
  refine .criterion β ?_ ?_
  · change ∀ m, (β.map.comp φ.map) m = R.toAssoc.map m
    refine DFunLike.congr_fun (FreeM.hom_ext fun j => ?_)
    rw [MonoidHom.comp_apply, φ_gen]
    exact (freeHom_gen ..).trans (hy' _ j rfl)
  · intro ψ τ h
    refine Hom.ext (FreeM.hom_ext fun i => ?_)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [← φ_gen, h]
    · apply (assoc_isLog _).inj
      · rw [ψ.comm, free_α_gen]
        exact hu i hi
      · rw [ψ.comm, τ.comm]

include h in
lemma twist (hp : P.IsLog) (u : ι → Aˣ) :
    P.IsFreeChart (fun i => x i * hp.unit (u i)) := by
  let y i := x i * hp.unit (u i)
  let R := (free (P.α ∘ y)).push (RingHom.id A)
  let w i := R.toAssoc.map (FreeM.gen i)
  have hw (i) : R.assoc.α (w i) = P.α (x i) * u i := by
    refine (α_toAssoc ..).trans ((free_α_gen ..).trans ?_)
    simp [y]
  let ψ : P.Hom R.assoc (RingHom.id A) :=
    h.desc R.assoc_isLog (fun i => w i * R.assoc_isLog.unit (u i)⁻¹) fun i => by
      rw [map_mul, hw, R.assoc_isLog.α_unit]
      simp
  change (freeChart y).IsStrict
  refine .criterion ψ
    (DFunLike.congr_fun
      (show ψ.map.comp (freeChart y).map = R.toAssoc.map from FreeM.hom_ext ?_)) ?_
  · intro i
    rw [MonoidHom.comp_apply, freeChart_gen]
    change ψ.map (x i * hp.unit (u i)) = w i
    rw [map_mul, ψ.map_unit hp R.assoc_isLog]
    dsimp only [ψ]
    rw [desc_gen, mul_assoc, ← map_mul]
    simp
  · intro φ τ e
    refine h.ext (assoc_isLog _) fun i => ?_
    have he : φ.map (y i) = τ.map (y i) := by rw [← freeChart_gen y, e]
    have : x i = y i * hp.unit (u i)⁻¹ := by
      simp [y, mul_assoc, ← map_mul]
    rw [this, map_mul, map_mul τ.map, he, φ.map_unit hp (assoc_isLog _),
      τ.map_unit hp (assoc_isLog _)]

end IsFreeChart

lemma Hom.IsStrict.isCancel_target {φ : P.Hom Q f} (h : φ.IsStrict)
    (hq : Q.IsLog) (hp : IsCancelMul P.M) :
    IsCancelMul Q.M := by
  have : IsCancelMul (P.push f).M := hp
  let e := MulEquiv.ofBijective _ ((iff_lift_bijective hq).mp h)
  exact Function.Injective.isCancelMul e.symm e.symm.injective (map_mul _)

lemma IsFreeChart.isCancel {x : ι → P.M} (h : P.IsFreeChart x) (hp : P.IsLog) :
    IsCancelMul P.M :=
  h.strict.isCancel_target hp (inferInstanceAs (IsCancelMul (FreeM ι)))

end OAI.NumberTheory.Transcendence.Prelog
