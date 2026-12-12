module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.NIso

/-!
# Relations that are additive functions

For writing explicit definitions of additive maps by zigzags, with
a proof of well-definedness and additivity decoupled from definitions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Deep

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A relation describes a well-defined additive map. -/
structure Functional (R : A → B → Prop) : Prop where
  «exists» (x) : ∃ y, R x y
  unique {x y y'} : R x y → R x y' → y = y'
  add {x y x' y'} : R x y → R x' y' → R (x + x') (y + y')

namespace Functional

variable {R : A → B → Prop}

lemma zero (h : Functional R) : R 0 0 := by
  obtain ⟨y, hy⟩ := h.exists 0
  have eq : y + y = y := h.unique (by simpa using h.add hy hy) hy
  rwa [show y = 0 by simpa using eq] at hy

def map (h : Functional R) : A →+ B where
  toFun x := (h.exists x).choose
  map_zero' := h.unique (h.exists 0).choose_spec h.zero
  map_add' x y := h.unique (h.exists _).choose_spec
    (h.add (h.exists x).choose_spec (h.exists y).choose_spec)

lemma spec (h : Functional R) (x) : R x (h.map x) := (h.exists x).choose_spec

lemma iff (h : Functional R) {x y} : R x y ↔ h.map x = y :=
  ⟨h.unique (h.spec x), by rintro rfl; exact h.spec x⟩

lemma nsmul (h : Functional R) (n : ℕ) {x y} (hy : R x y) : R (n • x) (n • y) := by
  rw [h.iff, map_nsmul, h.iff.mp hy]

lemma of_graph (f : A →+ B) (e : ∀ x y, R x y ↔ f x = y) : Functional R where
  «exists» x := ⟨_, (e x _).mpr rfl⟩
  unique hy hy' := ((e ..).mp hy).symm.trans ((e ..).mp hy')
  add hy hy' := (e ..).mpr (by rw [map_add, (e ..).mp hy, (e ..).mp hy'])

lemma forward (f : A →+ B) : Functional (fun x y => f x = y) :=
  of_graph f fun _ _ => Iff.rfl

lemma backward (f : B →+ A) (hf : Function.Bijective f) : Functional (fun x y => f y = x) where
  «exists» := hf.2
  unique hy hy' := hf.1 (hy.trans hy'.symm)
  add hy hy' := by rw [map_add, hy, hy']

lemma comp {S : B → C → Prop} (h : Functional R) (k : Functional S) :
    Functional (Relation.Comp R S) :=
  of_graph (k.map.comp h.map) fun x z => by simp [Relation.Comp, h.iff, k.iff]

lemma pre (h : Functional R) (f : C →+ A) : Functional (fun x y => R (f x) y) :=
  of_graph (h.map.comp f) fun _ _ => h.iff

lemma post (h : Functional R) (f : B →+ C) :
    Functional (fun x z => ∃ y, R x y ∧ f y = z) :=
  h.comp (forward f)

end Functional

/-- Extend a relation along localization. -/
def ViaFraction (p : ℕ) (f : A →+ B) (R : A → C → Prop) (x : B) (y : C) : Prop :=
  ∃ (n : ℕ) (a : A), f a = p ^ n • x ∧ R a (p ^ n • y)

variable {p : ℕ} {f : A →+ B} {R : A → C → Prop}

lemma ViaFraction.of {a y} (h : R a y) : ViaFraction p f R (f a) y :=
  ⟨0, a, by simp, by simpa using h⟩

lemma Functional.viaFraction (h : Functional R) (hf : NIso p f)
    (hb : ∀ n : ℕ, Function.Bijective fun y : C => p ^ n • y) :
    Functional (ViaFraction p f R) where
  «exists» x := by
    obtain ⟨n, a, ha⟩ := hf.surj x
    obtain ⟨y, hy⟩ := (hb n).2 (h.map a)
    exact ⟨y, n, a, ha, h.iff.mpr hy.symm⟩
  unique := by
    rintro x y z ⟨n, a, ha, hy⟩ ⟨m, b, hbf, hz⟩
    have e : f (p ^ m • a) = f (p ^ n • b) := by
      rw [map_nsmul, map_nsmul, ha, hbf, smul_comm]
    obtain ⟨k, hk⟩ := hf.eq e
    apply (hb n).1
    apply (hb m).1
    apply (hb k).1
    simpa only [map_nsmul, h.iff.mp hy, h.iff.mp hz,
      smul_comm (p ^ n) (p ^ m)] using congrArg h.map hk
  add := by
    rintro x y z w ⟨n, a, ha, hy⟩ ⟨m, b, hb, hw⟩
    refine ⟨n+m, p ^ m • a + p ^ n • b, ?_, ?_⟩
    · rw [map_add, map_nsmul, map_nsmul, ha, hb, pow_add, smul_add, mul_smul, mul_smul, smul_comm]
    · rw [pow_add, smul_add, mul_smul _ _ y, mul_smul _ _ w, smul_comm _ _ y]
      exact h.add (h.nsmul _ hy) (h.nsmul _ hw)

lemma ViaFraction.map {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f' : A' →+ B'} {R' : A' → C' → Prop}
    (u : A → A') (v : B →+ B') (w : C →+ C')
    (hf : ∀ a, f' (u a) = v (f a))
    (hr : ∀ ⦃a c⦄, R a c → R' (u a) (w c))
    {x y} (h : ViaFraction p f R x y) :
    ViaFraction p f' R' (v x) (w y) := by
  obtain ⟨n, a, ha, hy⟩ := h
  exact ⟨n, u a, by rw [hf, ha, map_nsmul], by simpa using hr hy⟩

lemma ViaFraction.map₂
    {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f' : A' →+ B'} {R' : A' → C' → Prop}
    {A'' B'' C'' : Type*} [AddCommGroup A''] [AddCommGroup B''] [AddCommGroup C'']
    {f'' : A'' →+ B''} {R'' : A'' → C'' → Prop}
    (u : A → A' → A'') (v : B →+ B' →+ B'') (w : C →+ C' →+ C'')
    (hf : ∀ a a', f'' (u a a') = v (f a) (f' a'))
    (hr : ∀ ⦃a c a' c'⦄, R a c → R' a' c' → R'' (u a a') (w c c'))
    {x y x' y'} (h : ViaFraction p f R x y) (h' : ViaFraction p f' R' x' y') :
    ViaFraction p f'' R'' (v x x') (w y y') := by
  obtain ⟨n, a, ha, hy⟩ := h
  obtain ⟨m, a', ha', hy'⟩ := h'
  refine ⟨n+m, u a a', ?_, ?_⟩
  · simp [hf, ha, ha', pow_add, mul_smul]
  · simpa [pow_add, mul_smul] using hr hy hy'

end OAI.NumberTheory.Transcendence.Deep
