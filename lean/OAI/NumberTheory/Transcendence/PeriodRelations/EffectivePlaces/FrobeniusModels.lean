module

public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius via finite field models

Basic conventions shared by finite place results.

* `highly`: filter of sufficiently divisible positive integers.
* `ffFrob`: power morphism over a field where the given power
  induces identity (typically a finite field).
* `IsFrob`: an endomorphism is such a power morphism after
  base change.

`n` denotes the exponent ($p^n$-power).
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

/-- Sufficiently divisible positive integers. -/
def highly : Filter ℕ where
  sets := {s | ∃ d > 0, ∀ n > 0, d ∣ n → n ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_succ _, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨d, hd, h⟩ hs => ⟨d, hd, fun n hn he => hs (h n hn he)⟩
  inter_sets := fun ⟨d, hd, h⟩ ⟨e, he, g⟩ =>
    ⟨d*e, Nat.mul_pos hd he, fun n hn hde =>
      ⟨h n hn ((dvd_mul_right d e).trans hde), g n hn ((dvd_mul_left e d).trans hde)⟩⟩

lemma eventually_highly {P : ℕ → Prop} :
    (∀ᶠ n in highly, P n) ↔ ∃ d > 0, ∀ n > 0, d ∣ n → P n :=
  Iff.rfl

lemma highly_pos : ∀ᶠ n in highly, 0 < n :=
  ⟨1, Nat.zero_lt_succ _, fun _ hn _ => hn⟩

lemma highly_dvd {d : ℕ} (hd : 0 < d) : ∀ᶠ n in highly, d ∣ n :=
  ⟨d, hd, fun _ _ h => h⟩

instance : NeBot highly := by
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ _n in highly, False := by simp [e]
  obtain ⟨d, hd, h⟩ := eventually_highly.mp h
  exact h d hd (dvd_refl _)

lemma highly_mul {d : ℕ} (hd : 0 < d) : Tendsto (d * ·) highly highly := by
  rw [tendsto_def]
  rintro s ⟨e, he, h⟩
  exact ⟨e, he, fun n hn hne => h _ (Nat.mul_pos hd hn) (hne.trans (dvd_mul_left _ _))⟩

lemma highly_div {d : ℕ} (hd : 0 < d) : Tendsto (· / d) highly highly := by
  rw [tendsto_def]
  rintro s ⟨e, he, h⟩
  refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
  rintro n hn ⟨k, rfl⟩
  change (d * e * k) / d ∈ s
  rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
  exact h _ (Nat.mul_pos he (Nat.pos_of_mul_pos_left hn)) (dvd_mul_right _ _)

lemma highly_map_mul {d : ℕ} (hd : 0 < d) : map (d * ·) highly = highly := by
  apply le_antisymm (highly_mul hd)
  rintro s ⟨e, he, h⟩
  refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
  rintro n hn ⟨k, rfl⟩
  rw [mul_assoc]
  exact h _ (Nat.mul_pos he (Nat.pos_of_mul_pos_left hn)) (dvd_mul_right _ _)

lemma highly_all_mul {P : ℕ → Prop} (h : ∀ᶠ n in highly, P n) :
    ∀ᶠ n in highly, ∀ m > 0, P (n * m) := by
  obtain ⟨d, hd, h⟩ := eventually_highly.mp h
  exact ⟨d, hd, fun _ hn he _ hm => h _ (Nat.mul_pos hn hm) (he.trans (dvd_mul_right _ _))⟩

/-- $p^n$-power acts trivially on the base field. -/
def PowId (F : Type) [Field F] (p n : ℕ) : Prop := ∀ x : F, x ^ p ^ n = x

variable {F k : Type} [Field F] [Field k] {p n m : ℕ}

lemma PowId.zero : PowId F p 0 := fun _ => by simp

lemma PowId.add (h : PowId F p n) (h' : PowId F p m) : PowId F p (n+m) := by
  intro x
  rw [pow_add p, pow_mul, h, h']

lemma PowId.mul (h : PowId F p n) (m : ℕ) : PowId F p (n*m) := by
  induction m with
  | zero => rw [Nat.mul_zero]; exact .zero
  | succ m ih => rw [Nat.mul_succ]; exact ih.add h

lemma PowId.of_dvd (h : PowId F p n) (e : n ∣ m) : PowId F p m := by
  obtain ⟨_, rfl⟩ := e
  exact h.mul _

lemma PowId.mono (u : F →+* k) (h : PowId k p n) : PowId F p n :=
  fun _ => u.injective (by rw [map_pow, h])

lemma PowId.of_card [Finite F] (e : Nat.card F = p ^ n) : PowId F p n := by
  let := Fintype.ofFinite F
  intro x
  rw [← e, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

lemma highly_powId (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    ∀ᶠ n in highly, PowId F p n := by
  let := Fintype.ofFinite F
  obtain ⟨n, _, e⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at e
  exact ⟨n, n.pos, fun _ _ h => (PowId.of_card e).of_dvd h⟩

variable [Fact p.Prime]

section Power

variable [CharP F p]

/-- Frobenius power morphism when power induces the identity on the field. -/
def ffFrob (X : SchFT F) (h : PowId F p n) : X ⟶ X where
  hom := X.X.iterateFrobenius p (X.natCast_zero p (CharP.cast_eq_zero F p)) n
  over := by
    have e : iterateFrobenius F p n = RingHom.id F :=
      RingHom.ext fun x => by simpa [iterateFrobenius_def] using h x
    rw [← Scheme.iterateFrobenius_naturality p _
      (Scheme.natCast_zero_Sp p (CharP.cast_eq_zero F p)), Scheme.iterateFrobenius_Sp, e,
      Sp.map_id, Category.comp_id]

@[reassoc]
lemma ffFrob_naturality {X Y : SchFT F} (f : X ⟶ Y) (h : PowId F p n) :
    f ≫ ffFrob Y h = ffFrob X h ≫ f :=
  SFT.Hom.ext (Scheme.iterateFrobenius_naturality ..)

lemma ffFrob_cart [CharP k p] {X : SchFT k} {Y : SchFT F} {u : Sp k ⟶ Sp F}
    (c : SFT.Cart u X Y) (h : PowId k p n) (h' : PowId F p n) :
    c.Comm c (ffFrob X h) (ffFrob Y h') :=
  (Scheme.iterateFrobenius_naturality ..).symm

lemma ffFrob_zero (X : SchFT F) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ffFrob X (PowId.zero (p := p)) = 𝟙 X :=
  SFT.Hom.ext (Scheme.iterateFrobenius_zero ..)

lemma ffFrob_add (X : SchFT F) (h : PowId F p n) (h' : PowId F p m) :
    ffFrob X (h.add h') = ffFrob X h ≫ ffFrob X h' :=
  SFT.Hom.ext (Scheme.iterateFrobenius_add ..)

lemma ffFrob_mul (X : SchFT F) (h : PowId F p n) (m : ℕ) :
    ffFrob X (h.mul m) = (End.of (ffFrob X h)) ^ m := by
  induction m with
  | zero =>
      simp only [Nat.mul_zero, ffFrob_zero, pow_zero]
      rfl
  | succ m ih =>
      simp only [Nat.mul_succ, ffFrob_add X (h.mul m) h]
      rw [ih, pow_succ']
      rfl

end Power

/-- An endomorphism is $p^n$-power Frobenius from a finite field model. -/
def IsFrob (p : ℕ) [Fact p.Prime] (n : ℕ) {X : SchFT k} (f : X ⟶ X) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
    (h : PowId F p n) (u : Sp k ⟶ Sp F) (Y : SchFT F) (c : SFT.Cart u X Y),
      c.Comm c f (ffFrob Y h)

lemma isFrob_ffFrob [Finite F] [CharP F p] (X : SchFT F) (h : PowId F p n) :
    IsFrob p n (ffFrob X h) :=
  ⟨F, _, inferInstance, inferInstance, h, 𝟙 _, X, SFT.Cart.id X, SFT.Cart.comm_refl _⟩

lemma IsFrob.cart {X : SchFT F} {f : X ⟶ X} (hf : IsFrob p n f)
    {Y : SchFT k} {u : Sp k ⟶ Sp F} {c : SFT.Cart u Y X} {g : Y ⟶ Y} (hc : c.Comm c g f) :
    IsFrob p n g := by
  obtain ⟨e, _, _, _, h, v, Z, d, h'⟩ := hf
  exact ⟨e, _, inferInstance, inferInstance, h, _, Z, _, hc.trans h'⟩

lemma IsFrob.baseChange {X : SchFT F} {f : X ⟶ X} (hf : IsFrob p n f) (u : Sp k ⟶ Sp F) :
    IsFrob p n (f.baseChange u) :=
  hf.cart (SFT.comm_baseChange ..)

lemma cart_pow {S T : Scheme.{0}} {u : S ⟶ T} {X : SFT S} {Y : SFT T}
    {c : SFT.Cart u X Y} {f : X ⟶ X} {g : Y ⟶ Y} (h : c.Comm c f g) (m : ℕ) :
    c.Comm c (End.of f ^ m) (End.of g ^ m) := by
  induction m with
  | zero =>
      rw [pow_zero, pow_zero]
      exact c.comm_id
  | succ m ih =>
      rw [pow_succ', pow_succ']
      exact ih.comp h

lemma IsFrob.pow {X : SchFT k} {f : X ⟶ X} (hf : IsFrob p n f) (m : ℕ) :
    IsFrob p (n*m) (End.of f ^ m) := by
  obtain ⟨e, _, _, _, h, u, Y, c, hc⟩ := hf
  refine ⟨e, _, inferInstance, inferInstance, h.mul m, u, Y, c, ?_⟩
  rw [ffFrob_mul]
  exact cart_pow hc _

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces
