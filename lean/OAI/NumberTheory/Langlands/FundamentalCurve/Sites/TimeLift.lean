module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FlowUniversal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetAPI
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Linearizations of transports; lift of time to sheets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {H G J : Type} [Group H] [Group G] [TopologicalSpace G]
variable [Group J] [TopologicalSpace J]
variable {L : TransLaw D G}

/-- Time deck with lifted universal transport. -/
structure TimeLift (H : Type) [Group H] (L : TransLaw D G) where
  deck : Deck D H
  flow : TransLaw deck.quot (G × Disc H)
  incl {X Y : D.Test} (a : X ⟶ Y) (x) :
    flow.trans (deck.incl.map a) x = (L.trans a x, 1)
  snd {X Y : deck.quot.Test} (a : X ⟶ Y) (x) :
    (flow.trans a x).2 = Disc.of (deck.tag a)⁻¹

def Pseudo.Label.timeLift {C : Type} [SmallCategory C] {P : Pseudo k C}
    {A : C → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalGroup (A i)]
    (L : P.Label A) (t : Flow C H) (s : L.Stable t) (i) : TimeLift H (L.T i) where
  deck := P.deck (t.time i)
  flow := (L.flowLabel t s).T i
  incl := L.flowLabel_incl t s
  snd := L.flowLabel_snd t s

theorem TransLaw.ext {L M : TransLaw D G}
    (h : ∀ {X Y : D.Test} (a : X ⟶ Y) x, L.trans a x = M.trans a x) : L = M := by
  have : @TransLaw.trans _ _ _ _ _ _ L = @TransLaw.trans _ _ _ _ _ _ M := by
    funext X Y a; ext x; exact h _ _
  cases L; cases M; cases this; rfl

theorem Universal.push_injective [IsTopologicalGroup J] [MetrizableSpace J]
    (u : Universal L) : Function.Injective (L.push (H := J)) := by
  intro φ ψ h
  let a : (L.push φ).Hom (L.push ψ) := {
    val _ := .const _ 1
    natural _ _ := by simp only [ContinuousMap.const_apply, one_mul, mul_one]; rw [h] }
  obtain ⟨j,⟨hj,he⟩,-⟩ := u.conjugator a
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  cases (he X x : 1 = j)
  ext g; simpa [a] using hj g

namespace TimeLift

variable (t : TimeLift H L)

theorem universal [IsSite D] (u : Universal L) : Universal t.flow :=
  FlowLift.universal _ u t.flow t.incl t.snd

theorem push_pull (φ : G × Disc H →ₜ* J) :
    (t.flow.push φ).pull t.deck.incl = L.push (φ.comp (.inl _ _)) := by
  exact TransLaw.ext fun a x => congrArg φ (t.incl a x)


variable [IsTopologicalGroup J] [MetrizableSpace J]

/-- Precise classification of linearizations on a fixed associated transport:
exactly push-forwards by extensions of φ, uniquely by universality downstairs. -/
theorem classify (u : Universal L)
    (φ : G →ₜ* J) (W : TransLaw t.deck.quot J) :
    W.pull t.deck.incl = L.push φ ↔
      ∃ ψ : G × Disc H →ₜ* J, ψ.comp (.inl _ _) = φ ∧ t.flow.push ψ = W := by
  constructor
  · intro h
    have v {X Y : D.Test} (a : X ⟶ Y) x :
        W.trans (t.deck.incl.map a) x = φ (L.trans a x) :=
      congrArg (fun F => F.trans a x) h
    obtain ⟨c,hc,e⟩ := FlowLift.classify t.deck u φ (t.flow.push (.fst _ _)) W
      (fun a x => congrArg Prod.fst (t.incl a x)) v
    refine ⟨FlowLift.extendHom φ c hc, ?_, TransLaw.ext (fun a x => ?_)⟩
    · ext g
      change c (Disc.of.symm 1) * φ g = φ g
      simp
    · change c (Disc.of.symm (t.flow.trans a x).2) * _ = _
      rw [t.snd, MulEquiv.symm_apply_apply, e]; rfl
  · rintro ⟨ψ,hψ,rfl⟩
    rw [push_pull,hψ]

end TimeLift

def Sheeting.parallel {S : Type} (σ : Sheeting G S) (H : Type) [Group H] :
    Sheeting (G × Disc H) S := σ.comp (.fst _ _)

def HasRoots (H : Type) [Group H] : Prop := ∀ (x : H) (n : ℕ), 0 < n → ∃ y : H, y ^ n = x


variable {S : Type} [Finite S]

instance : Finite (Shuffle S) :=
  Finite.of_injective _ (DFunLike.coe_injective (F := Shuffle S))

theorem Sheeting.parallel_unique (r : HasRoots H) (τ : Sheeting (G × Disc H) S) :
    τ = Sheeting.parallel (τ.comp (.inl _ _)) H := by
  apply DFunLike.ext
  rintro ⟨g,t⟩
  obtain ⟨y,e⟩ := r (Disc.of.symm t) (Nat.card (Shuffle S)) Nat.card_pos
  have eq : (g,t) = (g,1) * ((1,Disc.of y) : G × Disc H) ^ (Nat.card (Shuffle S)) := by
    simp [← map_pow, e]
  change τ (g,t) = τ (g,1)
  rw [eq, map_mul, map_pow, pow_card_eq_one', mul_one]

/-- The unique lift of time to the associated sheet. -/
theorem TimeLift.sheet (t : TimeLift H L) (u : Universal L)
    (r : HasRoots H) (σ : Sheeting G S) (W : Sheet t.deck.quot S) :
    W.pull t.deck.incl = L.push σ ↔ W = t.flow.push (σ.parallel H) := by
  rw [t.classify u]
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    rw [Sheeting.parallel_unique r τ, hτ]
  · rintro rfl
    exact ⟨_,rfl,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
