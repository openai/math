module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.StageFrob
public import OAI.NumberTheory.Langlands.LieQuotient.ArtinEquiv
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.Tiny

/-!
# Backdrop supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve LieQuotient

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

namespace Backdrop

variable [HaveRestoration]

/-- A valid backdrop using restored motions. -/
class Genuine (c : Backdrop T) : Prop extends c.Valid where
  eq_restored : c.m = T.restored c.q

export Genuine (eq_restored)

variable (c : Backdrop T) [c.Genuine]

theorem good_prime {p} (hp : c.good p) : c.q.Good p := by
  have h := c.retained hp
  rw [c.eq_restored, T.mem_restored] at h
  exact h

theorem isConj_displacement {p} (hp : c.good p) {x : PlacePt T.K}
    (hx : x.rational = FinPlace.ratEquiv.symm p) :
    IsConj (c.frob p) (c.q.proj x.displacement) := by
  have h := c.retained hp
  rw [c.eq_restored] at h
  obtain ⟨e, he⟩ := T.exists_restored_h c.q h hx
  rw [← he, ← c.eq_restored]
  exact (c.conj hp e).symm

theorem isConj_stageFrob {p} (hp : c.good p) : IsConj (c.frob p) (c.q.stageFrob p) :=
  c.isConj_displacement hp (rational_primeSample T.K p)

/-- Standard backdrop at one stage, choosing a predicate of good primes. -/
@[instance_reducible] def atStage (q : LieQuotient T.K)
    (good : Nat.Primes → Prop) : Backdrop T :=
  ⟨q, good, q.stageFrob, T.restored q⟩

/-- Use all good primes of this stage. -/
@[instance_reducible] def full (q : LieQuotient T.K) : Backdrop T :=
  atStage q q.Good

/-- Standard backdrop at an Artin level. -/
@[instance_reducible] def artin (T : Tower B) [T.Valid] (F : GField)
    (good : Nat.Primes → Prop) : Backdrop T :=
  atStage (LieQuotient.artin T.K F) good

end Backdrop

/-- Backdrop properties theorem interface. -/
class HaveScene : Prop extends HaveRestoration, HaveStageBudget where
  tiny {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ∀ᶠ m in Filter.atTop, ∀ c : Backdrop T, c.sky.Tiny m
  genuine_of {B : Base} [B.Valid] {T : Tower B} [T.Valid] (c : Backdrop T)
    (hm : c.m = T.restored c.q) (hco : ∀ᶠ p in Filter.cofinite, c.good p)
    (hg : ∀ p, c.good p → c.q.Good p)
    (hf : ∀ p, c.good p → IsConj (c.frob p) (c.q.stageFrob p)) : c.Genuine
  good_artin {B : Base} [B.Valid] (T : Tower B) [T.Valid] (F : GField) (p : Nat.Primes) :
    (LieQuotient.artin T.K F).Good p ↔ p ∉ ramPrimes F
  artin_frob {B : Base} [B.Valid] (T : Tower B) [T.Valid] (F : GField) (v : FinPlace F)
    (h : (LieQuotient.artin T.K F).Good v.p) :
    IsConj (artinEquiv T.K F ((LieQuotient.artin T.K F).stageFrob v.p)) (v.arFrob ℚ)

namespace Backdrop

variable [HaveScene]

theorem atStage_genuine (q : LieQuotient T.K) (good : Nat.Primes → Prop)
    (hco : ∀ᶠ p in Filter.cofinite, good p) (hg : ∀ p, good p → q.Good p) :
    (atStage q good).Genuine :=
  HaveScene.genuine_of _ rfl hco hg fun _ _ ↦ .refl _

instance (q : LieQuotient T.K) : (full q).Genuine :=
  atStage_genuine q q.Good q.eventually_good (fun _ ↦ id)

theorem artin_genuine (T : Tower B) [T.Valid] (F : GField) (good : Nat.Primes → Prop)
    (hco : ∀ᶠ p in Filter.cofinite, good p)
    (hg : ∀ p, good p → p ∉ ramPrimes F) :
    (artin T F good).Genuine :=
  atStage_genuine _ good hco fun p hp ↦ (HaveScene.good_artin ..).mpr (hg p hp)

theorem isConj_arFrob (c : Backdrop T) [c.Genuine] {F : GField}
    (h : LieQuotient.artin T.K F ≤ c.q) (v : FinPlace F) (hp : c.good v.p) :
    IsConj (toArtin h (c.frob v.p)) (v.arFrob ℚ) := by
  refine ((toArtin h).toMonoidHom.map_isConj (c.isConj_stageFrob hp)).trans ?_
  have H := HaveScene.artin_frob T F v ((c.good_prime hp).mono h)
  change IsConj (toArtin h _) _
  simpa only [stageFrob, toArtin_proj, artinEquiv_proj] using H

end Backdrop
end OAI.NumberTheory.Langlands.GaloisReciprocity
