module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Match
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Matched conjugation for archimedean systems over the algebraic numbers

We allow geometric systems over ℚ to match themselves, and matched
subobject and quotient operations. The frames are matched on the
de Rham side by the given field automorphism.

This file establishes elementary closure properties, not the
absoluteness assertions or even existence of a conjugate in general.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups Matrix

variable {K L : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma ArchGeometric.base {X : RSys K HT n} (hx : ArchGeometric K X) (h : K ≤ L) :
    ArchGeometric L (X.restrict L id) := by
  refine hx.restrict h id ?_
  rintro _ _ _ _ ⟨Z,i,r,rfl⟩
  exact (archRule L).geometric_rat r

/-- Matching by virtue of being a system over ℚ. -/
def HConjugateBase : RSys.MatchPred qbar HT qbar HT Empty :=
  fun ⦃n⦄ _ _ X Y _ =>
    ∃ Z : RSys ⊥ HT n, ArchGeometric ⊥ Z ∧
      X = Z.restrict qbar id ∧ Y = Z.restrict qbar id

/-- Matched conjugation. -/
def HConjugate (σ : GalC) (X Y : HSys n) : Prop :=
  RSys.Matches σ HConjugateBase X Y 1

theorem HConjugateBase.closed : HConjugateBase.TensorClosed where
  unit := ⟨_, .unit, rfl, rfl⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨X,hx,rfl,rfl⟩ ⟨Y,hy,rfl,rfl⟩
    exact ⟨_, .sum hx hy, rfl, rfl⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨X,hx,rfl,rfl⟩ ⟨Y,hy,rfl,rfl⟩
    exact ⟨_, .tens hx hy, rfl, rfl⟩
  dual := by
    rintro _ _ _ _ _ _ ⟨X,hx,rfl,rfl⟩
    exact ⟨_, .dual hx, rfl, rfl⟩

namespace HConjugate

variable {σ : GalC} {X Y : HSys n} {X' Y' : HSys m}

lemma toMatches (h : HConjugate σ X Y) :
    RSys.Matches σ HConjugateBase X Y 1 :=
  h

lemma of_matches {c} (h : RSys.Matches σ HConjugateBase X Y c) : HConjugate σ X Y :=
  by rwa [Subsingleton.elim c 1] at h

lemma base (σ : GalC) {Z : RSys ⊥ HT n} (hz : ArchGeometric ⊥ Z) :
    HConjugate σ (Z.restrict qbar id) (Z.restrict qbar id) :=
  RSys.Matches.of ⟨Z,hz,rfl,rfl⟩

lemma unit : HConjugate σ (.unit ..) (.unit ..) :=
  base σ .unit

lemma swap (h : HConjugate σ X Y) : HConjugate σ⁻¹ Y X := by
  refine of_matches (h.toMatches.swap ?_)
  rintro _ _ _ _ _ _ ⟨Z,hz,rfl,rfl⟩
  exact .of ⟨Z,hz,rfl,rfl⟩

lemma fst (h : HConjugate σ X Y) : HGeometric X := by
  refine h.toMatches.fst (archRule qbar).closed ?_
  rintro _ _ _ _ _ _ ⟨Z,hz,rfl,rfl⟩
  exact hz.base bot_le

lemma snd (h : HConjugate σ X Y) : HGeometric Y :=
  h.swap.fst

lemma mono (h : HConjugate σ X' Y') {f g}
    (hf : X.IsHom X' f) (hg : Y.IsHom Y' g)
    (hd : twist σ (X.dR X' f) = Y.dR Y' g)
    (hi : Function.Injective f.mulVec) :
    HConjugate σ X Y :=
  h.toMatches.mono' ⟨hf,hg,hd,fun e => e.elim⟩ hi

lemma epi (h : HConjugate σ X Y) {f g}
    (hf : X.IsHom X' f) (hg : Y.IsHom Y' g)
    (hd : twist σ (X.dR X' f) = Y.dR Y' g)
    (hs : Function.Surjective f.mulVec) :
    HConjugate σ X' Y' :=
  h.toMatches.epi' ⟨hf,hg,hd,fun e => e.elim⟩ hs

lemma sum (h : HConjugate σ X Y) (h' : HConjugate σ X' Y') :
    HConjugate σ (X.sum X') (Y.sum Y') :=
  of_matches (h.toMatches.sum h'.toMatches HConjugateBase.closed)

lemma tens (h : HConjugate σ X Y) (h' : HConjugate σ X' Y') :
    HConjugate σ (X.tens X') (Y.tens Y') :=
  of_matches (h.toMatches.tens h'.toMatches HConjugateBase.closed)

lemma dual (h : HConjugate σ X Y) : HConjugate σ X.dual Y.dual :=
  of_matches (h.toMatches.dual HConjugateBase.closed)

lemma eval (h : HConjugate σ X Y) (u : TensorExpr) :
    HConjugate σ (X.eval u) (Y.eval u) :=
  of_matches ((HConjugateBase.closed.matches σ).eval h.toMatches u)

lemma reindex (h : HConjugate σ X Y) (e : n ≃ m) :
    HConjugate σ (X.reindex e) (Y.reindex e) :=
  of_matches (h.toMatches.reindex e)

lemma changeFrames (h : HConjugate σ X Y) {b b' d d' : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint qbar d)
    (hb' : IsRationalPoint ℚ b') (hd' : IsRationalPoint qbar d')
    (he : twist σ d = d') :
    HConjugate σ (X.changeFrames b d) (Y.changeFrames b' d') :=
  of_matches (h.toMatches.changeFrames hb hd hb' hd' he)

end HConjugate
end OAI.NumberTheory.Transcendence.MumfordTate
