module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.MotivicAction.Germ
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# A canonical germ of Frobenius

For a variety over an algebraic extension of a finite field, choose an
endomorphism for each `n`. Eventually for `n` highly divisible:

* it commutes with any fixed morphism;
* it's Frobenius $p^n$ from a finite field model;
* it's compatible with any given model;
* it composes with the $p^n$-semilinear nudge to absolute $p^n$-power;
* it's multiplicative-under-powers.

Thus also comparison across models after highly divisible powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

open Spread Arith.Local CategoryTheory Filter AlgebraicGeometry

/-- Algebraic over a finite field. -/
class FFAlg (k : Type) [Field k] : Prop where
  alg : ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra F k),
    Algebra.IsAlgebraic F k

namespace FFAlg

variable {k : Type} [Field k]

lemma of (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k] :
    FFAlg k := ⟨F, _, inferInstance, inferInstance, inferInstance⟩

instance [Finite k] : FFAlg k := of k

instance (p : ℕ) [Fact p.Prime] : FFAlg (res (Qpbar p)) := of (res ℚ_[p])

instance (p : ℕ) [Fact p.Prime] : FFAlg (res ℂ_[p]) := of (res ℚ_[p])

end FFAlg

variable {k K : Type} [Field k] [Field K]
local instance (X : SchFT k) : IsFP X.π := {}

theorem FFAlg.model (p : ℕ) [CharP k p] [FFAlg k] (X : SchFT k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
      (Y : SchFT F) (u : Sp k ⟶ Sp F), Nonempty (SFT.Cart u X Y) := by
  obtain ⟨F,_,_,_,_⟩ := FFAlg.alg (k := k)
  obtain ⟨c,L,⟨U⟩⟩ := (spread_obj (RingTower.alg F k).spec X
    (inferInstanceAs (IsFP X.π))).exists
  have := RingTower.finite_alg F k c
  exact ⟨IntermediateField.adjoin F (c : Set k), _, Module.finite_of_finite F,
    inferInstance, L.val ⊥, _, ⟨U.cart (j := ⊤) bot_le⟩⟩

open IntermediateField in
theorem tendsto_iterateFrobenius (k : Type) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [FFAlg k] :
    Tendsto (fun n => iterateFrobenius k p n) highly (MotivicAction.near k) := by
  obtain ⟨F,_,_,_,_⟩ := FFAlg.alg (k := k)
  rw [MotivicAction.tendsto_near]
  intro x
  have := adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have : Finite F⟮x⟯ := Module.finite_of_finite F
  filter_upwards [highly_powId F⟮x⟯ p] with n hn
  rw [iterateFrobenius_def]
  exact congrArg Subtype.val (hn ⟨x, mem_adjoin_simple_self F x⟩)

variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]

/-- Absolute $p^n$ power. -/
abbrev absPower (X : SchFT k) (n : ℕ) : X.X ⟶ X.X :=
  X.X.iterateFrobenius p (X.natCast_zero p (CharP.cast_eq_zero k p)) n

/-- A canonical *germ* of Frobenius (individual values not canonical). -/
def highFrob (X : SchFT k) (n : ℕ) : X ⟶ X :=
  open scoped Classical in
  if h : ∃ f : X ⟶ X, f.hom ≫ nudge X.π (iterateFrobenius k p n) = absPower p X n
  then h.choose else 𝟙 X

variable [FFAlg k] [FFAlg K]

lemma highFrob_absPower (X : SchFT k) :
    ∀ᶠ n in highly, (highFrob p X n).hom ≫ nudge X.π (iterateFrobenius k p n) =
      absPower p X n := by
  filter_upwards [(tendsto_iterateFrobenius k p).eventually (MotivicAction.cart X.π)] with n e
  unfold highFrob
  split
  next h => exact h.choose_spec
  next h =>
    exfalso; apply h
    have w : absPower p X n ≫ X.π = X.π ≫ Sp.map (iterateFrobenius k p n) := by
      rw [← Scheme.iterateFrobenius_Sp]
      exact (Scheme.iterateFrobenius_naturality ..).symm
    exact ⟨⟨e.lift _ _ w, e.lift_snd ..⟩, e.lift_fst ..⟩

lemma highFrob_over {X : SchFT k} {Y : SchFT K} (f : X.X ⟶ Y.X)
    (u : Sp k ⟶ Sp K) (hf : f ≫ Y.π = X.π ≫ u) :
    ∀ᶠ n in highly, (highFrob p X n).hom ≫ f = f ≫ (highFrob p Y n).hom := by
  have g := tendsto_iterateFrobenius k p
  have g' := tendsto_iterateFrobenius K p
  have c := MotivicAction.comm_over X.π Y.π f u hf g g' (Eventually.of_forall fun n => by
    rw [← Scheme.iterateFrobenius_Sp, ← Scheme.iterateFrobenius_Sp]
    exact (Scheme.iterateFrobenius_naturality ..).symm)
  filter_upwards [c, highFrob_absPower p X, highFrob_absPower p Y,
    g'.eventually (MotivicAction.cart Y.π)] with n h hX hY e
  apply e.hom_ext
  · rw [Category.assoc, Category.assoc, hY, ← h, ← Category.assoc, hX]
    exact (Scheme.iterateFrobenius_naturality ..).symm
  · rw [Category.assoc, Category.assoc, SFT.Hom.over, hf, ← Category.assoc, SFT.Hom.over]

lemma highFrob_cart {X : SchFT k} {Y : SchFT K} {u : Sp k ⟶ Sp K} (c : SFT.Cart u X Y) :
    ∀ᶠ n in highly, c.Comm c (highFrob p X n) (highFrob p Y n) :=
  highFrob_over p c.hom u c.pb.w

lemma highFrob_nat {X Y : SchFT k} (f : X ⟶ Y) :
    ∀ᶠ n in highly, highFrob p X n ≫ f = f ≫ highFrob p Y n := by
  filter_upwards [highFrob_over p (X := X) (Y := Y) f.hom (𝟙 _) (by simp)] with n h
  exact SFT.Hom.ext h

omit [FFAlg k] in
lemma highFrob_eq_ffFrob (X : SchFT k) {n : ℕ} (h : PowId k p n) :
    highFrob p X n = ffFrob X h := by
  have e : iterateFrobenius k p n = RingHom.id k :=
    RingHom.ext fun x => (iterateFrobenius_def ..).trans (h x)
  have he (f : X ⟶ X) : f.hom ≫ nudge X.π (iterateFrobenius k p n) = f.hom := by
    rw [e, MotivicAction.id, Category.comp_id]
  unfold highFrob
  split
  next g => exact SFT.Hom.ext ((he _).symm.trans g.choose_spec)
  next g => exact (g ⟨ffFrob X h, he _⟩).elim

lemma highFrob_isFrob (X : SchFT k) : ∀ᶠ n in highly, IsFrob p n (highFrob p X n) := by
  obtain ⟨F, _, _, _, Y, u, ⟨c⟩⟩ := FFAlg.model p X
  filter_upwards [highFrob_cart p c, highly_powId F p] with n h g
  rw [highFrob_eq_ffFrob p Y g] at h
  exact ⟨F, _, inferInstance, inferInstance, g, u, Y, c, h⟩

omit [FFAlg k] in
lemma highFrob_zero (X : SchFT k) : highFrob p X 0 = 𝟙 _ := by
  rw [highFrob_eq_ffFrob p X PowId.zero, ffFrob_zero]

lemma highFrob_pow (X : SchFT k) :
    ∀ᶠ n in highly, ∀ m : ℕ, highFrob p X (n*m) = End.of (highFrob p X n) ^ m := by
  obtain ⟨F, _, _, _, Y, u, ⟨c⟩⟩ := FFAlg.model p X
  filter_upwards [highFrob_cart p c, highly_all_mul (highFrob_cart p c),
    highly_powId F p] with n hn hn' g m
  obtain rfl | hm := m.eq_zero_or_pos
  · rw [mul_zero, highFrob_zero, pow_zero]
    rfl
  specialize hn' m hm
  rw [highFrob_eq_ffFrob p Y g] at hn
  rw [highFrob_eq_ffFrob p Y (g.mul m), ffFrob_mul Y g] at hn'
  exact c.hom_ext (Eq.trans hn' (Eq.symm (cart_pow hn m)))

variable {p} {X : SchFT k} {f : X ⟶ X} {n : ℕ}

lemma IsFrob.high_pow (h : IsFrob p n f) (hn : 0 < n) :
    ∀ᶠ m in highly, highFrob p X (n*m) = End.of f ^ m := by
  obtain ⟨F, _, _, _, g, u, Y, c, h⟩ := h
  filter_upwards [(highly_mul hn).eventually (highFrob_cart p c)] with m hm
  rw [highFrob_eq_ffFrob p Y (g.mul m), ffFrob_mul Y g] at hm
  exact c.hom_ext (Eq.trans hm (Eq.symm (cart_pow h m)))

lemma IsFrob.high_div (h : IsFrob p n f) (hn : 0 < n) :
    ∀ᶠ m in highly, highFrob p X m = End.of f ^ (m / n) := by
  filter_upwards [(highly_div hn).eventually (h.high_pow hn), highly_dvd hn] with m h d
  rwa [Nat.mul_div_cancel' d] at h

lemma IsFrob.high_pow_nat (h : IsFrob p n f) {Y : SchFT k} {g : Y ⟶ Y}
    (hg : IsFrob p n g) (hn : 0 < n) (u : X ⟶ Y) :
    ∀ᶠ m in highly, (End.of f ^ m : End X) ≫ u = u ≫ (End.of g ^ m : End Y) := by
  filter_upwards [h.high_pow hn, hg.high_pow hn,
    (highly_mul hn).eventually (highFrob_nat p u)] with m e e' h
  rw [e, e'] at h
  exact h

section line

lemma _root_.AlgebraicGeometry.Scheme.iterateFrobenius_rawMap {T : Scheme.{0}}
    (h : (p : Γ(T, ⊤)) = 0) (n : ℕ) (s : T.Raw) :
    (T.iterateFrobenius p h n).rawMap s = s ^ p ^ n := by
  ext x
  exact Scheme.iterateFrobenius_stalkMap ..

lemma _root_.AlgebraicGeometry.Scheme.iterateFrobenius_lineMap {T : Scheme.{0}}
    (h : (p : Γ(T, ⊤)) = 0) (n : ℕ) (L : T.Line) :
    (T.iterateFrobenius p h n).lineMap L = L ^ p ^ n := by
  apply LineBundle.ext_frame
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  refine ⟨u ^ p ^ n, ?_, hu.pow _⟩
  rw [Units.val_pow_eq_pow_val, ← Scheme.iterateFrobenius_rawMap h n]
  exact hu.pull _

open Limits

lemma highFrob_absolute {Y : Scheme.{0}} [LocallyOfFinitePresentation (terminal.from Y)]
    (a : X.X ⟶ Y) :
    ∀ᶠ n in highly, (highFrob p X n).hom ≫ a = absPower p X n ≫ a := by
  filter_upwards [highFrob_absPower p X,
    (tendsto_iterateFrobenius k p).eventually (MotivicAction.absolute X.π a)] with n h g
  rw [← h, Category.assoc, g]

lemma highFrob_line {Y : Scheme.{0}} [LocallyOfFinitePresentation (terminal.from Y)]
    (a : X.X ⟶ Y) (L : Y.Line) :
    ∀ᶠ n in highly,
      (highFrob p X n).hom.lineMap (a.lineMap L) = a.lineMap L ^ p ^ n := by
  filter_upwards [highFrob_absolute (p := p) a] with n h
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h,
    Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  exact Scheme.iterateFrobenius_lineMap ..

end line

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces
