module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BundleFormula
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.K0


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
namespace Coh

universe u v

section Defs

variable {k R : Type} [CommRing k] [CommRing R]
variable (H : Coh.{u} k R) (c : H.C1)

/-- The fundamental relation: a class expressible in line bundles has `i`-th Newton class
given by replacing every line with c₁(line)^i in such an expression. -/
def rootGraph (X : SchFT k) (i : ℕ) : AddSubgroup (K0 X.X × H.g X (2*i)) :=
  AddSubgroup.closure (Set.range fun L : X.X.Line =>
    (K0.line L, H.pow X (c X L) i (by omega)))

/-- The i-th Newton operation, characterized by the splitting principle: to determine the
result on x, pull back to test schemes where x decomposes into lines. -/
def IsPsum (X : SchFT k) (i : ℕ) (f : K0 X.X →+ H.g X (2*i)) : Prop :=
  ∀ (T : SchFT k) (t : T ⟶ X) [Smooth t.hom] [IsProjective t.hom]
    (x : K0 X.X) (y : H.g T (2*i)),
    (K0.pull t.hom x, y) ∈ H.rootGraph c T i → H.pull t _ (f x) = y

/-- Integral power sum (Newton) classes. Uses zero if the characterization has no solution;
`ChernIdentities` below guarantees existence and uniqueness under the `Splitting` hypotheses. -/
def psum (X : SchFT k) (i : ℕ) : K0 X.X →+ H.g X (2*i) := by
  classical
  exact if h : ∃ f, H.IsPsum c X i f then h.choose else 0

end Defs

section Field

variable {k R : Type} [CommRing k] [Field R]
variable (H : Coh.{u} k R) (c : H.C1)

/-- The Chern character component of degree `i`, over characteristic-zero fields. -/
def ch (X : SchFT k) (i : ℕ) : K0 X.X →+ H.g X (2*i) :=
  (i.factorial : R)⁻¹ • H.psum c X i

lemma ch_apply (X : SchFT k) (i : ℕ) (x) :
    H.ch c X i x = (i.factorial : R)⁻¹ • H.psum c X i x :=
  rfl

lemma factorial_ch [CharZero R] (X : SchFT k) (i : ℕ) (x) :
    i.factorial • H.ch c X i x = H.psum c X i x := by
  rw [ch_apply, ← Nat.cast_smul_eq_nsmul R]
  exact smul_inv_smul₀ (by exact_mod_cast i.factorial_ne_zero) _

end Field

section Thm

variable {k R : Type} [CommRing k]

/-- Power sum package. -/
structure PowerLaw [CommRing R] (H : Coh.{u} k R) (c : H.C1) (good : SchFT k → Prop) :
    Prop where
  isPsum_iff {X} (hx : good X) (i : ℕ) (f) : H.IsPsum c X i f ↔ f = H.psum c X i
  psum_line {X} (hx : good X) (i : ℕ) (L : X.X.Line) :
    H.psum c X i (K0.line L) = H.pow X (c X L) i (by omega)
  pull_psum {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y) (i : ℕ) (x) :
    H.pull f _ (H.psum c Y i x) = H.psum c X i (K0.pull f.hom x)

/-- Twist formula for Chern characters. -/
structure TwistLaw [Field R] (H : Coh.{u} k R) (c : H.C1) (good : SchFT k → Prop) :
    Prop where
  ch_twist {X} (hx : good X) (L : X.X.Line) (i : ℕ) (x : K0 X.X) :
    H.ch c X i (K0.twist L x) =
      ∑ j : Fin (i+1), H.cup X (show 2*((i-j.val : ℕ) : ℤ) + 2*j.val = 2*i by omega)
        (H.ch c X (i-j.val) (K0.line L)) (H.ch c X j.val x)

end Thm

end Coh

universe u v

class ChernIdentities : Prop where
  power {k R : Type} [CommRing k] [CommRing R] {H : Coh.{u} k R} {c : H.C1} {good} :
    H.Splitting c good → H.PowerLaw c good
  twist {k R : Type} [CommRing k] [Field R] [CharZero R]
      {H : Coh.{u} k R} {c : H.C1} {good} :
    H.Splitting c good → H.TwistLaw c good

namespace Coh

section API

variable {k R : Type} [CommRing k]

lemma Splitting.power [CommRing R] [ChernIdentities.{u}] {H : Coh.{u} k R} {c : H.C1} {good}
    (h : H.Splitting c good) : H.PowerLaw c good :=
  ChernIdentities.power h

variable [Field R] {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop}

lemma Splitting.twist [CharZero R] [ChernIdentities.{u}] (h : H.Splitting c good) :
    H.TwistLaw c good :=
  ChernIdentities.twist h

namespace PowerLaw

variable (h : H.PowerLaw c good)
include h

lemma ch_line {X} (hx : good X) (i : ℕ) (L : X.X.Line) :
    H.ch c X i (K0.line L) = (i.factorial : R)⁻¹ • H.pow X (c X L) i (by omega) := by
  rw [ch_apply, h.psum_line hx]

lemma ch_zero_line {X} (hx : good X) (L : X.X.Line) :
    H.ch c X 0 (K0.line L) = H.one X := by
  rw [h.ch_line hx, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  exact H.pow_zero _ _ _

lemma ch_one_line {X} (hx : good X) (L : X.X.Line) :
    H.ch c X 1 (K0.line L) = c X L := by
  rw [h.ch_line hx, Nat.factorial_one, Nat.cast_one (R := R), inv_one, one_smul]
  exact H.pow_one _ _ _

lemma pull_ch {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y) (i : ℕ) (x) :
    H.pull f _ (H.ch c Y i x) = H.ch c X i (K0.pull f.hom x) := by
  rw [ch_apply, map_smul, h.pull_psum hx hy, ch_apply]

end PowerLaw

namespace TwistLaw

lemma ch_twist_sub (ht : H.TwistLaw c good) (hp : H.PowerLaw c good)
    {X} (hx : good X) (L : X.X.Line) (i : ℕ) (x : K0 X.X) :
    H.ch c X i (K0.twist L x - x) =
      ∑ j : Fin i, H.cup X (show 2*((i-j.val : ℕ) : ℤ) + 2*j.val = 2*i by omega)
        (H.ch c X (i-j.val) (K0.line L)) (H.ch c X j.val x) := by
  have last (r : ℕ) (hr : r = 0) (e : 2*(r : ℤ) + 2*i = 2*i) :
      H.cup X e (H.ch c X r (K0.line L)) (H.ch c X i x) = H.ch c X i x := by
    subst r
    rw [hp.ch_zero_line hx]
    exact H.one_cup ..
  rw [map_sub, ht.ch_twist hx, Fin.sum_univ_castSucc]
  erw [last (i-i) (by omega), add_sub_cancel_right]
  rfl

lemma ch_twist_sub_eq_zero (ht : H.TwistLaw c good) (hp : H.PowerLaw c good)
    {X} (hx : good X) (L : X.X.Line) (i : ℕ) (x : K0 X.X)
    (h : ∀ j < i, H.ch c X j x = 0) :
    H.ch c X i (K0.twist L x - x) = 0 := by
  rw [ht.ch_twist_sub hp hx]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ j.isLt, map_zero]

lemma ch_twist_sub_succ (ht : H.TwistLaw c good) (hp : H.PowerLaw c good)
    {X} (hx : good X) (L : X.X.Line) (i : ℕ) (x : K0 X.X)
    (h : ∀ j < i, H.ch c X j x = 0) :
    H.ch c X (i+1) (K0.twist L x - x) =
      H.cup X (by omega) (c X L) (H.ch c X i x) := by
  have last (r : ℕ) (hr : r = 1) (e : 2*(r : ℤ) + 2*i = 2*((i+1 : ℕ) : ℤ)) :
      H.cup X e (H.ch c X r (K0.line L)) (H.ch c X i x) =
        H.cup X (by omega) (c X L) (H.ch c X i x) := by
    subst r
    rw [hp.ch_one_line hx]
  rw [ht.ch_twist_sub hp hx, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · exact last (i+1-i) (by omega) _
  · intro j _
    rw [h _ (show j.castSucc.val < i from j.isLt), map_zero]

end TwistLaw

end API

section Compare

variable {k R k' R' k₀ : Type} [CommRing k] [CommRing k'] [CommRing k₀]
variable [CommRing R] [CommRing R']
variable {H : Coh.{u} k R} {H' : Coh.{v} k' R'}

/-- Criterion to transport Chern classes in a fixed degree, used also e.g. between two fibers
of a smooth projective model `S`. It asks that the proposed comparison map extend along any
smooth projective test `T/S` to the cohomology of `T` pulled back to both sides, respecting the
powers of line classes there. Usually one has maps of graded cohomology rings respecting c₁,
which implies the powers condition. -/
def ComparesPowers (c : H.C1) (c' : H'.C1)
    (S : SchFT k₀) {X : SchFT k} {X' : SchFT k'} (f : X.X ⟶ S.X) (f' : X'.X ⟶ S.X)
    (i : ℕ) (g : H.g X (2*i) →+ H'.g X' (2*i)) : Prop :=
  ∀ (T : SchFT k₀) (t : T ⟶ S) [Smooth t.hom] [IsProjective t.hom],
    ∃ (Y : SchFT k) (a : Y ⟶ X) (b : Y.X ⟶ T.X)
      (Y' : SchFT k') (a' : Y' ⟶ X') (b' : Y'.X ⟶ T.X)
      (g' : H.g Y (2*i) →+ H'.g Y' (2*i)),
      IsPullback a.hom b f t.hom ∧ IsPullback a'.hom b' f' t.hom ∧
      (∀ x, g' (H.pull a _ x) = H'.pull a' _ (g x)) ∧
      ∀ L : T.X.Line,
        g' (H.pow Y (c Y (b.lineMap L)) i (by omega)) =
          H'.pow Y' (c' Y' (b'.lineMap L)) i (by omega)

end Compare

end Coh

class CompareChern : Prop where
  psum {k R k' R' k₀ : Type} [CommRing k] [CommRing k'] [CommRing k₀]
      [CommRing R] [CommRing R']
      {H : Coh.{u} k R} {H' : Coh.{v} k' R'} {c : H.C1} {c' : H'.C1}
      {good : SchFT k → Prop} {good' : SchFT k' → Prop}
      {S : SchFT k₀} {X : SchFT k} {X' : SchFT k'}
      {f : X.X ⟶ S.X} {f' : X'.X ⟶ S.X} {i : ℕ}
      {g : H.g X (2*i) →+ H'.g X' (2*i)}
      (cg : Coh.ComparesPowers c c' S f f' i g) (hs : IsQuasiProjective S.π)
      (hb : H.Splitting c good) (hb' : H'.Splitting c' good')
      (hx : good X) (hx' : good' X') (x : K0 S.X) :
      g (H.psum c X i (K0.pull f x)) = H'.psum c' X' i (K0.pull f' x)

namespace CompareChern

variable {k R k' R' k₀ : Type} [CommRing k] [CommRing k'] [CommRing k₀]
variable [Field R] [Field R'] [CharZero R] [CharZero R']
variable {H : Coh.{u} k R} {H' : Coh.{v} k' R'} {c : H.C1} {c' : H'.C1}
variable {good : SchFT k → Prop} {good' : SchFT k' → Prop}
variable {S : SchFT k₀} {X : SchFT k} {X' : SchFT k'}
variable {f : X.X ⟶ S.X} {f' : X'.X ⟶ S.X} {i : ℕ}
variable {g : H.g X (2*i) →+ H'.g X' (2*i)}

lemma ch [CompareChern.{u,v}]
    (cg : Coh.ComparesPowers c c' S f f' i g) (hs : IsQuasiProjective S.π)
    (hb : H.Splitting c good) (hb' : H'.Splitting c' good')
    (hx : good X) (hx' : good' X') (x : K0 S.X) :
    g (H.ch c X i (K0.pull f x)) = H'.ch c' X' i (K0.pull f' x) := by
  have hn : (i.factorial : R') ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  apply smul_right_injective _ hn
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, H.factorial_ch, H'.factorial_ch]
  exact psum cg hs hb hb' hx hx' x

end CompareChern

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
