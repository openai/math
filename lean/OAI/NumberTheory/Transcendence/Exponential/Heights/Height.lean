module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget

/-!
# Heights for symmetric line bundles

Definition by the Tate limit of absolute logarithmic heights (natural logs).
`HeightSpec` includes validity and convergence for *all* presentations by
projective coordinates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence

namespace Exponential.Heights

/-- Projective data for a line bundle: finitely many sections which generate it.
Equivalently an isomorphism to a pullback of O(1). -/
structure Web (X : Scheme.{0}) where
  index : Type
  [finite : Finite index]
  line : X.Line
  sections : index → X.Raw
  generates : line.Generates sections

attribute [instance] Web.finite

variable {X : Scheme.{0}}

/-- Vector of homogeneous coordinates at a point (here in raw fiber coordinates). -/
def Web.coords (p : Web X) {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) :
    p.index → R := fun i => x.eval (p.sections i)

def Web.height (p : Web X) (x : X.pt qbar) : ℝ := Arith.projectiveHeight (p.coords x)

/-- A pair of projective presentations, using that arbitrary line bundles on
projective varieties are differences of very ample bundles. -/
structure PrintPair (X : Scheme.{0}) where
  top : Web X
  bot : Web X


def PrintPair.line (p : PrintPair X) := p.top.line / p.bot.line
def PrintPair.height (p : PrintPair X) (x : X.pt qbar) := p.top.height x - p.bot.height x

open Classical in
/-- Some chosen Weil height by presentations (junk if no presentation exists). -/
def weilHeight (L : X.Line) : X.pt qbar → ℝ :=
  if h : ∃ p : PrintPair X, p.line = L then h.choose.height else 0

end Exponential.Heights

namespace AGp

variable {S : Scheme.{0}} {A B : AGp S}

abbrev Line (A : AGp S) := A.alg.X.Line

/-- Symmetric up to isomorphism. -/
def IsEven (A : AGp S) (L : A.Line) : Prop :=
  (A.negHom.hom.lineMap L).Isomorphic L

namespace IsEven

variable {L M : A.Line}

lemma iso (h : A.IsEven L) (e : L.Isomorphic M) : A.IsEven M :=
  (e.symm.pull _).trans (LineBundle.Isomorphic.trans h e)

lemma one (A : AGp S) : A.IsEven 1 := by
  rw [IsEven, map_one]

lemma mul (h : A.IsEven L) (k : A.IsEven M) : A.IsEven (L * M) := by
  rw [IsEven, map_mul]
  exact LineBundle.Isomorphic.mul h k

lemma inv (h : A.IsEven L) : A.IsEven L⁻¹ := by
  rw [IsEven, map_inv]
  exact LineBundle.Isomorphic.inv h

lemma pow (h : A.IsEven L) (n : ℕ) : A.IsEven (L ^ n) := by
  rw [IsEven, map_pow]
  exact LineBundle.Isomorphic.pow h n

lemma zpow (h : A.IsEven L) (n : ℤ) : A.IsEven (L ^ n) := by
  rw [IsEven, map_zpow]
  exact LineBundle.Isomorphic.zpow h n

lemma pull (h : A.IsEven L) (f : B ⟶ A) :
    B.IsEven (f.alg.hom.lineMap L) := by
  rw [IsEven, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    ← SFT.comp_hom, comm_alg_negHom, SFT.comp_hom, Scheme.Hom.comp_lineMap]
  exact LineBundle.Isomorphic.pull _ h

end IsEven

/-- Canonical height for symmetric line bundles on abelian varieties.
Only specify/use with `A.AbVar` and `A.IsEven L`. -/
def nt (A : AGp (Sp qbar)) (L : A.Line) (a : A.ratPt) : ℝ :=
  limUnder atTop fun n : ℕ => Exponential.Heights.weilHeight L ((2 ^ n : ℕ) • a).val / 4 ^ n

end AGp

namespace Exponential.Heights

class Square : Prop where
  nsmul {A : AGp (Sp qbar)} (hA : A.AbVar) {L : A.Line} (h : A.IsEven L) (n : ℕ) :
    ((n • 𝟙 A).alg.hom.lineMap L).Isomorphic (L ^ (n ^ 2))

class HeightSpec : Prop where
  exists_presentation {A : AGp (Sp qbar)} (hA : A.AbVar) (L : A.Line) :
    ∃ p : PrintPair A.alg.X, p.line = L
  convergence {A : AGp (Sp qbar)} (hA : A.AbVar)
    {L : A.Line} (h : A.IsEven L) (p : PrintPair A.alg.X) (e : p.line.Isomorphic L) (a : A.ratPt) :
    Tendsto (fun n : ℕ => p.height ((2 ^ n : ℕ) • a).val / 4 ^ n)
      atTop (𝓝 (A.nt L a))

  nt_iso {A : AGp (Sp qbar)} (hA : A.AbVar)
    {L M : A.Line} (h : A.IsEven L) (e : L.Isomorphic M) (a : A.ratPt) :
    A.nt L a = A.nt M a
  nt_mul {A : AGp (Sp qbar)} (hA : A.AbVar)
    {L M : A.Line} (h : A.IsEven L) (k : A.IsEven M) (a : A.ratPt) :
    A.nt (L * M) a = A.nt L a + A.nt M a
  nt_pull {A B : AGp (Sp qbar)} (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B)
    {L : B.Line} (h : B.IsEven L) (a : A.ratPt) :
    A.nt (f.alg.hom.lineMap L) a = B.nt L (f.pt _ a)
  nt_nsmul {A : AGp (Sp qbar)} (hA : A.AbVar)
    {L : A.Line} (h : A.IsEven L) (n : ℕ) (a : A.ratPt) :
    A.nt L (n • a) = (n : ℝ)^2 * A.nt L a

namespace HeightSpec

variable [HeightSpec] {A : AGp (Sp qbar)} (hA : A.AbVar) {L : A.Line}

include hA

lemma nt_one (a) : A.nt 1 a = 0 := by
  have e := nt_mul hA (.one _) (.one _) a
  rwa [one_mul, left_eq_add] at e

lemma nt_inv (h : A.IsEven L) (a) : A.nt L⁻¹ a = - A.nt L a := by
  rw [eq_neg_iff_add_eq_zero, ← nt_mul hA h.inv h, inv_mul_cancel, nt_one hA]


lemma nt_pow (h : A.IsEven L) (n : ℕ) (a) :
    A.nt (L ^ n) a = n * A.nt L a := by
  induction n with
  | zero => simp [nt_one hA]
  | succ n ih =>
    rw [pow_succ, nt_mul hA (h.pow n) h, ih, Nat.cast_succ, add_mul, one_mul]

lemma nt_zpow (h : A.IsEven L) (n : ℤ) (a) :
    A.nt (L ^ n) a = n * A.nt L a := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, nt_pow hA h]; simp
  · rw [zpow_neg, zpow_natCast, nt_inv hA (h.pow n), nt_pow hA h]; simp

end HeightSpec
end Exponential.Heights
end OAI.NumberTheory.Transcendence
