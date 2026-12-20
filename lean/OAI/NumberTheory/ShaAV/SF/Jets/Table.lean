module

public import Mathlib.LinearAlgebra.Matrix.IsDiag

public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
# Padded packets and test data

A table has square matrices with standard replication and padding.
An additional choice of test matrices over the coefficient field is
asked to differ from the packet matrices only by controlled diagonal
factors; this is the freedom used to clear denominators. Thus an
ordinary probe comparison using an axis transfer can always replace
it by the corresponding test between auxiliary operators. Similarly
the center at a torsion endpoint for the distinguished term can be
replaced **exactly**, with auxiliary factors, by a torsion test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Filter

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- Standard pad shape. -/
abbrev board (u : ParamV) (j : ℕ) : Shape where
  I := PadV u.dim j
  wt i := i.2.val
  edge := j

/-- A padded family. The permutation-of-sites behavior only needs to
hold on a high-density set of columns. -/
structure Table (A : ArenaV u K) (d : ℕ) [NeZero d] extends Domain A d where
  packet (j : ℕ) : Pack toDomain (board u j)
  solid : Solid packet
  loc : ∀ᶠ (j : ℕ) in atTop, TestLoc j (packet j) 1
  perm : d = u.D → ∀ ε, 0 < ε → ∀ᶠ (j : ℕ) in atTop,
    ∃ bad : Finset (CoordV u d j),
      (bad.card : ℝ) ≤ ε * Fintype.card (CoordV u d j) ∧
      ∀ t x y, y ∉ bad → (packet j).center (tor t) x y ≠ 0 →
        y.1.val = x.1.val + (A.iso t).val

variable {A : ArenaV u K} {d : ℕ} [NeZero d]

abbrev LeafV (u : ParamV) (d j k : ℕ) := CoordV u d j × Fin k

def Table.stem (T : Table A d) (z : A.Zone) (j : ℕ) :
    Matrix (CoordV u d j) (CoordV u d j) K :=
  copy K ((T.packet j).center z)

def Table.forward (T : Table A d) (z : A.Zone) (a : T.Path) (j k : ℕ) :
    Matrix (LeafV u d j k) (LeafV u d j k) K :=
  copy K ((T.packet j).forward z a k)

structure Scaling {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ) (M : Matrix ι ι K) : Prop where
  unit : IsUnit M
  tag : Tag M b
  diag : M.IsDiag

structure Calibrated (T : Table A d) (J : ArchKitV A) : Prop where
  tor : d < u.D → ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ t,
    ∃ L R, Scaling (j * c) L ∧ Scaling (j * c) R ∧
      T.stem (T.tor t) j = L * J.tor d j t * R
  formal : d = u.D → ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ (k : ℕ) e,
    ∃ L R, Scaling (((j : ℝ) + k) * c) L ∧ Scaling (((j : ℝ) + k) * c) R ∧
      T.forward 0 (T.axis e) j k = L * J.formal d j k e * R

/-- One table per grid level. -/
abbrev Directory (A : ArenaV u K) := ∀ d [NeZero d], d ∣ u.D → Table A d

def Directory.Matches (B : Directory A) (J : ArchKitV A) : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : d ∣ u.D), Calibrated (B d hd) J

/-- The finite families required for the transfer construction. -/
structure Factory (A : ArenaV u K) where
  table (i : u.Index) : Table A (u.lvl i)
  arch : ArchKitV A
  calibrated : ∀ i, Calibrated (table i) arch

def Directory.factory (B : Directory A) (J : ArchKitV A) (h : B.Matches J) : Factory A where
  table i := B _ (u.lvl_dvd i)
  arch := J
  calibrated i := h _ (u.lvl_dvd i)

end OAI.NumberTheory.ShaFiniteness.Jets.Raw
