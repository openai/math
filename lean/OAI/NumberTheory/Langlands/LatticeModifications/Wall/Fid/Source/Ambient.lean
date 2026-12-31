module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-!
# Explicit coordinates for the normalization supplement
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

section

variable {R : Roster} (S : Shape R) (l : ℕ)

open Shape

/-- Teichmüller digits of matrix entries. -/
def entryChart : S.atlas l ⟶ R.meadow (S.Full l) where
  app {A} x
    | (⟨b,e,i,j⟩,n) =>
      (powMulEquiv (R.Coord A) (R.p ^ (n:ℕ))).symm
        (JetRing.coeff (Gauge.matrix (Matrices.block x b) e i j) n (by simp))
  naturality {A B} f x := by
    funext d
    obtain ⟨⟨b,e,i,j⟩,n⟩ := d
    let n' := R.p ^ (n:ℕ)
    apply (powMulEquiv (R.Coord B) n').injective
    change (powMulEquiv _ n') ((powMulEquiv _ n').symm
        (JetRing.coeff (Gauge.matrix (Matrices.block (Matrices.map (R.jetMap l f) x) b) e i j)
          n (by simp))) =
      (core.map R.p f ((powMulEquiv _ n').symm _)) ^ n'
    erw [MulEquiv.apply_symm_apply, Matrices.block_map, ← map_pow, powMulEquiv_symm_pow_p]
    exact JetRing.coeff_map _ _ _ _

theorem digits {A : R.Alg} (x : S.atlas l A) (b : S.Block)
    (e : b.Factors) (i j : Fin b.count) (n : Fin l) :
    ((entryChart S l).app x (⟨b,e,i,j⟩, n)) ^ R.p ^ (n:ℕ) =
      JetRing.coeff (Gauge.matrix (Matrices.block x b) e i j) n (by simp) :=
  powMulEquiv_symm_pow_p _ _ _

theorem expansion {A : R.Alg} (x : S.atlas l A) (b : S.Block)
    (e : b.Factors) (i j : Fin b.count) (a : Fin l → R.Coord A) :
    JetRing.of (∑ n, WittVector.teichmuller R.p (a n) * (R.p : WittVector R.p (R.Coord A)) ^ (n:ℕ)) =
        Gauge.matrix (Matrices.block x b) e i j ↔
      ∀ n, a n = (entryChart S l).app x (⟨b,e,i,j⟩, n) := by
  let m :=
    JetRing.of (l := l) (∑ n, WittVector.teichmuller R.p (a n) * (R.p : WittVector R.p (R.Coord A)) ^ (n:ℕ))
  have coef (n : Fin l) : a n ^ R.p ^ (n:ℕ) = m.coeff n (by simp) := by
    cases subsingleton_or_nontrivial (R.Coord A)
    · exact Subsingleton.elim ..
    have := ZeroCast.charP (R.Coord A) R.p
    symm
    rw [JetRing.coeff_of, WittVector.sum_coeff_eq_coeff_sum]
    · rw [Finset.sum_eq_single n, WittVector.teichmuller_mul_pow_coeff]
      · exact fun t _ h => WittVector.teichmuller_mul_pow_coeff_of_ne _
          (fun p => h (Fin.ext p.symm))
      · simp
    · intro k
      constructor
      intro t u
      have et : k = (t.val:ℕ) := by
        by_contra hn
        exact t.2.2 (WittVector.teichmuller_mul_pow_coeff_of_ne _ hn)
      have eu : k = (u.val:ℕ) := by
        by_contra hn
        exact u.2.2 (WittVector.teichmuller_mul_pow_coeff_of_ne _ hn)
      exact Subtype.ext (Fin.ext (et.symm.trans eu))
  constructor
  · intro h n
    apply (powMulEquiv (R.Coord A) (R.p ^ (n:ℕ))).injective
    rw [powMulEquiv_apply, powMulEquiv_apply, digits, coef, show m = _ from h]
  · intro h
    apply JetRing.ext
    intro k hk
    let n : Fin l := ⟨k, by simpa using hk⟩
    exact (coef n).symm.trans (by rw [h,digits])

/-- Perfect ambient with payload space Y. -/
abbrev ambient (Y : Space R.k) : Space R.k :=
  (R.meadow Unit ×ₛ R.meadow (S.Full l)) ×ₛ Y

/-- Ordinary ambient with payload model Q. -/
abbrev ordinary (Q : Space R.k) : Space R.k :=
  (R.unitFlat Unit ×ₛ R.unitFlat (S.Full l)) ×ₛ Q

/-- Model map for ambient. -/
def model {Y Q : Space R.k} (g : Y ⟶ Q) :
    ambient S l Y ⟶ ordinary S l Q :=
  prod.map (prod.map (R.meadowFlat _) (R.meadowFlat _)) g

/-- Embedding of skiff coordinate space into ambient. -/
def chart (Y : Space R.k) :
    (R.line ×ₛ S.atlas l) ×ₛ Y ⟶ ambient S l Y :=
  prod.map (prod.map R.lineMeadow.hom (entryChart S l)) (𝟙 Y)

/-- Dimension when the payload has dimension d. -/
abbrev dim (d : ℕ) : ℕ :=
  1 + Fintype.card (S.Full l) + d

end

section

variable {R : Roster} {S : Shape R} {O : Layer S}
  [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [Good (pt R.k)]
  {M : Farm O} {P : Payload R.k}

theorem model_coords {W : M.Skiff P} (h : W.Valid)
    {Q : Space R.k} (g : P.space ⟶ Q)
    {A : R.Alg} (x : M.space A) :
    let v := O.base.app (W.base.app x)
    (W.coords ≫ chart S O.level _ ≫ model S O.level g).app x =
      ((((), fun _ => M.param.val x),
        ((), fun i => core.proj R.p A ((entryChart S O.level).app v i))),
       g.app (W.view.app x)) := by
  intro v
  have e : M.t.app x = O.t.app (W.base.app x) := by rw [← h.param]; rfl
  change (((R.meadowFlat Unit).app (fun _ => O.t.app (W.base.app x)),
    (R.meadowFlat _).app ((entryChart S _).app v)), _) = _
  erw [← e, Ground.meadowFlat_app, Ground.meadowFlat_app]
  rfl

end

section

variable {R : Roster} (S : Shape R) (l : ℕ)

/-- Horizontal ambient, without line factor. -/
abbrev horizon (Y : Space R.k) : Space R.k :=
  R.meadow (S.Full l) ×ₛ Y

/-- Ordinary horizontal ambient. -/
abbrev shore (Q : Space R.k) : Space R.k :=
  R.unitFlat (S.Full l) ×ₛ Q

/-- Model for horizontal ambient. -/
def shoreMap {Y Q : Space R.k} (g : Y ⟶ Q) : horizon S l Y ⟶ shore S l Q :=
  prod.map (R.meadowFlat _) g

variable {S l} [ChowBM R.k] [Biv (Space R.k)] {P : Payload R.k}

/-- Pier map into horizontal ambient. -/
def pierChart (Y : P.Pier S l) : Y.space ⟶ horizon S l P.space :=
  prod.lift (Y.base ≫ entryChart S l) Y.view

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
