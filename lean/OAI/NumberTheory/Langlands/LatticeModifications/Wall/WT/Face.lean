module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject

/-!
# Chamber offer axioms

This separates finite-refinement comparisons from passage to calibrated
complex weight values. `Chamber` describes prescriptions at one chamber
and one auxiliary monomial, using the offers of `../Ordnance/Offer.lean`. For details of
geometric prescription (identifying the observable as a cycle measurement,
not merely an abstract solution of these axioms), see the implementation
side.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Ordnance Plaques MulOpposite

variable {R : Roster} {S : Shape R} (A : Ordnance S)
    {σ : Type} [Finite σ] (d : Dial S σ)

/-- Undo a marker translation when receding from a fine palette
to a coarse one: plaque acted on by the inverse. -/
def undo (D : Setting R) (j : R.JAll) (c : Set D.D) :=
  (op j⁻¹ • ·) ⁻¹' c

def oldLevel (j : R.JAll) (V : Subgroup R.JAll) : Subgroup R.JAll :=
  V.comap (MulAut.conj j).toMonoidHom

variable [BM (Space R.k)] [Biv (Space R.k)]

/-- Bounded marked input. -/
abbrev Input (S : Shape R) (i : R.I) (a : ℕ) :=
  Op (bounded R.p R.k R.σ (S.profile i).word a).toPt

/-- Expressions at this measurement degree must ignore these inputs. -/
def Negligible {i : R.I} (j : ℕ) (e : (S.profile i).Aux → ℕ)
    {a : ℕ} (x : Input S i a) :=
  x = 0 ∨
  (∃ n : ℤ, n ≠ j - (wordDim (S.profile i).word : ℤ) - (∑ u, e u : ℕ)
    ∧ x.HasDegree n) ∨
  ∃ u, (S.profile i).dim u < e u


abbrev Prescription (A : Ordnance S) (σ : Type) [Finite σ] (i : R.I) :=
  ∀ {a : ℕ}, Input S i a → A.Offer σ → Prop

structure Chamber (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (p : Prescription A σ i) : Prop where
  valid {a} (x : Input S i a) (w) :
    p x w → w.Valid (A.alcove d)
  supply {a} (x : Input S i a) :
    ∃ w, p x w ∧ w.Issued j
  mix {a} (x y z : Input S i a) (q : ℚ) (h : Negligible j e (x - (y + q • z)))
    {u v w} (hx : p x u) (hy : p y v) (hz : p z w) :
    AfterFine A.D fun V c =>
      u.CanTest V c ∧ v.CanTest V c ∧ w.CanTest V c ∧
      ∀ δ, Leaf.Mix (A.alcove d)
        (u.test δ c) (v.test δ c) q (w.test δ c)
  translate {a b} (x : Input S i a) (g : R.J) (h : g.Allows a b)
      {u v} (hu : p x u) (hv : p (x.post (bounded.translate _ h) rfl) v) :
    ∃ t : ℤ, AfterFine A.D fun V c =>
      let c' := undo A.D (R.wtDiag g) c
      u.CanTest (oldLevel (R.wtDiag g) V) c' ∧ v.CanTest V c ∧
      ∀ δ, Leaf.Same (A.alcove d) (u.test δ c') (v.test (δ+t) c)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
