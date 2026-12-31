module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Result
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.SlotForm
import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

/-!
# Section realization in cleared degrees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space QC
variable {k : Type} [Field k]

variable {A : CommAlgCat.{0} k} {X Y : Space k} {I : Type} [Fintype I]
variable (L : I → Slot X)
variable (f : X ⟶ Y)

variable {L}

def Tensor.subst {n} (T : Tensor L n) (Q : Form Y T.out.idx) : Form Y (Key L) where
  eval z := read Q z.1 (T.coeff z.2)
  naturality := by
    intro A B z z' φ e
    subst z'
    change φ (read Q _ _) = _
    rw [read_map]
    simp_rw [T.natural]
    rfl

lemma scale {n} (T : Tensor L n) {Q : Form Y T.out.idx}
    {r} (hQ : Homogeneous Q r) (y : Y A) (z : Key L → A) (m : I → A) :
    read (T.subst Q) y (stretch L z m) =
      (∏ i, m i ^ (n i * r)) * read (T.subst Q) y z := by
  change read Q y (T.coeff _) = _ * read Q y (T.coeff z)
  have e := funext fun j => T.scale z j m
  unfold stretch
  rw [e, hQ, ← Finset.prod_pow]
  simp_rw [pow_mul]

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [Infinite k] [ProperDescent k]
include p

theorem realize_clear (hy : IsAffine Y) (h : UniversallyClosed f) (seen : Seen L f)
    (M : Line X) (s : M.sheaf.Sec)
    (n : I → ℕ) (pos : ∀ i, 0 < n i) (d : ℕ) (hd : 0 < d)
    (cls : d • M.cls = ∑ i, n i • (L i).line.cls) :
    ∃ r > 0, ∃ P, Realizes L f M s (fun i => n i * r) (d * r) P := by
  obtain ⟨T⟩ := Tensor.exists_tensor L n
  have e : (M.pow d).cls = T.out.line.cls := by rw [T.cls, ← cls, Line.cls_pow, natCast_zsmul]
  obtain ⟨α⟩ := (Line.cls_eq_iff ..).mp e
  let s' := (M.powSec s d).map α.hom
  have sep : Separates f T.out.t := by
    intro K hk x y e c nz u v
    have m := T.out.match_of_parallel hk nz u v
    exact seen hk x y e (fun i => T.sees hk x y m i (pos i).ne')
  obtain ⟨r, Q, hr, hQ, vQ⟩ := slot_form f p T.out hy h sep s'
  refine ⟨r, hr, T.subst Q, fun i => Nat.mul_pos (pos i) hr, Nat.mul_pos hd hr, scale T hQ, ?_⟩
  intro A _ x fr a
  obtain ⟨b, eq⟩ := T.reads x fr
  change ∃ u : Aˣ, read Q (f.app x) (T.coeff (row L x fr)) = _
  rw [← eq, vQ]
  let c := b.transport α.symm
  let d' := a.pow d
  refine ⟨((d'.ratio c)⁻¹) ^ r, ?_⟩
  have eq : c.coeff ((M.powSec s d).eval x) = b.coeff (s'.eval x) :=
    Line.Frame.coeff_transport ..
  rw [← eq]
  conv_lhs => rw [← d'.scale_ratio c]
  rw [Line.Frame.coeff_scale]
  dsimp only [d']
  rw [Line.Frame.coeff_powSec, mul_pow, pow_mul, Units.val_pow_eq_pow_val]

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
