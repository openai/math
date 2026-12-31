module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Return
public import OAI.NumberTheory.Langlands.LatticeModifications.Vdet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
import OAI.NumberTheory.Langlands.LatticeModifications.SocketLat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Returned points attain minimum signature

Using the Hasse graph inequality and index calculation. Indeed a
returned point has an integral packed voucher (with integral inverse),
i.e. the two lattices are the same there, giving a terminal signature.
All signatures attained by the price tag have index zero, so the Hasse
graph inequality over fields gives that they are bounded below by this
terminal signature.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse Wall

variable {p : ℕ} [Fact p.Prime]
  {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p] {n D : ℕ}

lemma Shelf.N_pair {s : BankSpec} (r : s.shelf (Fin n)) (D : ℕ)
    {Z : s.Bank (Laurent p A)} (h : ∀ j, (Z j).Bounded 0) :
    (r.pair D Z).N = (r.pair D Z).M := by
  show Lat.gauge _ ((Lat.std ..).map _) = _
  rw [Lat.map_std]
  exact ((r.bounded_pack le_rfl Z).mpr h).gauge_im ()

namespace Wall.Shape

variable {R : Roster} {S : Shape R} {i : R.I} {a : Option (S.profile i).Aux}
  {d : (S.profile i).Desk a} {r : ((S.profile i).spec a).shelf (Fin n)}
  {l : ℕ∞} {b : ℕ} {v : Vein (S.gd l) (Sig b n)}

lemma DeskTag.profile (h : S.DeskTag i D d r v) (y : (S.atlas l).Pt) :
    (v.sig y).index = 0 ∧ (v.sig y).High := by
  induction y using Pt.inductionField with
  | point K x =>
    have := ZeroCast.algebra R.k (AlgebraicClosure K) R.p
    have := ZeroCast.charP (R := AlgebraicClosure K) R.p
    let B := CommAlgCat.of R.k (AlgebraicClosure K)
    let φ : CommAlgCat.of R.k K ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K _)
    let z := (S.pad ((by decide : (0 : ℕ∞) < 1).trans_le h.level) ⊤).app
      ((S.atlas l).map φ x)
    rw [← show point ((S.forget le_top).app z : S.atlas l B) ⊥ = point x ⊥ by
      rw [forget_pad, point_map]
      exact congrArg _ (Subsingleton.elim ..)]
    have hb := Field.toIsField B
    have hz := h.hasSig hb z
    exact ⟨S.index_wallet hb hz, hz.high⟩

lemma DeskTag.index (h : S.DeskTag i D d r v) (y : (S.atlas l).Pt) :
    (v.sig y).index = 0 := (h.profile y).1

variable {A : R.Alg} [PerfectRing A R.p] [IsDomain A]

lemma DeskTag.terminal (h : S.DeskTag i D d r v) (ha : IsField A)
    {x : S.atlas ⊤ A} (hx : S.Returned i D x) :
    (v.sig (point ((S.forget le_top).app x) ⊥)).Terminal := by
  let := ha.toField
  exact (h.hasSig ha x).terminal (r.N_pair D (hx.voucher d))

lemma DeskTag.sig_le_field (h : S.DeskTag i D d r v) (ha : IsField A)
    {x : S.atlas ⊤ A} (hx : S.Returned i D x) (y : (S.atlas l).Pt) :
    v.sig (point ((S.forget le_top).app x) ⊥) ≤ v.sig y :=
  (h.terminal ha hx).le (h.profile y).2 (h.index y)

lemma DeskTag.sig_le (h : S.DeskTag i D d r v)
    {x : S.atlas ⊤ (baseAlg R.k)} (hx : S.Returned i D x) (y : (S.atlas l).Pt) :
    v.sig (point ((S.forget le_top).app x) ⊥) ≤ v.sig y :=
  h.sig_le_field (Field.toIsField _) hx y

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
