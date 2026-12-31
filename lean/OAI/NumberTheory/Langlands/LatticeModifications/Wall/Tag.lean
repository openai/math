module

public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein

/-!
# Desk price tags

Interface for the geometric output at a standard reading station.

The class over the first level groupoid uses the sticker formula,
so a weighted sum over stations has a class calibration determined by the
clock hands. The class and price tag over a finite level are compatible
with Hasse graphs over perfect fields and pricing on perfect-valued arcs,
computed from **any** full lift of the point on that level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse

/-- Scale conditions for obtaining a price tag:
turn exponent, signature breadth, finite level, width (linear in D). -/
structure Sale (R : Roster) (D b ℓ w : ℕ) : Prop where
  pos : 0 < D
  perm : R.σ ^ D = 1
  breadth : w + 5 ≤ b
  pow : 4 * (2*b+1) < R.p ^ D
  level : 4*w + 5 ≤ ℓ

lemma Sale.level_one {R D b ℓ w} (h : Sale R D b ℓ w) : 1 ≤ (ℓ : ℕ∞) := by
  exact_mod_cast show 1 ≤ ℓ from le_trans (by omega) h.level

lemma Sale.mono {R D b ℓ w} (h : Sale R D b ℓ w) {w' : ℕ} (hw : w' ≤ w) :
    Sale R D b ℓ w' := by
  cases h
  exact ⟨by assumption, by assumption, by omega, by assumption, by omega⟩

namespace Shape

variable {R : Roster} (S : Shape R) (i : R.I) (D : ℕ) {a : Option (S.profile i).Aux}
  (d : (S.profile i).Desk a)
  {n : ℕ} (r : ((S.profile i).spec a).shelf (Fin n))

def deskClass (d : (S.profile i).Desk a) : EPicR (S.gd 1) :=
  (S.profile i).sticker R.p (fun j => EPicR.cls (S.panelLine ⟨i, j⟩)) d

/-- Price tag at the given desk. -/
structure DeskTag {b : ℕ} {l : ℕ∞} (v : Vein (S.gd l) (Sig b n)) : Prop where
  level : 1 ≤ l
  valid : v.Valid
  horiz : v.horiz = EPicR.pull (S.forgetMap level) (S.deskClass i d)
  narrow {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A) (j) :
    (S.voucher i D d x j).Bounded (D * S.thickness i : ℕ)
  margin {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A) :
    (S.wallet i D d r x).Margin b
  hasSig {A : R.Alg} [PerfectRing A R.p] [IsDomain A] (ha : IsField A)
      (x : S.atlas ⊤ A) :
    (S.wallet i D d r x).HasSig (v.sig (point ((S.forget le_top).app x) ⊥))
  price (A : ValEnv R.k) [PerfectRing A.R R.p] [PerfectRing A.K R.p] (x : S.atlas ⊤ A.R) :
    ∃ z : (S.wallet i D d r x).Price (v.sig (point ((S.forget le_top).app x) ⊥))
          (fun t => A.val (A.ι t)),
      z.budget.normal = v.pay A ((S.forget le_top).app x)

end Shape

class TagAPI (R : Roster) : Prop where
  tag (S : Shape R) (i : R.I) {D b ℓ : ℕ} (h : Sale R D b ℓ (D * S.thickness i))
    {a} (d : (S.profile i).Desk a) {n} (r : ((S.profile i).spec a).shelf (Fin n)) :
    ∃ v : Vein (S.gd ℓ) (Sig b n), S.DeskTag i D d r v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
