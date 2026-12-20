module

public import OAI.NumberTheory.ShaFiniteness.Tape.Spot

/-!
# Transition maps on vertical digits

For widths `m,n` and a shift `s ≥ 0`, multiplication by the `s`-power
of `q`, read modulo width `n`, factors through reading modulo width `m`
provided `n ≤ m+s`. The resulting transition maps are compatible with
operator actions and place splitting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj

variable {D : Script} (S : Square D) (q : Nat.Primes) {s t k m n : ℝ}

/-- From width m to width n by shifting by s. -/
def vstep (m n s : ℝ) :=
  (S.lowAct q n (D.pow q s)).comp (S.low q n m)

lemma vstep_zero (m n) : S.vstep q m n 0 = S.low q n m := by
  rw [vstep, D.pow_zero, S.lowAct_one]
  rfl

lemma vstep_low (hs : 0 ≤ s) (h : n ≤ m+s) (w) :
    (S.vstep q m n s).comp (S.low q m w) = S.vstep q w n s := by
  rcases le_total n 0 with hn|hn
  · exact Hom.ext fun _ => (S.subsingleton_V hn).elim ..
  unfold vstep
  rcases le_total n s with e|e
  · rw [S.lowAct_pow_long q hn e]
    simp
  rw [S.lowAct_pow q (sub_nonneg.mpr e) hs (sub_add_cancel n s)]
  have nm : n-s ≤ m := by linarith
  have nn : n-s ≤ n := by linarith
  rw [Hom.assoc _ _ (S.low q n m), Hom.assoc _ _ (S.low q n w), S.low_low q nn,
    S.low_low q nn, Hom.assoc, S.low_low q nm]

lemma vstep_lowAct (hs : 0 ≤ s) (h : n ≤ m+s) {f : D.R} (hf : f.Good D.n) :
    (S.vstep q m n s).comp (S.lowAct q m f) = (S.lowAct q n f).comp (S.vstep q m n s) := by
  rw [S.lowAct_eq q m hf le_rfl, ← Hom.assoc, S.vstep_low q hs h, vstep, vstep,
    Hom.assoc, S.low_send q n hf le_rfl]
  have c : (S.lowAct q n (D.pow q s)).comp (S.lowAct q n f) = Hom.comp _ _ :=
    (S.lowAct_commute q n (D.good_pow q hs) hf ((D.scalar_pow ..).commute f)).eq
  rw [← Hom.assoc, c, Hom.assoc]

lemma vstep_spot (v : VPlace D.K q) (hs : 0 ≤ s) (h : n ≤ m+s) :
    (S.vstep q m n s).comp (S.spot v m) = (S.spot v n).comp (S.vstep q m n s) := by
  rw [← S.spot_long v (le_max_left m n), ← S.spot_long v (le_max_right m n),
    S.vstep_lowAct q hs h (D.spotGood ..)]

lemma vstep_comp (hs : 0 ≤ s) (ht : 0 ≤ t) (h : n ≤ m+t) (k) :
    (S.vstep q m n t).comp (S.vstep q k m s) = S.vstep q k n (s+t) := by
  nth_rw 2 [vstep]
  rw [← Hom.assoc, S.vstep_lowAct q ht h (D.good_pow q hs),
    Hom.assoc, S.vstep_low q ht h, vstep, ← Hom.assoc,
    vstep, D.pow_add, S.lowAct_mul q n (D.good_pow q hs) (D.good_pow q ht)]
  rfl

lemma vstep_full (hs : 0 ≤ s) (h : n = m+s) :
    S.vstep q m n s = S.send (D.pow q s) m n := by
  rw [vstep, ← S.low_send q n (D.good_pow q hs) (D.wc_pow q hs h.ge), S.low_self]
  rfl

lemma vstep_exact (hs : 0 ≤ s) (h : n = m+s) :
    (S.vstep q m n s).range = (S.low q s n).ker := by
  rw [S.vstep_full q hs h, S.low_ker q hs n]
  rw [show n-s = m by linarith]

section Local
variable {q : Nat.Primes} (v : VPlace D.K q)

/-- Place factor of a digit. -/
abbrev piece (m) := (S.spot v m).range.sub

def ontoPiece (m) : (S.V m).obj ⟶ₒ S.piece v m :=
  (S.spot v m).restrict _ le_rfl

lemma val_ontoPiece (x) : (S.ontoPiece v m x).val = S.spot v m x := rfl

lemma surj_ontoPiece (m) : Function.Surjective (S.ontoPiece v m) := by
  intro y
  obtain ⟨x, hx⟩ := Hom.mem_range.mp y.property
  exact ⟨x, Subtype.ext hx⟩

lemma spot_piece (x : S.piece v m) : S.spot v m x.val = x.val := by
  obtain ⟨y,rfl⟩ := S.surj_ontoPiece v m x
  exact DFunLike.congr_fun (S.spot_sq v m) y

lemma ontoPiece_val (x : S.piece v m) : S.ontoPiece v m x.val = x :=
  Subtype.ext (S.spot_piece v x)

def pieceHom (f : (S.V m).obj ⟶ₒ (S.V n).obj) : S.piece v m ⟶ₒ S.piece v n :=
  (S.ontoPiece v n).comp (f.comp (S.spot v m).range.incl)

lemma val_pieceHom {f : (S.V m).obj ⟶ₒ (S.V n).obj}
    (h : f.comp (S.spot v m) = (S.spot v n).comp f) (x) :
    (S.pieceHom v f x).val = f x.val := by
  change ((S.spot v n).comp f) x.val = _
  rw [← h, Hom.comp_apply, S.spot_piece]

lemma pieceHom_onto {f : (S.V m).obj ⟶ₒ (S.V n).obj}
    (h : f.comp (S.spot v m) = (S.spot v n).comp f) (x) :
    S.pieceHom v f (S.ontoPiece v m x) = S.ontoPiece v n (f x) := by
  apply Subtype.ext
  rw [S.val_pieceHom v h]
  exact DFunLike.congr_fun h x

lemma pieceHom_exact {f : (S.V k).obj ⟶ₒ (S.V m).obj}
    {g : (S.V m).obj ⟶ₒ (S.V n).obj}
    (hf : f.comp (S.spot v k) = (S.spot v m).comp f)
    (hg : g.comp (S.spot v m) = (S.spot v n).comp g) (h : f.range = g.ker) :
    (S.pieceHom v f).range = (S.pieceHom v g).ker := by
  ext y
  rw [Hom.mem_range, Hom.mem_ker, ← Subtype.val_injective.eq_iff,
    S.val_pieceHom v hg]
  change _ ↔ g y.val = 0
  rw [← Hom.mem_ker, ← h, Hom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (S.val_pieceHom v hf x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (S.pieceHom_onto v hf x).trans (by rw [hx, S.ontoPiece_val])⟩

end Local
end OAI.NumberTheory.ShaFiniteness.Square
