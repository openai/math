module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Cassette
public import OAI.ArithmeticGeometry.Langlands.PairStair
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Letters
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Through the near frame
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT Panel Word

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (c : Codec E K) (R : Rows G K) {b n : ℕ}

variable {M : Type} [Finite M] [AddCommGroup M]
variable {m : ℕ}
local notation "I" => Fin (m^2)
local notation "Ω" => Deck (Tape R n) I M
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel (Deck (Tape R n) (Fin (m^2)) M) C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}

/-- Frame quality allowance. Use PairStair with parameter `r`;
Booth tolerance `η`, often `r^2`. -/
@[expose] public def Audible (A η r rate : ℝ) (k : ℕ) :=
  stairError K (Fintype.card R.ι) (rate * k) (r * A) +
    Fintype.card R.ι * (4 * noise A η) ≤ 1

variable (hb : b ≤ n)

private def rail : Stripe Ω (Unit → R.ι → Word K (n-b)) :=
  Shift.lengthen ((Tile.word c hb).sufStripe Unit R.ι)

private lemma full :
    (rail c R (M := M) (m := m) hb).full = wrap ⊤ := by
  have t := (Tile.word c hb).full_sufStripe Unit R.ι
  ext
  rw [← t]
  simp [wrap, rail, Shift.lengthen, Stripe.full_same, -Tile.full_sufStripe]

private lemma add {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X) (h : G) :
    coneAdd (B (wrap (glance c R hb h)).point) (B (rail c R hb).base.point) =
      B ((rail c R hb).line (redVec (n-b) (R.row h))).point := by
  have l v : (rail c R (M := M) (m := m) hb).line v =
      wrap (((Tile.word c hb).sufStripe Unit R.ι).line v) := by
    ext; simp [wrap, Stripe.line_same, rail, Shift.lengthen]
  have e : (Tile.word c hb).tail ∘ redVec n (R.row h) = redVec (n-b) (R.row h) :=
    funext fun _ => reduce_red (by omega) _
  rw [l, ← e, show (rail c R hb).base = wrap (front c R hb) from rfl, wrap_book, wrap_book,
    wrap_book]
  exact (Tile.word c hb).peek_add_pre B.left ((row_prim R h).map _)

variable [EvalAPI] [BookAPI] [PairStair]

public theorem through {r : ℝ} (club : Booth P X A (r^2)) (hr : 0 < r)
    {ι : R.ι → Type} [∀ j, Fintype (ι j)]
    {L : ∀ j, Layout X (ι j)} (clean : ∀ j, (L j).Fine (r^2))
    (g : ∀ j, ι j → G) {k : ℕ} {f : R.ι → R.ι → K}
    (basis : ApproxBasis f k)
    (close : ∀ j a, dist (R.row (g j a)) (f j) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹)
    (budget : Audible R A (r^2) r P.rate k) (x : Flag P X) :
    let a := P.book X (wrap (front c R hb)).point
    let y j := P.eval (L j) (fun i => (wrap (glance c R hb (g j i))).point)
    ∑ j, pairing (coneAdd (y j) a) x ≤ pairing
      (coneAdd (dilate (Fintype.card R.ι - 1) a) (P.book X (wrap ⊤).point)) x + dist x 0 := by
  intro a y
  let s := rail c R (M := M) (m := m) hb
  have hi := PairStair.const P .line s (fun j i => R.row (g j i)) hr clean
    (club.amp (cheap_point _)) basis close x

  have pos : 0 ≤ (Fintype.card R.ι:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  have book := ((Reading.joined s.base_le_full).scale_left pos).map_add (P.book X)
  rw [StairSide.total, book, Book.map_scale _ _ pos,
      show s.full = wrap ⊤ from full .., Nat.card_unique, Nat.cast_one, mul_one] at hi
  have each j : pairing (coneAdd (y j) a) x ≤
      pairing (P.eval (L j) (fun i =>
        (s.along .line (redVec (n-b) (R.row (g j i)))).point)) x +
      4 * noise A (r^2) * dist x 0 :=
    (sub_le_iff_le_add'.mp
      ((abs_le.mp (abs_pairing_sub_le ..)).2.trans
        (mul_le_mul_of_nonneg_right
          (club.add (clean j) (club.straight (clean j) (fun i => cheap_point
            (wrap (glance c R hb (g j i)))))
            (club.constant (clean j) (cheap_point s.base))
            (club.straight (clean j) (fun i => cheap_point _))
            (fun _ _ => add ..))
          dist_nonneg)))
  apply (Finset.sum_le_sum (fun j _ => each j)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (add_le_add hi le_rfl).trans (by
    rw [add_assoc, ← mul_assoc (Fintype.card R.ι : ℝ), ← add_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right budget dist_nonneg).trans (one_mul _).le))

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
