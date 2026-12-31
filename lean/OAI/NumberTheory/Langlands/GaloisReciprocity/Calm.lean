module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Density

/-!
# Interface: PP purity and age homogeneity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster}

def Roster.up (i : ℤ) {a} (x : σ.Local a) : σ.Local a := (x.1+i,x.2)

namespace Paint

variable (g : Paint σ t T)

/-- Joint reading, shifting all pitches by i. -/
def whorl (p : t.good) {k} (e : PPTerm σ.Local k) : Ink t (T.array k) p :=
  fun i B w a b => g.joint B w p a b (e.rename (Roster.up i))

def genericTerm {k} (e : PPTerm σ.V k) : Glyph t (T.array k) := fun B w => g.gen B w e

/-- Age-fraction linearity of generic and local joint PP ranks, all terms.
Raw coefficients (not normalized by T.mult). Stability in widths, slots, intervals. -/
structure Calm : Prop extends g.Warm .full where
  face {k} (e : PPTerm σ.V k) :
    ∃ r : ℝ, ∀ B w, rk (g.gen B w e) = r * B.val.mass
  glyph {k} (e : PPTerm σ.V k) : (g.genericTerm e).Pure .full
  wheel (p : t.good) {k} (e : PPTerm σ.Local k) :
    ∃ r : ℝ, ∀ i B w a b, a ≤ b →
      (P.place p).len (g.whorl p e i B w a b).obj = r * B.val.mass * (b-a)
  ink (p : t.good) {k} (e : PPTerm σ.Local k) : (g.whorl p e).Pure .full
  single (p : t.good) {k} (e : PPTerm σ.S k) (B w) {a b} (le : a ≤ b) :
    P.sp p a b _ (g.gen B w (e.rename σ.sv)) =
      g.joint B w p a b (e.rename fun x => (0,x))

set_option backward.isDefEq.respectTransparency.types false in
lemma whorl_zero (p : t.good) {k} (e : PPTerm σ.Local k) (B w a b) :
    g.whorl p e 0 B w a b = g.joint B w p a b e := by
  have hz : @Roster.up σ 0 = fun _ x => x := by funext k x; simp [Roster.up]
  rw [whorl,hz,PPTerm.rename_id]

end Paint

class AgeAPI : Prop where
  sparks {L : ℝ} (f : Fixture L) (t) : Sparks f t
  calm {L : ℝ} {f : Fixture L} {v : Venue f} {t σ} {x : Film v σ t} :
    x.Hot → StillAll x.profile → x.g.Calm

end OAI.NumberTheory.Langlands.GaloisReciprocity
