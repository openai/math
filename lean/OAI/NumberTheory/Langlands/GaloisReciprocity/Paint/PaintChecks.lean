module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster.Checks

/-!
# Checking warmups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
open ArithmeticIntersections Packet

variable {t : Terrain} {σ τ : Roster} {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {T : ETape P L} (g : Paint σ t T)

def holds (z : Zone) : σ.Check t → Prop
  | .gen f e c => ∀ B : t.Frame L, B.val.band.len = t.L →
      ∑ i, f i * rk (g.gen B (z.atWidth B) (e i)) ≤ c * (T.mult * B.val.mass)
  | .joint p f e c => ∀ B : t.Frame L, B.val.band.len = t.L → ∀ l r, l < r →
      ∑ i, f i * (P.place p).len (g.joint B (z.atWidth B) p l r (e i)).obj ≤
        c * ((r-l) * (T.mult * B.val.mass))
  | .split p i u v x => g.Split z p i u v x
  | .pay ε c x => (g.glyph x).Pays z T.mult ε c

def record (z : Zone) : Set (σ.Check t) := {k | g.holds z k}

def pull (f : τ.Map σ) : Paint τ t T where
  glyph x := g.glyph (f.v x)
  ink p {_} x := g.ink p (f.s x)

variable (f : τ.Map σ) (B : t.Frame L) (w : ℝ)

theorem gen_rename {a} (e : PPTerm τ.V a) :
    g.gen B w (e.rename f.v) = (g.pull f).gen B w e :=
  PPTerm.eval_rename f.v (g.generic B w) e

theorem joint_rename (p l h) {a} (e : PPTerm τ.Local a) :
    g.joint B w p l h (e.rename f.pitched) = (g.pull f).joint B w p l h e :=
  PPTerm.eval_rename f.pitched (g.pitched B w p l h) e

theorem record_pull (z : Zone) :
    (g.pull f).record z = f.check ⁻¹' g.record z := by
  ext k
  change (g.pull f).holds z k ↔ g.holds z (f.check k)
  cases k with
  | pay | split => rfl
  | gen => simp only [holds, Roster.Map.check, gen_rename]
  | joint => simp only [holds, Roster.Map.check, joint_rename]

variable {g} {z : Zone}

theorem Warm.funded (h : g.Warm z) : Roster.Funded (g.record z) :=
  fun x => h.cheap x

theorem Warm.pull (h : g.Warm z) : (g.pull f).Warm z where
  pure x := h.pure _
  cheap x := h.cheap _
  for_ink p {_} x := by
    change (g.ink p (f.s x)).For z (g.glyph (f.v (τ.sv x)))
    rw [f.v_sv]
    exact h.for_ink ..
  flat p {_} x := by
    change (g.ink p (f.s (τ.hs x))).Flat z
    rw [f.s_hs]
    exact h.flat p _
  backed x := by
    change (g.glyph (f.v (τ.hv x))).Backed z
    rw [f.v_hv]
    exact h.backed ..

end OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
