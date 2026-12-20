module

public import OAI.NumberTheory.RankCircuits.Spectral.Series
public import OAI.NumberTheory.RankCircuits.EC.Clear

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env}

/-- A degree-two pencil ratio, entirely unit-valued on the master grid. -/
structure Test (J : Job E) extends Pencil E.T where
  read : Grid J.d → J.K
  read_ne : ∀ p, read p ≠ 0
  agree : ∀ p : Grid J.d, toPencil.val p = J.incl (read p)

namespace Test

variable {J : Job E}

theorem eval (t : Test J) (p : Grid J.d) (x : Z) (hx : pr x = p) :
    t.num x / t.den x = J.incl (t.read p) := by
  rw [← Pencil.val_pr, hx, t.agree]

theorem reads {S : Type*} (t : Test J) (p : S → Grid J.d) (x : S → Z)
    (hx : ∀ s, pr (x s) = p s) :
    t.toPencil.Reads x (J.incl ∘ t.read ∘ p) := by
  intro s
  have eq := t.eval _ _ (hx s)
  have h : t.den (x s) ≠ 0 := fun hn => by
    rw [hn, div_zero] at eq
    exact (map_ne_zero J.incl).mpr (t.read_ne _) eq.symm
  exact ⟨h, by rw [mul_comm]; exact (div_eq_iff h).mp eq⟩

def flip (t : Test J) : Test J where
  toPencil := t.toPencil.flip
  read p := t.read (-p)
  read_ne p := t.read_ne _
  agree p := t.eval _ _ (by rw [map_neg, pr_up]; rfl)

@[simp] lemma flip_label (t : Test J) : t.flip.label = -t.label := rfl
@[simp] lemma flip_read (t : Test J) (p : Grid J.d) :
    t.flip.read p = t.read (-p) := rfl

/-- Multiply the numerator by a nonzero field scalar. -/
def scale (t : Test J) (a : J.K) (h : a ≠ 0) : Test J where
  label := t.label
  den := t.den
  num x := J.incl a * t.num x
  den_sec := t.den_sec
  num_sec := t.num_sec.const_mul _
  cover x := (t.cover x).imp_right (mul_ne_zero ((map_ne_zero _).mpr h))
  read p := a * t.read p
  read_ne p := mul_ne_zero h (t.read_ne p)
  agree p := by
    rw [Pencil.val, map_mul, ← t.agree, Pencil.val, ← mul_div_assoc]

/-- Cheap test on the master grid, in both directions. The
unnormalized bound is ample on the log scale (job index reads
the exponent of the level). -/
def Blue (t : Test J) : Prop :=
  ∀ p, E.TwoWay ((J.k : ℝ)^100) (J.incl (t.read p))

theorem Blue.flip {t : Test J} (h : Blue t) : Blue t.flip := fun _ => h _

end Test

end OAI.NumberTheory.RankCircuits.Spectral
