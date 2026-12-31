module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Comparing annual eyes which differ only in their dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open scoped Ac

namespace Lamp
variable {B : Bench}

structure Dial (q : Lamp B) where
  τ : AT (AF.id q.C) (AF.id q.C)
  factor : ℝ
  pos : 0 < factor

abbrev Dial.reset {q : Lamp B} (d : Dial q) : Lamp B :=
  { q with τ := d.τ, factor := d.factor, pos := d.pos }

structure Dial.Snug {q : Lamp B} (d : Dial q) (r K : ℝ) : Prop where
  bound (X : q.C) : q.ν X ≤ K * d.reset.ν X
  clear (X : q.C) : d.reset.film.Clear X → q.film.Clear X ∧ q.ν X = r * d.reset.ν X

structure Prefix (p q : Lamp B) (r K : ℝ) where
  dial : Dial q
  eq : p = dial.reset
  snug : dial.Snug r K

/-- Transport of a wire cut across a change of dial. -/
def Dial.copy {p q : Lamp B} {d : Dial q} (e : p = d.reset)
    {X : B.N} (A : p.Cut X) : q.Cut X :=
  show d.reset.Cut X from e ▸ A

def Dial.inc {p q : Lamp B} {d : Dial q} (e : p = d.reset) : AF p.C q.C := by
  subst p; exact AF.id _

def Dial.π {p q : Lamp B} {d : Dial q} (e : p = d.reset) (X : B.N) :
    Mor (q.eval X) (d.inc e (p.eval X)) := by
  subst p; exact aid _

end Lamp

variable {I : Type} {M : Machine I}
namespace Plate

private def plateOfYear (i : I) (w : Lamp (M.bench i)) (P : ∀ A, w.Cut (M.V i A))
    {p} (r : Receipts M p) : w.Cut (M.value p i) :=
  Finset.univ.sup fun j =>
    let a := (p i).term j
    let s := r i j
    let T := ((w.eye.map (s.map (word a))).push (P s.root))
    (w.eval.map (M.into i (p i) j)).push
      ((w.eval.map (M.orient i a)).push (w.wr T a.aux))

private lemma dial_year {i : I} {p q : Lamp (M.bench i)}
    (P : ∀ A, p.Cut (M.V i A)) (Q : ∀ A, q.Cut (M.V i A))
    {d : q.Dial} (e : p = d.reset)
    (h : ∀ A, d.copy e (P A) = Q A) {a} (r : Receipts M a) :
    ((d.π e _).pull ((d.inc e).sub (plateOfYear i _ P r))) = plateOfYear i _ Q r := by
  subst p
  have : P = Q := funext h
  subst Q
  let Z := plateOfYear i q P r
  change (aid _).pull Z.incl.range = Z
  rw [Sb.range_incl, Mor.aid_pull]

lemma dial_claim {p q : Lamps M} (P : Plate p) (Q : Plate q) {i : I}
    {d : (q i).Dial} (e : p i = d.reset)
    (h : ∀ A, d.copy e (P.cut i A) = Q.cut i A) {a} (r : Receipts M a) :
    (d.π e _).pull ((d.inc e).sub (P.claim r i)) = Q.claim r i :=
  dial_year _ _ e h r

end Plate

namespace Lamp.Prefix
variable {B : Bench} {p q : Lamp B} {r K : ℝ} (x : Prefix p q r K)
abbrev inc := x.dial.inc x.eq
abbrev π := x.dial.π x.eq

lemma natural {X Y} (f : B.Arr X Y) :
    x.π X ≫ₐ x.inc.map (p.eye.map f) = q.eye.map f ≫ₐ x.π Y := by
  obtain ⟨d,rfl,h⟩ := x
  change aid _ ≫ₐ q.eye.map f = q.eye.map f ≫ₐ aid _
  rw [Mor.aid_seq, Mor.seq_aid]

lemma exact : x.inc.Exact := by
  obtain ⟨d,rfl,h⟩ := x
  intro _ _ _ _ _ t; exact t

lemma epic (X) : (x.π X).Epic := by
  obtain ⟨d,rfl,h⟩ := x
  exact (Mor.IsIso.aid _).epic

lemma bound (X) : q.ν (x.inc X) ≤ K * p.ν X := by
  obtain ⟨d,rfl,h⟩ := x
  exact h.bound _

lemma clear (X) : p.film.Clear X → q.film.Clear (x.inc X) ∧ q.ν (x.inc X) = r * p.ν X := by
  obtain ⟨d,rfl,h⟩ := x
  exact h.clear _

end Lamp.Prefix

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
