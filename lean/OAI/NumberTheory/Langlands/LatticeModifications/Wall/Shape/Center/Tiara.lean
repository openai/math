module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeGala

/-!
# Tiara: orthogonal polynomials for a Quill
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}

open AG AG.Space MvPolynomial Rialto

variable (c : S.Center)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

/-- Choosing the two polynomials.

`B`: a monic horizontal lift of the graph class, with the exceptional-divisor
identity of `Writ`. It feeds into the creating polynomial and into the
charge pattern. The detecting polynomial `seer` merely integrates to
one upstairs.
-/
structure Tiara (z : c.Quill) (q : c.Ink) where
  spec : c.Spec z q
  B : Regalia S.Panel
  writ : (c.trim z).Writ c.idx B
  normal : B.normal X 0 = c.blended q
  seer : Regalia S.Panel
  star : c.Star z seer

variable {c} {z : c.Quill} {q : c.Ink}

lemma Spec.tiara [WritAPI R.k] [MassAPI R.k] [ChernAPI R.k] [CourtAPI] [FlatAPI R.k]
    (h : c.Spec z q) : Nonempty (c.Tiara z q) := by
  obtain ⟨B,w,n⟩ := h.exists_writ
  obtain ⟨s,h'⟩ := c.exists_star z
  exact ⟨⟨h,B,w,n,s,h'⟩⟩

namespace Tiara

variable (t : c.Tiara z q)

def pattern : Moment.Pattern S.Panel :=
  ⟨c.a.dim, z.gap, c.ermine, t.B⟩

def maker : Regalia S.Panel :=
  ⟨c.ermine.poly * t.B.poly⟩

lemma m : t.pattern.m = z.m := z.add_gap

lemma tile : t.pattern.m + t.pattern.b = c.tileDim := by
  rw [t.m,c.tileDim_quill z]; rfl

lemma sound : t.pattern.Sound S.dim where
  dim := by rw [t.m,c.dim_quill z]
  homogeneous_A := c.ermine_homog
  monic_A := c.ermine_monic
  homogeneous_B := t.writ.homog
  monic_B := t.writ.monic

lemma maker_homog : t.maker.Homog z.m := by
  rw [← t.m]
  exact t.sound.homogeneous_A.mul t.sound.homogeneous_B

lemma maker_monic : t.maker.Monic z.m := by
  rw [← t.m]
  unfold Regalia.Monic Regalia.normal maker
  rw [map_mul]
  change t.pattern.A.normal _ _ * t.pattern.B.normal _ _ = _
  rw [t.sound.monic_A,t.sound.monic_B,← pow_add]
  rfl

lemma braided {s : c.Pavilion} (j : c.Jamboree z s q) (eq : j.maker = t.maker) :
    j.flare.Braided t.B where
  maker := congrArg Regalia.poly eq
  graph := t.normal
  scale := one_ne_zero
  degree e he := by
    change q e = 0 ∨ ∃ k, (q e).IsHomogeneous k ∧ k + c.a.dim + ∑ i, e i = z.m
    rcases t.spec.tint e he with h | ⟨k,hk,n⟩
    · exact Or.inl h
    · refine Or.inr ⟨k,hk,?_⟩
      rw [add_comm k, add_assoc]
      exact (congrArg (c.a.dim + ·) n).trans z.add_gap

end Tiara
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
