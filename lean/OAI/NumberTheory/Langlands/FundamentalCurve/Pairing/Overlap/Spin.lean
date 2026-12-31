module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Dyads
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Dyadic rational rotations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}

/-- One rotation step. -/
structure Spin (X : W.C) extends IsoA X X where
  rat : W.score.rat hom

namespace Spin

variable {X : W.C}
@[ext] lemma ext {s t : Spin X} (h : s.hom = t.hom) : s = t := by
  rcases s with ⟨s,_⟩; rcases t with ⟨t,_⟩
  have : s = t := IsoA.ext h
  subst t; rfl

variable [W.Laws]

def trivial (X : W.C) : Spin X := ⟨.refl _,(W.clear_aid X).rat⟩

def trans (s t : Spin X) : Spin X :=
  ⟨s.toIsoA.trans t.toIsoA,W.seq.rat s.rat t.rat⟩

def rev (s : Spin X) : Spin X :=
  ⟨s.toIsoA.symm,(W.inverse _).rat s.rat⟩

lemma trans_rev (s : Spin X) : s.trans s.rev = trivial _ := ext s.hom_inv
lemma rev_trans (s : Spin X) : s.rev.trans s = trivial _ := ext s.inv_hom

end Spin

variable {C : Ac} {U V : C}

lemma seq_two {s₁ s₂ : Mor U U} {t₁ t₂ : Mor V V} {i : Mor U V}
    (hs : s₁ ≫ₐ i = i ≫ₐ t₁) (ht : s₂ ≫ₐ i = i ≫ₐ t₂) :
    (s₁ ≫ₐ s₂) ≫ₐ i = i ≫ₐ (t₁ ≫ₐ t₂) := by
  rw [Mor.seq_assoc, ht, ← Mor.seq_assoc, hs, Mor.seq_assoc]

lemma twice_arrow (s : IsoA U U) (t : IsoA V V) {i : Mor U V}
    (h : s.hom ≫ₐ i = i ≫ₐ t.hom) (n) :
    (twice s n).hom ≫ₐ i = i ≫ₐ (twice t n).hom := by
  induction n with
  | zero => exact h
  | succ n ih => exact seq_two ih ih

lemma rat_twice [W.Laws] {X : W.C} {x : IsoA X X} (hx : W.score.rat x.hom) (n) :
    W.score.rat (twice x n).hom := by
  induction n with
  | zero => exact hx
  | succ n ih => exact W.seq.rat ih ih

namespace Dyad

variable [W.Laws] {X Y : W.C}

def s (a : Dyad X) (n : ℕ) : Spin X := ⟨twice a.x n,rat_twice a.rx n⟩
def t (a : Dyad X) (n : ℕ) : Spin X := ⟨twice a.y n,rat_twice a.ry n⟩
def u (a : Dyad X) (n : ℕ) : Spin X := (a.s n).trans (a.t n)

lemma t_succ (a : Dyad X) (n) : a.t (n+1) = (a.t n).trans (a.t n) := rfl

lemma swap (a : Dyad X) (n) :
    (a.s n).hom ≫ₐ (a.t n).hom = (a.t n).hom ≫ₐ (a.s n).hom :=
  (twice_arrow a.y a.y (twice_arrow a.x a.x a.comm n).symm n).symm

lemma u' (a : Dyad X) (n) : a.u n = (a.t n).trans (a.s n) := Spin.ext (a.swap n)

namespace Arrow

variable {a : Dyad X} {b : Dyad Y} {i : Mor X Y} (h : a.Arrow b i)
include h

lemma s (n) : (a.s n).hom ≫ₐ i = i ≫ₐ (b.s n).hom := twice_arrow _ _ h.x n
lemma t (n) : (a.t n).hom ≫ₐ i = i ≫ₐ (b.t n).hom := twice_arrow _ _ h.y n
lemma u (n) : (a.u n).hom ≫ₐ i = i ≫ₐ (b.u n).hom := seq_two (h.s n) (h.t n)

end Arrow
end Dyad
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
