module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PMSkiff
public import OAI.NumberTheory.Langlands.PMRotor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Filing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-!
# Plucking the port shots

In particular, source pulse through the composite projection yields the
distinguished plucked shot (`toPair` of the pulse). Use on short skiffs.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D] {c : Challenge M d}

namespace KSkiff

section

variable (s : KSkiff c)

abbrev Column := ∀ i, (M.bench i).Arr (tUnit _) (s.hull i).obj

variable (a : s.Column)

def pluck (j) : Shot M (s.crate (c.men j)) :=
  fun i _ => (s.adder i).draw _ (a i) j

def legs (j) : Shot M (s.crate (c.port j)) :=
  -s.pluck a (Sum.inr j)

lemma legs_supported {i r} (h : (M.bench i).s.Supports r (a i)) (j μ l m) :
    (M.bench i).s.Supports r ((s.legs a j i μ).at l m).arr :=
  ((s.adder i).supports_draw (s.load i) _ h (Sum.inr j) _ _).neg

lemma legs_legal {i} (oa : (s.paper.ink i).ok (a i))
    {H} {e : (M.bench i).Eye H} (deep : (s.paper.ink i).Deep e)
    (h : (e.map (a i)).range ≤ (s.adder i).keel e (s.load i)) (j μ l m) :
    (s.paper.ink i).Legal ((s.legs a j i μ).at l m) :=
  ((s.adder i).legal_draw e _ _ deep oa h (Sum.inr j) _ _).neg

end

variable (c) (o : Office M D) {p : Paper M.R} (v : p.Storage)
variable (b : TestCase M D) (r : Region M) (n : ℕ)

local notation "S" => short c o v b r n

abbrev Aligned (b : TestCase M D) (d : Term I D) (i : I) :=
  deg (b.caster.text i) + deg (d.text i) = deg (together b.caster.text d.text i)

abbrev brace (i) (h : Aligned b d i) :
    IsoA ((S).head i).wire ((p.coat i).B.v (deg (together b.caster.text d.text i))) :=
  (v i).uncap _ _ h

open Classical in
def dropRose (i) : Mor ((S).hull i).obj ((p.coat i).B.v (deg (together b.caster.text d.text i))) :=
  if h : Aligned b d i then (S).pr i ≫ₐ (brace c o v b r n i h).hom else 0

variable (a : (short c o v b r n).Column)
variable (w : Pulse M (together b.caster.text d.text))
variable (i : I)

private lemma pluck_captain (μ) (h : Aligned b d i)
    (hw : w i μ = a i ≫ₐ (M.bench i).F.map (dropRose c o v b r n i) ≫ₐ
      (M.bench i).F.map ((p.coat i).bleeder _)) :
    (toPair w).val i μ = ((S).pluck a c.captain).val i μ := by
  funext m j
  rcases m with ⟨⟩
  rcases j with ⟨⟨⟩,⟨⟩⟩
  unfold MX.val toPair
  rw [dite_eq_left (h.symm.trans (sub_zero _).symm)]
  symm
  refine (v i).uncap_pluck _ _ (a i ≫ₐ (M.bench i).F.map ((S).pr i)) (w i μ) h ?_
  rw [hw, dropRose, dite_eq_left h, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]

omit [AddCommGroup D] in
lemma sum_crewIndex {A : Type*} [AddCommMonoid A] (f : c.crewIndex → A) :
    ∑ j, f j = f c.captain + ∑ j, f (Sum.inr j) :=
  (Fintype.sum_sum_type (α₁ := Unit) (α₂ := c.src) f).trans
    (congrArg (· + _) (Fintype.sum_unique _))

lemma dispatch
    (ha : ((o.lamp i).eye.map (a i)).range ≤ (S).hold i)
    (h : Aligned b d i)
    (hw : w i (o.mask i) = a i ≫ₐ (M.bench i).F.map (dropRose c o v b r n i) ≫ₐ
      (M.bench i).F.map ((p.coat i).bleeder _)) :
    (∀ j, (o.map ((S).legs a j) i).range ≤ (S).limit i (c.port j) false) ∧
    ∀ k, (o.map (c.residual b.caster w ((S).legs a) k) i).range ≤ (S).limit i (c.dest k) true := by
  obtain ⟨src, dst⟩ := (v i).clears_draw _ _ _ _ _ _ _ ha
  constructor
  · intro j
    change (((o.lamp i).eye.map (-((S).pluck a (Sum.inr j)).val i (o.mask i)).eval)).range ≤ _
    rw [Mat.eval_neg, Bench.Eye.map_neg, Mor.range_neg]
    exact src (Sum.inr j)
  · intro k
    have out :
        (c.residual b.caster w ((S).legs a) k).val i (o.mask i) =
          ∑ j, (((S).pluck a j).val i (o.mask i)).seq ((S).mat i k j) := by
      simp only [Challenge.residual, legs, MX.neg_seq, Finset.sum_neg_distrib, sub_neg_eq_add,
        MX.add_val, MX.seq_val, MX.sum_val]
      rw [pluck_captain c o v b r n a w i _ h hw, sum_crewIndex c]
      rfl
    change ((o.lamp i).eye.map ((c.residual _ _ _ k).val i (o.mask i)).eval).range ≤ _
    rw [out]
    exact dst k

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
