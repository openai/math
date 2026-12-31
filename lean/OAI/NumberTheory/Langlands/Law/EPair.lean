module
import OAI.NumberTheory.Langlands.BiproDefs

public import OAI.NumberTheory.Langlands.ETFun
public import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Pair ranks transport along eventual exact tensor functors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : Ac.{0}} {ι : Type}

def Fmt.evaluated (p : Fmt C ι) (f : EAF l C D) (i : I) : Fmt D ι :=
  ⟨_,_,fun a => f.map (p.arr a) i⟩

private theorem map_sum (f : EAF l C D) {X Y} (g : ι → Mor X Y) (s : Finset ι) :
    ∀ᶠ i in l, f.map (∑ a ∈ s, g a) i = ∑ a ∈ s, f.map (g a) i := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [f.map_add (0 : Mor X Y) 0] with i hi
    simpa using hi.symm
  | @insert a s ha ih =>
    filter_upwards [ih, f.map_add (g a) (∑ a ∈ s, g a)] with i hi hp
    rw [Finset.sum_insert ha, hp, hi, Finset.sum_insert ha]

variable [Abel C] [Measured C] [Abel D] [Measured D]

theorem e_rk (f : EAF l C D) (h : f.Exact)
    (hlen : ∀ X, ∀ᶠ i in l, len D (f X i) = len C X) {X Y} (g : Mor X Y) :
    ∀ᶠ i in l, (len D).rk (f.map g i) = (len C).rk g := by
  filter_upwards [f.map_seq g.factor g.range.incl, h g.short_factor, h g.range.short,
    hlen g.range.obj] with i hi he hm hr
  rw [g.factor_incl] at hi
  rw [hi, (len D).rk_epic_seq he.epic, (len D).rk_monic hm.monic, hr]
  rfl

theorem e_pair [Fintype ι] [Tensor C] [Tensor D] (f : ETFun l C D) (h : f.Exact)
    (hlen : ∀ X, ∀ᶠ i in l, len D (f X i) = len C X) (p q : Fmt C ι) :
    ∀ᶠ i in l, (len D).rk (Fmt.pair (tensorBi D)
        (p.evaluated f.toEAF i) (q.evaluated f.toEAF i)) =
      (len C).rk (Fmt.pair (tensorBi C) p q) := by
  filter_upwards [e_rk f.toEAF h hlen (Fmt.pair (tensorBi C) p q),
    map_sum f.toEAF (fun a => p.arr a ⊗ₐ q.arr a) Finset.univ,
    f.iso_mul p.src q.src, f.iso_mul p.tgt q.tgt,
    eventually_all.mpr (fun a => f.mul_nat (p.arr a) (q.arr a))] with i hi hsum hs ht he
  rw [← hi]
  apply (len D).respectsSplit.sq hs.iso ht.iso
  change (∑ a, _) ≫ₐ f.mul _ _ i = f.mul _ _ i ≫ₐ f.map (∑ a, p.arr a ⊗ₐ q.arr a) i
  erw [hsum, Mor.seq_sum, Mor.sum_seq]
  exact Finset.sum_congr rfl (fun a _ => he a)

end OAI.NumberTheory.Langlands.Law
