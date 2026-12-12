module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SharedLabels
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.TensorCost
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight

/-!
# Coupling certificate for cold mask identification

We need to compare a signed template product and a mask. Here
we give a format for the comparison data at finite level:

* both can be made from a common source (at no cost);
* this includes making the first *with* an extra scalar resource;
* source and scalar are rational and normalized.

This permits computing a finite price (via convexity), and then
checking equality in the cold lattice. Coupons as in
OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint; here a **common source** to accommodate extra
taps. Uses and adapts `Schanuel.GHZ`, especially `Schanuel.GHZ.Frequency`. See sources also
for credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence.Schanuel GHZ Presentation PhaseCost
open Tensor Tensor.Flat
open scoped Kronecker Classical

namespace Schanuel.GHZ.Tile.Made
variable {X Y : Type} {p q r : Tile X} {u v : Tile Y}

lemma refl (p : Tile X) : p.Made p := by
  exact Prints.made (Prints.of id rfl (fun _ _ _ h => h) (fun _ _ => rfl))

lemma trans (h : p.Made q) (k : q.Made r) : p.Made r := by
  obtain ⟨a,A,j,e⟩ := h
  obtain ⟨b,B,l,d⟩ := k
  exact ⟨a.trans b, B*A, (TensorBound.tp_mul l j).mono (zero_add _).le, by
    rw [← Matrix.mul_assoc, d, e]⟩

lemma rows (h : p.Made q) (e : Y ≃ X) : (p.rows e).Made (q.rows e) := by
  obtain ⟨a,A,j,d⟩ := h
  exact ⟨a,A,j,Matrix.ext fun y z => Matrix.ext_iff.mpr d (e y) z⟩

lemma prod (h : p.Made q) (k : u.Made v) : (p.prod u).Made (q.prod v) := by
  obtain ⟨a,A,j,e⟩ := h
  obtain ⟨b,B,l,d⟩ := k
  refine ⟨congrArg₂ _ a b, A ⊗ₖ B, ?_, ?_⟩
  · simp only [Tile.prod, Gen.prod, PortLayout.prod_bank]
    exact (ThermalPrice.tp_kron j l).mono (zero_add _).le
  · simp only [Tile.prod, Gen.prod]
    rw [← Matrix.mul_kronecker_mul, e, d]

lemma beside (h : p.Made q) {u v : Tile Unit} (k : u.Made v) :
    (p.beside u).Made (q.beside v) :=
  (h.prod k).rows _

lemma unzip (p : Tile X) (q : Tile Y) (u v : Tile Unit) :
    ((p.prod q).beside (u.beside v)).Made ((p.beside u).prod (q.beside v)) := by
  apply Prints.made
  let e := Equiv.prodProdProdComm p.gen.portLayout.port u.gen.portLayout.port
    q.gen.portLayout.port v.gen.portLayout.port
  apply Prints.of e (add_add_add_comm ..)
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  · intro x f
    unfold PhaseCost.read
    exact Fintype.sum_equiv e _ _ fun _ => congrArg₂ _ (mul_mul_mul_comm ..) rfl

lemma income_le [Fintype X] [Nonempty X] (h : p.Made q)
    {z : Profile} (hz : z.Tight) (s : Side) :
    income z s p ≤ income z s q := by
  obtain ⟨a,A,j,d⟩ := h
  refine le_of_tendsto_of_tendsto' (tendsto_net hz ..) (tendsto_net hz ..)
    (fun t => add_le_add (sub_le_sub ?_ le_rfl) a.le)
  apply Real.log_le_log (zero_lt_one.trans_le (z.one_le _ p.gen.vec_ne))
  rw [← d]
  have k := PeriodRelations.Score.rate_mat z (.zero _) (.zero _) (u := 0)
    (L := Layout.atom (s.hub t) X) (M := q.gen.portLayout.bank) (N := p.gen.portLayout.bank)
    q.gen.mat A (by intros; simp)
  simp only [PeriodRelations.Score.rate_plain] at k
  exact k.trans (mul_le_of_le_one_right (z.nonneg ..)
    ((hz.good.tp j).trans_eq (Real.rpow_zero _)))

end Schanuel.GHZ.Tile.Made

namespace PeriodBounds.FlagTests
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A rational tile hitting exact cold normalization with taps in a palette. -/
structure Spot (z : Profile) (d : Finset ℝ) (p : Tile X) : Prop where
  field : InMat ⊥ p.gen.mat
  sites : p.gen.portLayout.sites ⊆ insert 0 d
  zero : ∀ s, income z s p = 0

def Couples (z : Profile) (d : Finset ℝ) (p q : Tile X) : Prop :=
  ∃ (w : Tile Unit) (r : Tile X), Spot z d w ∧ Spot z d r ∧
    (p.beside w).Made r ∧ q.Made r

variable {z : Profile} {d : Finset ℝ}
variable {p q : Tile X} {u v : Tile Y}

lemma Couples.more (h : Couples z d p q) {r : Tile X} (k : r.Made q) :
    Couples z d p r := by
  obtain ⟨w,b,j,l,m,n⟩ := h
  exact ⟨w,b,j,l,m,k.trans n⟩

lemma Couples.adjust (h : Couples z d p q) {r : Tile X} (k : r.Made p) :
    Couples z d r q := by
  obtain ⟨w,b,j,l,m,n⟩ := h
  exact ⟨w,b,j,l,(k.beside (.refl w)).trans m,n⟩

variable [Nonempty X] [Nonempty Y] (hz : z.Tight)
include hz

lemma Spot.rows (h : Spot z d p) (e : Y ≃ X) : Spot z d (p.rows e) :=
  ⟨h.field.submatrix _ _, h.sites, fun s => (income_rows hz s p e).trans (h.zero s)⟩

lemma Spot.prod (h : Spot z d p) (k : Spot z d u) : Spot z d (p.prod u) := by
  refine ⟨h.field.kron k.field, ?_, fun s => ?_⟩
  · change (PortLayout.prod _ _).sites ⊆ _
    rw [PortLayout.sites_prod]
    exact Finset.union_subset h.sites k.sites
  · rw [income_prod hz, h.zero, k.zero, add_zero]

lemma Spot.beside (h : Spot z d p) {w : Tile Unit} (k : Spot z d w) : Spot z d (p.beside w) :=
  (h.prod hz k).rows hz _

lemma Couples.rows (h : Couples z d p q) (e : Y ≃ X) : Couples z d (p.rows e) (q.rows e) := by
  obtain ⟨w,r,j,l,m,n⟩ := h
  exact ⟨w,r.rows e,j,l.rows hz e,m.rows e,n.rows e⟩

lemma Couples.prod (h : Couples z d p q) (k : Couples z d u v) :
    Couples z d (p.prod u) (q.prod v) := by
  obtain ⟨a,r,j,l,m,n⟩ := h
  obtain ⟨b,s,j',l',m',n'⟩ := k
  exact ⟨a.beside b, r.prod s, j.beside hz j', l.prod hz l',
    (Tile.Made.unzip ..).trans (m.prod m'), n.prod n'⟩

lemma Couples.income_nonpos (h : Couples z d p q) (s : Side) :
    income z s q ≤ 0 := by
  obtain ⟨_,_,_,l,_,n⟩ := h
  exact (n.income_le hz s).trans_eq (l.zero s)

end PeriodBounds.FlagTests
end OAI.NumberTheory.Transcendence
