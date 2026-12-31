module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Rank-one spectators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open CategoryTheory.Langlands
open Depths Mirror Filter
open scoped Ac Topology

section
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]

lemma top_tensor_D (X Y : C) (t : ℝ) :
    (⊤ : Sb X).tensor (D t Y) = D t _ := by
  rw [← TauDepth.tau_range, ← TauDepth.tau_range, ProfileTensor.tau_tensor]
  rw [Mor.range_tensor, Mor.range_aid]

lemma D_tensor_top (X Y : C) (t : ℝ) :
    (D t X).tensor (⊤ : Sb Y) = D t _ := by
  rw [← Sb.braid_push_tensor, top_tensor_D, push_D t (tBraid Y X).hom_epic]

lemma D_tensor_D (X Y : C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (D s X).tensor (D t Y) = D (s + t) _ := by
  rw [← TauDepth.tau_range (s+t), tau_add hs ht, Mor.range_seq,
    TauDepth.tau_range, ← D_tensor_top, ProfileTensor.tau_tensor,
    Sb.push_tensor, Mor.push_top, TauDepth.tau_range, Mor.aid_push]

end

section
variable {g : Gear} {X : g.N} (A B : g.c.Cut X) (Y : g.N)

lemma gap_wr : gap (g.c.wr A Y) (g.c.wr B Y) = gap A B * g.c.rank Y := by
  have : ∀ A : g.c.Cut X, rk (g.c.wr A Y) = rk A * g.c.rank Y :=
    fun A => g.c.size_wr A Y
  rw [gap, ← Palet.wr_inf, this, this, ← sub_mul]
  rfl

lemma wr_D (X : g.N) (d : ℝ) :
    g.c.wr (D d _ : g.c.Cut X) Y = D d _ := by
  rw [g.g.wr_eq, Gadget.rect, Gadget.rectangle, D_tensor_top]
  exact push_D _ (g.g.ev.mul X Y).hom_epic

lemma len_wr : len _ (g.c.wr A Y).quot = len _ A.quot * g.c.rank Y := by
  rw [← cost_quot, ← cost_quot, ← g.c.wr_top, gap_wr]

lemma flat_wr (h : (len _).Flat g.c.W A.quot) : (len _).Flat g.c.W (g.c.wr A Y).quot := by
  obtain ⟨r,hr⟩ := h.linear
  refine ⟨(g.g.killed _).quot _, r * g.c.rank Y, fun t => ?_⟩
  rw [← cost_depth, ← wr_D, ← g.c.wr_sup, ← g.c.wr_top, gap_wr,
    cost_depth, hr, mul_assoc]

end

lemma Stall.bill_wr {g : Gear} {X : g.N} {S : Type*}
    (p : Stall g S X) (a : S → ℝ) (x) (Y : g.N) :
    (p.wr Y).bill a x = g.c.wr (p.bill a x) Y := by
  unfold bill slice
  rw [Palet.wr_sup, wr_D]
  rfl

variable {I : Type} {U : UFrame I} {g : I → Gear} {B X : ∀ i, (g i).N}

def Plate.wr (E : Plate g B) (X : ∀ i, (g i).N) : Plate g (fun i => B i ⊗ₒ X i) :=
  fun i => (g i).c.wr (E i) (X i)

namespace Crate

variable {S : Type*} {p : Crate U g S B}
variable {a : S → ℝ} {E F : Plate g B}
variable (hx : ∀ᶠ i in U.f, (g i).c.rank (X i) = 1)
include hx

lemma Pays.wr (e : p.Pays a E) : (p.wr X).Pays a (E.wr X) := by
  intro n ε he
  filter_upwards [e n ε he,hx] with i hi hix
  intro x hx
  change gap ((g i).c.wr _ _) (((p.stall i).wr (X i)).bill a x) ≤ _
  erw [Stall.bill_wr, gap_wr, show (g i).c.rank (X i) = 1 from hix, mul_one]
  exact hi x hx

lemma Healthy.wr (hp : p.Healthy) : (p.wr X).Healthy where
  ci := hp.ci
  ordered := hp.ordered
  mass := hp.mass
  bound n := by
    obtain ⟨C,h⟩ := hp.bound n
    refine ⟨C,?_⟩
    filter_upwards [h,hx] with i hi hix x he
    refine ⟨flat_wr _ _ (hi x he).1,?_⟩
    change len _ ((g i).c.wr _ _).quot ≤ _
    rw [len_wr, show (g i).c.rank (X i) = 1 from hix, mul_one]
    exact (hi x he).2
  solvent t ht := by
    obtain ⟨E,hE,C,h⟩ := hp.solvent t ht
    refine ⟨E.wr X,hE.wr hx,C,?_⟩
    filter_upwards [h,hx] with i hi hix
    rw [← (g i).c.wr_top, Plate.wr, gap_wr, show (g i).c.rank (X i) = 1 from hix, mul_one]
    exact hi

lemma Below.wr (h : p.Below E F) : (p.wr X).Below (E.wr X) (F.wr X) := by
  unfold Below Limit at *
  refine h.congr' ?_
  filter_upwards [hx] with i hi
  rw [Plate.wr, Plate.wr, gap_wr, show (g i).c.rank (X i) = 1 from hi, mul_one]
  rfl

lemma cost_wr : (p.wr X).cost (E.wr X) =ᶠ[U.f] p.cost E := by
  filter_upwards [hx] with i hi
  rw [cost, cost, ← (g i).c.wr_top, Plate.wr, gap_wr, show (g i).c.rank (X i) = 1 from hi, mul_one]
  rfl

omit hx in
lemma Sparse.meet_wr (l : Sparse.List p) :
    meet (p.wr X) l a = (meet p l a).wr X := by
  classical
  funext i
  change (l i).inf (fun x => ((p.stall i).wr (X i)).bill a x) =
    (g i).c.wr ((l i).inf fun x => (p.stall i).bill a x) (X i)
  induction l i using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, Palet.wr_top]
  | insert x l _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Palet.wr_inf, ← ih]
    exact congrArg (· ⊓ _) ((p.stall i).bill_wr a x _)

lemma Full.wr (e : p.Full a E) (hp : p.Healthy) (ha : p.Room a) :
    (p.wr X).Full a (E.wr X) := by
  refine (e.pays.wr hx).full (x := p.value a) ?_ ?_
  · intro ε hε
    obtain ⟨l,v,r⟩ := hp.reaches_value ha ε hε
    refine ⟨l,v,?_⟩
    rw [Sparse.meet_wr l]
    filter_upwards [r,cost_wr (p:=p) (E:=Sparse.meet p l a) hx] with i hi eq
    exact hi.trans_eq eq.symm
  · intro ε hε
    have t : Tendsto ((p.wr X).cost (E.wr X)) U.f (𝓝 (p.value a)) :=
      (e.limit hp ha).congr' (cost_wr hx).symm
    exact t.eventually (ge_mem_nhds (by linarith))

lemma Healthy.value_wr (hp : p.Healthy) (ha : p.Room a) :
    (p.wr X).value a = p.value a := by
  obtain ⟨E,e,_⟩ := hp.exists_full ha
  exact tendsto_nhds_unique ((e.wr hx hp ha).limit (hp.wr hx) ha)
    ((e.limit hp ha).congr' (cost_wr hx).symm)

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
