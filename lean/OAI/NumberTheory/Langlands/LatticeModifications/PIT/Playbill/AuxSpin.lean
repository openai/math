module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.AuxPair
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# One-sided factorization transports to all annual packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT.Playbill

open Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}


/- Pure shank x,y with annual factorization on each diagonal give annual factorization on
the evaluation packet. Direct reproving a short diagonal computation to keep imports low. -/

section scalar

variable {A : Bench} {p : Lamp A} {X : A.N}

private abbrev paired (p : Lamp A) (f g : A.Arr X X) : Prop :=
  p.eye.map g ≫ₐ p.eye.map f = p.τ.app _

private theorem paired.right {f g : A.Arr X X} (h : paired p f g)
    (v : p.Good) (Y : A.N) : paired p (A.A.wr f Y) (A.A.wr g Y) := by
  unfold paired
  rw [Bench.Eye.map_wr, Bench.Eye.map_wr, ← Active.wr_seq, h]
  exact (v.wr _ _).symm

private theorem paired.left {f g : A.Arr X X} (h : paired p f g)
    (v : p.Good) (Y : A.N) : paired p (A.A.wl Y f) (A.A.wl Y g) := by
  unfold paired
  rw [Bench.Eye.map_wl, Bench.Eye.map_wl, ← Active.wl_seq, h, Active.wl]
  have nat (x y : p.C) (f : Mor x y) : p.τ.app _ ≫ₐ f = f ≫ₐ p.τ.app _ :=
    (p.τ.natural f).symm
  erw [← v.wr X Y, nat, ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv,
    AF.map_aid, Mor.aid_seq]
  rfl

end scalar

section shank
variable {i : I} {q : Pkt (M.N i) Grade}
  {x y : Mat (M.R i) (M.bench i).A q q}
  {d e : ∀ j, (M.bench i).Arr (q.term j).aux (q.term j).aux}

private theorem row (h : x.Shank d) (j : q.idx) :
    (M.bench i).F.map (M.into i q j) ≫ₐ M.fire i x =
      (M.bench i).A.wr (d j) _ ≫ₐ (M.bench i).F.map (M.into i q j) := by
  simp only [Machine.fire, Mor.seq_sum]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [← Mor.seq_assoc, ← AF.map_seq,
          show M.into i q j ≫ₐ M.off i q j = aid _ from bipro.incl_proj ..,
          AF.map_aid, Mor.aid_seq, h.diag, Ent.ofEq, Ent.eval,
          Car.act_regrade, Car.act_pure]
    · intro k _ n
      rw [h.off j k n.symm]
      simp
  · intro k _ n
    apply Finset.sum_eq_zero
    intro _ _
    rw [← Mor.seq_assoc, ← AF.map_seq,
        show M.into i q j ≫ₐ M.off i q k = 0 from bipro.incl_proj_ne _ n.symm,
        AF.map_zero, Mor.zero_seq]


private theorem fan {p : Lamp (M.bench i)} (v : p.Good)
    (h : x.Shank d) (k : y.Shank e)
    (l : ∀ j, paired p (d j) (e j)) :
    paired p (M.fire i x) (M.fire i y) := by
  apply (p.eval.mapBipro (biproData (fun j => M.base i (q.term j)))).ext_out
  intro j
  let f := (M.bench i).F.map (M.into i q j)
  change p.eye.map f ≫ₐ _ = p.eye.map f ≫ₐ _
  unfold f
  rw [← Mor.seq_assoc, ← Bench.Eye.map_seq, row k, Bench.Eye.map_seq,
    Mor.seq_assoc, ← Bench.Eye.map_seq, row h, Bench.Eye.map_seq,
    ← Mor.seq_assoc, (l j).right v]
  exact (p.τ.natural (p.eye.map f)).symm

end shank


variable {x : B.seeds.Obj}

private theorem diag (a : B.Auxiliary x) (i : I) (k : M.Mask i) :
    ((B.grove.mx _ a.edge).val i k).Shank (fun _ => a.f i) where
  diag _ := rfl
  off j l h := False.elim (h (by cases j; cases l; rfl))

theorem Auxiliary.Partners.viewer {v : Viewer M} {a b : B.Auxiliary x}
    (h : a.Partners v b) (l : ∀ᶠ i in B.edict.st.U.f, (v.lamp i).Good)
    (p : B.edict.Packet) :
    ∀ᶠ i in B.edict.st.U.f,
      v.map (B.edgeMX b.edge p) i ≫ₐ v.map (B.edgeMX a.edge p) i = (v.lamp i).τ.app _ := by
  filter_upwards [l,h] with i lamp factor
  let q := B.stamp.batch i
  let r := p.val.box i
  have z : paired _ (a.f i) (b.f i) := factor
  exact fan (M := M) (i := i) lamp
    (((diag a i (v.mask i)).wl q).wr r)
    (((diag b i (v.mask i)).wl q).wr r)
    (fun _ => (z.left lamp _).right lamp _)

end PIT.Playbill
end OAI.NumberTheory.Langlands.LatticeModifications
