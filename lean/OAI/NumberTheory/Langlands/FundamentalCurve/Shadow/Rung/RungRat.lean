module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungHeight
public import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Wire lifts of rational arrows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

theorem rat_lift (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (s L).rat (L.liftArrow f) ↔ (L.wire X).Rat (L.wire Y) f :=
  L.wireRat_liftArrow f

theorem rank_lift (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (s L).rank (L.liftArrow f) = (len _).rk f :=
  L.liftArrow_rank _

theorem clear_id (X : B.R.NG) : (s L).Clear (aid X) :=
  (clear_iff ..).mpr (B.R.ofNG X).integral_aid

theorem clear_zero : (s L).Clear (0 : Mor X Y) :=
  (clear_iff ..).mpr (Bundle.integral_zero ..)

variable {L}
theorem rat_neg (hf : (s L).rat f) : (s L).rat (-f) := by
  obtain ⟨g,h,rfl⟩ := hf
  rw [← L.liftArrow_neg,rat_lift]
  exact h.neg

theorem rat_add {g : Mor X Y} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).rat (f+g) := by
  obtain ⟨u,h,rfl⟩ := hf
  obtain ⟨v,k,rfl⟩ := hg
  rw [← L.liftArrow_add,rat_lift]
  exact h.add k

theorem rat_seq {g : Mor Y Z} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).rat (f ≫ₐ g) := by
  obtain ⟨u,h,rfl⟩ := hf
  obtain ⟨v,k,rfl⟩ := hg
  rw [← L.liftArrow_seq,rat_lift]
  exact h.seq k

variable {V : B.R.NG}

theorem rat_tensor {g : Mor Z V} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).rat (f ⊗ₐ g) := by
  obtain ⟨u,h,rfl⟩ := hf
  obtain ⟨v,k,rfl⟩ := hg
  rw [← L.liftArrow_tensor,rat_lift,Tower.Level.wireTensor]
  exact ((L.wire _).rat_map _ (L.wireMul X Z).inv).seq
    ((h.tensor k).seq (Bundle.rat_map _ _ (L.wireMul Y V).hom))

theorem rat_wr' (hf : (s L).rat f) (Z : B.R.NG) :
    (s L).rat (f ▷ₐ Z) :=
  rat_tensor hf (clear_id L Z).rat


theorem iso_src (L : T.Level) (e : IsoA X Y) : (s L).rank e.hom = room L X := by
  rw [rank,space]
  exact (len _).rk_monic (B.R.ng.iso e).hom_monic

theorem iso_tgt (L : T.Level) (e : IsoA X Y) : (s L).rank e.hom = room L Y := by
  rw [rank,space]
  exact (len _).rk_epic (B.R.ng.iso e).hom_epic

theorem wire_space (L : T.Level) (X : B.R.NG) :
    (L.wire X).rank = room L X := by rw [space,L.wire_rank]

theorem lifts_iso {e : IsoA X Y} (h : (s L).rat e.hom) :
    ∃ i : IsoA (L.wire X).gen (L.wire Y).gen,
      (L.wire X).Rat (L.wire Y) i.hom ∧
      L.liftArrow i.hom = e.hom ∧ L.liftArrow i.inv = e.inv := by
  obtain ⟨u,k,m⟩ := h
  have a : u.Monic := by
    rw [(len_faithful _).monic_iff,← rank_lift,m,iso_src,← wire_space]
    rfl
  have b : u.Epic := by
    rw [(len_faithful _).epic_iff,← rank_lift,m,iso_tgt,← wire_space]
    rfl
  let i := (a.isIso b).iso
  refine ⟨i,k,m,?_⟩
  change L.liftArrow i.hom = _ at m
  rw [← e.inv_hom_seq (L.liftArrow i.inv),← m,← L.liftArrow_seq,i.hom_inv,
      L.liftArrow_aid,Mor.seq_aid]


theorem rat_inv {e : IsoA X Y} (h : (s L).rat e.hom) : (s L).rat e.inv := by
  obtain ⟨i,k,-,m⟩ := lifts_iso h
  exact ⟨i.inv,k.inv,m⟩

theorem full (h : (s L).rank f = room L X) (k : (s L).rank f = room L Y) :
    ∃ i : IsoA X Y, i.hom = f := by
  have a := (len_faithful _).monic_iff (f := B.R.ng.map f) |>.mpr
    (h.trans (space L X))
  have b := (len_faithful _).epic_iff (f := B.R.ng.map f) |>.mpr
    (k.trans (space L Y))
  let i := (a.isIso b).iso
  exact ⟨⟨f,i.inv,i.hom_inv,i.inv_hom⟩,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
