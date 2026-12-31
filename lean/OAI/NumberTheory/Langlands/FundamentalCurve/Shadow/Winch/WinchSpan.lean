module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Splittings in strict category -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
open ArithmeticIntersections Arith Transverse
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C]


variable {A B X Y Z : R.StrictCat}

theorem mass_bip : mass (bip Y Z) = mass Y + mass Z :=
  (len R.G).bip _ _

theorem total {l : Mor Y X} {a : Mor X Y} {r : Mor Z X} {b : Mor X Z}
    (ll : l ≫ₐ a = aid _) (rr : r ≫ₐ b = aid _)
    (lr : l ≫ₐ b = 0) (rl : r ≫ₐ a = 0)
    (m : mass X = mass Y + mass Z) :
    (a ≫ₐ l) + (b ≫ₐ r) = aid _ := by
  have left : bip.desc l r ≫ₐ bip.lift a b = aid _ := by
    apply bip.ext_out <;> apply bip.ext_in <;> simp [ll,rr,lr,rl]
  have eqm : mass (bip Y Z) = mass X := mass_bip.trans m.symm
  have iso : (bip.desc l r).IsIso := by
    apply iso_of_rank eqm
    intro x
    let F := x.rep.specFun
    have k : (F.map (bip.desc l r)).Monic := by
      intro u v h
      have := congrArg (F.map (bip.lift a b)).act h
      rw [← Mor.seq_apply, ← Mor.seq_apply, ← F.map_seq,left,F.map_aid] at this
      simpa using this
    rw [(len _).rk_monic k,len_mass,eqm]
  rw [← bip.lift_desc]
  apply iso.cancel_left.mp
  rw [← Mor.seq_assoc,left,Mor.aid_seq,Mor.seq_aid]


def Span (i : Mor A X) (Y Z : R.StrictCat) : Prop :=
  ∃ (e : IsoA Y A) (a : Mor X Y) (r : Mor Z X) (b : Mor X Z),
    (e.hom ≫ₐ i) ≫ₐ a = aid Y ∧
    r ≫ₐ b = aid Z ∧
    (a ≫ₐ e.hom ≫ₐ i) + (b ≫ₐ r) = aid X

theorem span {i : Mor A X} {p : Mor X B}
    (land : ∃ a : Mor X Y, (i ≫ₐ a).IsIso)
    (launch : ∃ g : Mor Z X, (g ≫ₐ p).IsIso)
    (sq : i ≫ₐ p = 0) (m : mass X = mass Y + mass Z) :
    Span i Y Z := by
  obtain ⟨a,iso⟩ := land
  obtain ⟨g,other⟩ := launch
  let e := iso.iso.symm
  let l := e.hom ≫ₐ i
  let b := p ≫ₐ other.iso.inv
  let r := g - g ≫ₐ a ≫ₐ l
  have ll : l ≫ₐ a = aid _ := by
    exact (Mor.seq_assoc ..).trans e.hom_inv
  have lr : l ≫ₐ b = 0 := by
    unfold l b
    rw [Mor.seq_assoc, ← Mor.seq_assoc i,sq,Mor.zero_seq,Mor.seq_zero]
  have rr : r ≫ₐ b = aid _ := by
    unfold r
    rw [Mor.sub_seq,Mor.seq_assoc,Mor.seq_assoc,lr,Mor.seq_zero,Mor.seq_zero,sub_zero]
    exact (Mor.seq_assoc ..).symm.trans other.iso.hom_inv
  have rl : r ≫ₐ a = 0 := by
    unfold r
    rw [Mor.sub_seq,Mor.seq_assoc,Mor.seq_assoc,ll,Mor.seq_aid,sub_self]
  exact ⟨e,a,r,b,ll,rr,total ll rr lr rl m⟩


section

variable {U V W : R.StrictCat}
variable (e : IsoA (U ⊗ₒ V) W)

private def weave (e : IsoA (U ⊗ₒ V) W) (X : R.StrictCat) :
    IsoA ((X ⊗ₒ U) ⊗ₒ V) (X ⊗ₒ W) :=
  (tAssoc ..).trans ((IsoA.refl _).tensor e)

private theorem stitch (i : Mor A X) :
    ((i ▷ₐ U) ▷ₐ V) ≫ₐ (weave e X).hom = (weave e A).hom ≫ₐ (i ▷ₐ W) := by
  change _ ≫ₐ (tAssoc ..).hom ≫ₐ X ◁ₐ e.hom =
    ((tAssoc ..).hom ≫ₐ A ◁ₐ e.hom) ≫ₐ _
  rw [← Mor.seq_assoc,tAssoc_nat,tMap_aid,Mor.seq_assoc,Mor.seq_assoc,wr_seq_wl,wl_seq_wr]

include e
theorem on_land {i : Mor A X}
    (h : ∃ a : Mor (X ⊗ₒ U) (Y ⊗ₒ U), ((i ▷ₐ U) ≫ₐ a).IsIso) :
    ∃ a : Mor (X ⊗ₒ W) (Y ⊗ₒ W), ((i ▷ₐ W) ≫ₐ a).IsIso := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(weave e X).inv ≫ₐ (a ▷ₐ V) ≫ₐ (weave e Y).hom, ?_⟩
  refine Mor.IsIso.of_seq_right ?_ (weave e A).hom_isIso
  rw [← Mor.seq_assoc,← stitch,Mor.seq_assoc,IsoA.hom_inv_seq,
      ← Mor.seq_assoc,← wr_seq]
  exact ((tRight _).map_isIso ha).seq (weave e Y).hom_isIso

theorem on_launch {p : Mor X A}
    (h : ∃ a : Mor (Y ⊗ₒ U) (X ⊗ₒ U), (a ≫ₐ (p ▷ₐ U)).IsIso) :
    ∃ a : Mor (Y ⊗ₒ W) (X ⊗ₒ W), (a ≫ₐ (p ▷ₐ W)).IsIso := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(weave e Y).inv ≫ₐ (a ▷ₐ V) ≫ₐ (weave e X).hom, ?_⟩
  rw [Mor.seq_assoc,Mor.seq_assoc,← stitch,← Mor.seq_assoc (a ▷ₐ V),← wr_seq]
  exact (weave _ _).inv_isIso.seq (((tRight _).map_isIso ha).seq (weave _ _).hom_isIso)

end


structure Request (j : TFun C R.StrictCat) (U Y Z : C) where
  A : R.StrictCat.Obj
  B : R.StrictCat.Obj
  i : Mor A (j U)
  p : Mor (j U) B
  zero : i ≫ₐ p = 0
  left : In i
  right : Out p

  ml : mass A = mass (j Y)
  mr : mass B = mass (j Z)
  ms : mass (j U) = mass A + mass B

def Common (r : C → ℝ) : Prop :=
  ∀ {ι : Type} [Countable ι] (U : ι → C), (∀ i, r (U i) = 1) →
    ∃ W, r W = 1 ∧ ∀ i, ∃ V : C, Nonempty (IsoA (U i ⊗ₒ V) W)


theorem spans {r : C → ℝ} {j : TFun C R.StrictCat}
    (H : Hoist j r) (common : Common r)
    {ι : Type} [Countable ι] {U Y Z : ι → C}
    (b : ∀ t, Request j (U t) (Y t) (Z t)) :
    ∃ W, r W = 1 ∧ ∀ t,
      Span ((b t).i ▷ₐ j W) (j (Y t) ⊗ₒ j W) (j (Z t) ⊗ₒ j W) := by
  choose S hS kS using fun t => H.land (b t).left ((b t).ml.trans (H.size _))
  choose V hV kV using fun t => H.launch (b t).right ((b t).mr.trans (H.size _))
  obtain ⟨W,m,amp⟩ := common (Sum.elim S V) (by rintro (t|t); exact hS t; exact hV t)
  refine ⟨W,m,fun t => ?_⟩
  refine span (p := (b t).p ▷ₐ j W) ?_ ?_ ?_ ?_
  · obtain ⟨_,⟨e⟩⟩ := amp (.inl t)
    exact on_land ((j.mul _ _).trans (j.iso e)) (kS t)
  · obtain ⟨_,⟨e⟩⟩ := amp (.inr t)
    exact on_launch ((j.mul _ _).trans (j.iso e)) (kV t)
  · rw [← wr_seq,(b t).zero]
    exact (tRight _).map_zero ..
  · rw [mass_tensor,mass_tensor,mass_tensor,(b t).ms,(b t).ml,(b t).mr,add_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
