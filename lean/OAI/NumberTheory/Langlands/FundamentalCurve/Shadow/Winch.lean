module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.Grip
public import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Universal projections in strict category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch

open CategoryTheory.Langlands
open ArithmeticIntersections Arith Transverse
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C]

def mass (A : R.StrictCat) := Bundle.rank A

set_option backward.isDefEq.respectTransparency.types false in
theorem len_mass (x : Point R) (A : R.StrictCat) :
    len _ (x.rep.specFun A) = mass A := by
  rw [mass, Bundle.rank_eq_rk]
  exact x.rep.rank_bundle _

theorem mass_tensor (A B : R.StrictCat) :
    mass (A ⊗ₒ B) = mass A * mass B :=
  len_tObj (Bundle.gen A) (Bundle.gen B)

variable {A B : R.StrictCat}

theorem iso_of_rank {f : Mor A B} (m : mass A = mass B)
    (h : ∀ x : Point R, (len _).rk (x.rep.specFun.map f) = mass B) :
    f.IsIso := by
  have v : Bundle.Strict A B f.val := f.property
  obtain ⟨e,ve,eq⟩ := v.exists_iso_of_spec fun x =>
    (len_faithful _).isIso_iff.mpr
      ⟨(h x).trans ((len_mass x _).trans m).symm,
        (h x).trans (len_mass x _).symm⟩
  refine ⟨⟨_,ve.inv⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change f.val ≫ₐ e.inv = aid _
    rw [← eq]
    exact e.hom_inv
  · change e.inv ≫ₐ f.val = aid _
    rw [← eq,e.inv_hom]

def In (f : Mor A B) := ∀ x : Point R, (x.rep.specFun.map f).Monic

def Out (f : Mor A B) := ∀ x : Point R, (x.rep.specFun.map f).Epic

variable {j : TFun C R.StrictCat} {r : C → ℝ}

structure Hoist (j : TFun C R.StrictCat) (r : C → ℝ) : Prop where
  size (X) : mass (j X) = r X
  strong : Strong r
  dual : Strong (fun X : C.op => r X.unop)

namespace Hoist
variable (H : Hoist j r) {X Y : C}
include H

theorem land {f : Mor A (j X)} (hf : In f) (m : mass A = r Y) :
    ∃ W, r W = 1 ∧ ∃ p : Mor (j X ⊗ₒ j W) (j Y ⊗ₒ j W),
      ((f ▷ₐ j W) ≫ₐ p).IsIso := by
  obtain ⟨W,p,hw,hp⟩ := H.strong.project X Y
  refine ⟨_,hw,run j p,iso_of_rank
    (by rw [mass_tensor,mass_tensor,m,H.size Y]) (fun x => ?_)⟩
  rw [rank_after j x.rep.specFun (fun Z => (len_mass x _).trans (H.size Z)) hw hp,
      (len _).rk_monic (hf x), len_mass,m,min_self,mass_tensor,H.size,H.size,hw,mul_one]


theorem launch {f : Mor (j X) A} (hf : Out f) (m : mass A = r Y) :
    ∃ W, r W = 1 ∧ ∃ p : Mor (j Y ⊗ₒ j W) (j X ⊗ₒ j W),
      (p ≫ₐ (f ▷ₐ j W)).IsIso := by
  obtain ⟨W,p,hw,hp⟩ := H.dual.project X.op Y.op
  change r W.unop = 1 at hw
  refine ⟨W.unop,hw,(run j.op p).unop,iso_of_rank
    (by rw [mass_tensor,mass_tensor,m,H.size Y]) (fun x => ?_)⟩
  refine (rank_before (Y := Y) j x.rep.specFun (fun Z => (len_mass x _).trans (H.size Z)) hw hp f).trans ?_
  rw [(len _).rk_epic (hf x), len_mass,m,min_self,mass_tensor,m,H.size,hw,mul_one]

theorem mul (X Y) : r (X ⊗ₒ Y) = r X * r Y := by
  have e := (Point.generic R).rep.specFun.iso (j.mul X Y)
  rw [← H.size, ← H.size, ← H.size, ← mass_tensor]
  exact (len_mass _ _).symm.trans (((len _).iso e).symm.trans (len_mass _ _))

end Hoist


theorem Out.iso {f : Mor A B} (hf : Out f) {D} (i : IsoA D A) :
    Out (i.hom ≫ₐ f) := by
  intro x
  rw [AF.map_seq]
  exact (x.rep.specFun.iso i).hom_epic.seq (hf x)

theorem Out.wr {f : Mor A B} (hf : Out f) (D) : Out (f ▷ₐ D) := by
  intro x
  let F := x.rep.specFun
  have e : ((F.mul A D).hom ≫ₐ F.map (f ▷ₐ D)).Epic := by
    rw [← F.mul_nat, AF.map_aid]
    exact ((tRight_exact _).map_epic (hf x)).seq (F.mul B D).hom_epic
  rw [← (F.mul A D).inv_hom_seq (F.map (f ▷ₐ D))]
  exact (F.mul A D).inv_epic.seq e


def stretch (U V : C) (A : R.StrictCat) (j : TFun C R.StrictCat) :
    IsoA ((A ⊗ₒ j U) ⊗ₒ j V) (A ⊗ₒ j (U ⊗ₒ V)) :=
  (tAssoc ..).trans ((IsoA.refl _).tensor (j.mul ..))

namespace Hoist
variable (H : Hoist j r) {X Y : C}
include H

/-- Fit a subquotient of a wire. -/
theorem fit {i : Mor A (j X)} {p : Mor A B} (hi : In i) (hp : Out p)
    (m : mass B = r Y) :
    ∃ W, r W = 1 ∧ Nonempty (IsoA (B ⊗ₒ j W) (j Y ⊗ₒ j W)) := by
  obtain ⟨K,mK⟩ := H.strong.all_sizes (mass A) (by
    rw [← len_mass (Point.generic R)]
    exact (len _).nonneg _)
  obtain ⟨U,hu,_,t⟩ := H.land hi mK.symm
  let e := (t.iso.trans (j.mul K U)).symm
  obtain ⟨V,hv,_,t₂⟩ := H.launch (Y := Y ⊗ₒ U) ((hp.wr _).iso e)
    (by rw [mass_tensor, H.mul,H.size,m])
  let e₂ := (((j.mul Y U).tensor (IsoA.refl _)).trans t₂.iso).symm
  exact ⟨U ⊗ₒ V,by rw [H.mul,hu,hv,mul_one],
    ⟨(stretch U V B j).symm.trans (e₂.trans (stretch U V _ j))⟩⟩


end Hoist
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
