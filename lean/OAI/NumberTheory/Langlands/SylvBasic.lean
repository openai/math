module

public import OAI.NumberTheory.Langlands.RepresentSylv
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.ModelA.Pair
import OAI.NumberTheory.Langlands.Corep

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {X Y Z W : C}

@[pp_chase]
theorem ModelA.act_upper (M : ModelA C) (f : Mor X Y) (t : Mor Z Y) (g : Mor Z W)
    (x : M.El X) (z : M.El Z) :
    M.act (upper f t g) (M.pair x z) = M.pair (M.act f x + M.act t z) (M.act g z) := by
  simp [upper, pp_chase]

theorem AF.bipIso_upper {D : Ac} (F : AF C D)
    (f : Mor X Y) (t : Mor Z Y) (g : Mor Z W) :
    F.map (upper f t g) ≫ₐ (F.bipIso Y W).hom =
      (F.bipIso X Z).hom ≫ₐ upper (F.map f) (F.map t) (F.map g) := by
  simp [upper, Mor.seq_add, Mor.add_seq, F.bipIso_natural]

namespace IsSylv

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] {r : {X Y : C} → Mor X Y → G}
variable (hr : IsSylv r)
include hr

theorem factor {f : Mor X Y} {g : Mor Z W} (a : Mor X Z) (b : Mor W Y)
    (h : f = a ≫ₐ g ≫ₐ b) : r f ≤ r g := by
  rw [h]
  exact (hr.seq_right ..).trans (hr.seq_left ..)


theorem split_left (a : Mor X Y) (f : Mor Y Z) (b : Mor Y X) (h : b ≫ₐ a = aid Y) :
    r (a ≫ₐ f) = r f := by
  refine le_antisymm (hr.seq_right ..) ?_
  simpa only [← Mor.seq_assoc, h, Mor.aid_seq] using hr.seq_right b (a ≫ₐ f)

theorem split_right (f : Mor X Y) (a : Mor Y Z) (b : Mor Z Y) (h : a ≫ₐ b = aid Y) :
    r (f ≫ₐ a) = r f := by
  refine le_antisymm (hr.seq_left ..) ?_
  simpa only [Mor.seq_assoc, h, Mor.seq_aid] using hr.seq_left (f ≫ₐ a) b

theorem iso_seq (e : IsoA X Y) (f : Mor Y Z) : r (e.hom ≫ₐ f) = r f :=
  hr.split_left _ _ _ e.inv_hom

theorem seq_iso (f : Mor X Y) (e : IsoA Y Z) : r (f ≫ₐ e.hom) = r f :=
  hr.split_right _ _ _ e.hom_inv

theorem iso {f : Mor X Y} {g : Mor Z W} (a : IsoA X Z) (b : IsoA Y W)
    (h : f ≫ₐ b.hom = a.hom ≫ₐ g) : r f = r g := by
  rw [← hr.seq_iso f b, h, hr.iso_seq]

theorem add_le (f g : Mor X Y) : r (f + g) ≤ r f + r g := by
  rw [← hr.diag]
  apply hr.factor (lift (aid X) (aid X)) (desc (aid Y) (aid Y))
  apply Mor.model_ext; simp [pp_chase]


theorem neg (f : Mor X Y) : r (-f) = r f := by
  simpa using hr.split_left (-aid X) f (-aid X) (by simp)

theorem frobenius (f : Mor X Y) (g : Mor Y Z) (h : Mor Z W) :
    r (f ≫ₐ g) + r (g ≫ₐ h) ≤ r g + r (f ≫ₐ g ≫ₐ h) := by
  refine (hr.upper _ g _).trans ?_
  rw [← hr.diag]
  apply hr.factor (lift (desc f (aid Y)) fst) (lift fst ((fst ≫ₐ h) - snd))
  apply Mor.model_ext; simp [pp_chase]

theorem le_seq (f : Mor X Y) (g : Mor Y Z) :
    r f + r g ≤ r (aid Y) + r (f ≫ₐ g) := by
  simpa using hr.frobenius f (aid _) g

theorem precomp {D : Ac} (F : AF D C) : IsSylv (fun f => r (F.map f)) where
  zero _ _ := by rw [AF.map_zero, hr.zero]
  seq_left _ _ := by rw [F.map_seq]; exact hr.seq_left ..
  seq_right _ _ := by rw [F.map_seq]; exact hr.seq_right ..
  diag f g := by rw [hr.iso _ _ (F.bipIso_natural f g), hr.diag]
  upper f t g := by rw [hr.iso _ _ (F.bipIso_upper f t g)]; exact hr.upper ..

end IsSylv

end OAI.NumberTheory.Langlands
