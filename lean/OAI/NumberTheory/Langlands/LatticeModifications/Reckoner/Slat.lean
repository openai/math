module

public import OAI.CategoryTheory.Langlands.LocalProfileTensor
public import OAI.NumberTheory.Langlands.Depths.Window
public import OAI.NumberTheory.Langlands.DepthFlat
public import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.Recover

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac
open Depths

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] (w : ℝ)

def sti : FullSub C where
  mem := (len C).Flat w
  zero := ⟨killed_zero _, 0, fun t => by rw [(len C).h_killed (killed_zero t), (len C).zero, mul_zero]⟩
  add := Length.Flat.bip

/-- Batteries at this width. Full subcategory on flats. -/
def Slat : Ac := (sti C w).cat

variable {C w}

namespace Slat

open CategoryTheory.Langlands

/-- Underlying win embedding into plate. -/
def bare : AF (Slat C w) C := (sti C w).incl

def rank (X : Slat C w) := (len C).profile (bare X) 0

theorem flat (X : Slat C w) : (len C).Flat w (bare X) := X.2

abbrev liftMap {X Y : Slat C w} (f : Mor (bare X) (bare Y)) : Mor X Y := f

def liftIso {X Y : Slat C w} (e : IsoA (bare X) (bare Y)) : IsoA X Y :=
  ⟨liftMap e.hom, liftMap e.inv, e.hom_inv, e.inv_hom⟩

def store (E : FB C) (w : ℝ) : Slat C w := ⟨win w E, (len C).flat_win ..⟩

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

theorem closed (X Y : Slat C w) : (len C).Flat w (bare X ⊗ₒ bare Y) := by
  refine ((len C).flat_iff_profile ((flat X).killed.tensor_right _)).mpr ?_
  intro t ht h
  rw [ProfileTensor.profile_tensor, ProfileTensor.profile_tensor]
  simp_rw [(flat X).profile_eq t, (flat Y).profile_eq t, ite_eq_left (max_lt h (lt_of_le_of_lt ht h))]

instance : SemTensor (Slat C w) where
  tObj X Y := ⟨_, closed X Y⟩
  tMap f g := liftMap (bare.map f ⊗ₐ bare.map g)
  tMap_aid X Y := tMap_aid (bare X) (bare Y)
  tMap_seq f f' g g' := tMap_seq (bare.map f) (bare.map f') (bare.map g) (bare.map g')
  add_tMap f f' g := add_tMap (bare.map f) (bare.map f') (bare.map g)
  tMap_add f g g' := tMap_add (bare.map f) (bare.map g) (bare.map g')
  tAssoc X Y Z := liftIso (tAssoc (bare X) (bare Y) (bare Z))
  tAssoc_nat f g h := tAssoc_nat (bare.map f) (bare.map g) (bare.map h)
  tPentagon W X Y Z := tPentagon (bare W) (bare X) (bare Y) (bare Z)
  tBraid X Y := liftIso (tBraid (bare X) (bare Y))
  tBraid_nat f g := tBraid_nat (bare.map f) (bare.map g)
  tSymmetry X Y := tSymmetry (bare X) (bare Y)
  tHexagon X Y Z := tHexagon (bare X) (bare Y) (bare Z)

/-- Right unitor from the tail projection. -/
def rise (X : Depths.Win C w) : IsoA (Depths.Win.incl X ⊗ₒ win w (winUnit C)) (Depths.Win.incl X) :=
  ((tailProj_winTail w (Depths.Win.incl X)).isIso (Depths.Win.killed X)).iso.symm

def lunge (X : Depths.Win C w) : IsoA (win w (winUnit C) ⊗ₒ Depths.Win.incl X) (Depths.Win.incl X) :=
  (tBraid (Depths.Win.incl X) _).symm.trans (rise X)

omit [Subsingleton (Eval C)] in
theorem rise_nat' {X Y : Depths.Win C w} (f : Mor (Depths.Win.incl X) (Depths.Win.incl Y)) :
    f ≫ₐ (rise Y).inv = (rise X).inv ≫ₐ f ▷ₐ _ := winTail_nat ..

omit [Subsingleton (Eval C)] in
theorem rise_nat {X Y : Depths.Win C w} (f : Mor (Depths.Win.incl X) (Depths.Win.incl Y)) :
    f ▷ₐ _ ≫ₐ (rise Y).hom = (rise X).hom ≫ₐ f := by
  apply (rise X).inv_isIso.cancel_left.mp
  rw [IsoA.inv_hom_seq, ← Mor.seq_assoc, ← rise_nat', Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

omit [Subsingleton (Eval C)] in
theorem lunge_nat' {X Y : Depths.Win C w} (f : Mor (Depths.Win.incl X) (Depths.Win.incl Y)) :
    f ≫ₐ (lunge Y).inv = (lunge X).inv ≫ₐ _ ◁ₐ f := by
  change f ≫ₐ (rise Y).inv ≫ₐ (tBraid ..).hom =
    ((rise X).inv ≫ₐ (tBraid ..).hom) ≫ₐ _
  rw [← Mor.seq_assoc, rise_nat', Mor.seq_assoc, tBraid_nat, ← Mor.seq_assoc]

omit [Subsingleton (Eval C)] in
theorem lunge_nat {X Y : Depths.Win C w} (f : Mor (Depths.Win.incl X) (Depths.Win.incl Y)) :
    _ ◁ₐ f ≫ₐ (lunge Y).hom = (lunge X).hom ≫ₐ f := by
  apply (lunge X).inv_isIso.cancel_left.mp
  rw [IsoA.inv_hom_seq, ← Mor.seq_assoc, ← lunge_nat', Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

omit [Subsingleton (Eval C)] in
theorem triangle (X Y : Depths.Win C w) :
    (tAssoc (Depths.Win.incl X) _ _).hom ≫ₐ _ ◁ₐ (lunge Y).hom = (rise X).hom ▷ₐ _ := by
  have h : (rise X).inv ▷ₐ _ ≫ₐ (tAssoc ..).hom = Depths.Win.incl X ◁ₐ (lunge Y).inv := winTail_triangle ..
  apply Mor.IsIso.cancel_left (f := (rise X).inv ▷ₐ Depths.Win.incl Y)
    ((tRight _).map_isIso (rise X).inv_isIso) |>.mp
  rw [← Mor.seq_assoc, h, ← wl_seq, ← wr_seq, IsoA.inv_hom, IsoA.inv_hom]

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
def thin : AF (Slat C w) (Depths.Win C w) := Depths.Win.lift bare fun X => (flat X).killed

instance : Tensor (Slat C w) where
  tUnit := store (winUnit C) w
  tLUnit X := liftIso (lunge (thin X))
  tRUnit X := liftIso (rise (thin X))
  tLUnit_nat {X Y} f := lunge_nat (X := thin X) (Y := thin Y) (bare.map f)
  tRUnit_nat {X Y} f := rise_nat (X := thin X) (Y := thin Y) (bare.map f)
  tTriangle X Y := triangle (thin X) (thin Y)

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
