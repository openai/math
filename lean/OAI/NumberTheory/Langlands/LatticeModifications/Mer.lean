module

public import OAI.NumberTheory.Langlands.LatticeModifications.WittMap
public import OAI.NumberTheory.Langlands.Witt.MF

/-!
# Meromorphic tag systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

namespace Tag

def mer (t : Tag p K) : B := WB.of t.α

lemma mer_unit (t : Tag p K) : IsUnit (algebraMap B M t.mer) := by
  rw [mer, ← MF.of_algebraMap]
  exact t.unit.map _

def merZ (t : Tag p K) : Mˣ := t.mer_unit.unit

@[simp] lemma merZ_val (t : Tag p K) :
    t.merZ.val = algebraMap B M t.mer := rfl

lemma of_z (t : Tag p K) : Units.map MF.of.toMonoidHom t.z = t.merZ :=
  Units.ext (MF.of_algebraMap t.α)

lemma norm_mer_le (t : Tag p K) : ‖t.mer‖ ≤ 1 := WB.norm_of_le_one _

lemma norm_merZ_le (t : Tag p K) : ‖(t.merZ : M)‖ ≤ 1 := by
  rw [merZ_val, MF.norm_ofWB]
  exact t.norm_mer_le

lemma norm_inv_merZ_le (t : Tag p K) : ‖(t.merZ⁻¹ : Mˣ).val‖ ≤ 1 := by
  rw [← of_z, ← map_inv]
  exact MF.norm_of_le_one _

end Tag

namespace Tags

variable (P) in
def mer (π : E ≃ E) (t : P.Panel → Tag p K) : Tags P B M where
  perm := π
  frobA := WB.frob.toRingHom
  frob := MF.frob.toRingHom
  frob_algebraMap := MF.frob_ofWB
  tag i := (t i).mer
  unit i := (t i).mer_unit

lemma mer_tag (π : E ≃ E) (t : P.Panel → Tag p K) (i) :
    (mer P π t).tag i = (t i).mer := rfl

lemma mer_z (π : E ≃ E) (t : P.Panel → Tag p K) (i) :
    (mer P π t).z i = (t i).merZ := rfl

def toMer (π : E ≃ E) (t : P.Panel → Tag p K) :
    Hom (ofTag P π t) (mer P π t) where
  base := WB.of
  ambient := MF.of
  square := MF.of_algebraMap
  tag _ := rfl
  perm := rfl
  frobA _ := (WB.frob_of _).symm
  frob _ := (MF.frob_of _).symm

variable {L : Type} [NormedCommRing L] [IsUltrametricDist L] [NormOneClass L]
  [NormPowClass L] [CharP L p] [PerfectRing L p]

def merHom (π : E ≃ E) (f : K →+* L) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    {t : P.Panel → Tag p K} {t' : P.Panel → Tag p L}
    (ht : ∀ i, WittVector.map (unitBall.map f hf) (t i).α = (t' i).α) :
    Hom (mer P π t) (mer P π t') where
  base := WB.map p f hf
  ambient := MF.map p f hf
  square := MF.map_ofWB f hf
  tag i := by rw [mer_tag, Tag.mer, WB.map_of, ht]; rfl
  perm := rfl
  frobA := WB.map_frob f hf
  frob := MF.map_frob f hf

end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
