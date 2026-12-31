module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# Small left changes on matched integral lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K] [NormPowClass K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {t t' : Tag p K} {s : Step n E} {r d : ℝ}


lemma Gauge.beat_of_congr {x y : Gauge n E R} (h : Congr (Tags.depth p K d) x y) :
    Beat (map MF.of x) (map MF.of y) d :=
  beat_frame.mpr ⟨y*x⁻¹,by simp,by simpa using h.mul (.refl _ x⁻¹)⟩

namespace Coset

lemma beat_match {X : Coset n E A R} {x y}
    (hx : mk B x = toMer X) (h : x.Beat y d) :
    ∃ Y, mk B y = toMer Y ∧ Close (Tags.depth p K d) X Y := by
  obtain ⟨z,rfl⟩ := mk_surjective X
  obtain ⟨g,hg⟩ := mk_eq_mk.mp hx.symm
  obtain ⟨a,rfl,ha⟩ := Gauge.beat_frame.mp h
  refine ⟨mk A (a*z),?_,close_mk_of_congr (by simpa using ha.mul (.refl _ z))⟩
  rw [← hg, ← mul_assoc,toMer_mk,map_mul,mk_mul_map]

lemma beat_close {X Y : Coset n E A R} {x y}
    (hx : mk B x = toMer X) (hy : mk B y = toMer Y) (h : x.Beat y d) :
    Close (Tags.depth p K d) X Y := by
  obtain ⟨_,hw,e⟩ := beat_match hx h
  rwa [toMer_injective (hy.symm.trans hw)]


lemma match_beat {X Y : Coset n E A R} {x}
    (hx : mk B x = toMer X) (h : Close (Tags.depth p K d) X Y) :
    ∃ y, mk B y = toMer Y ∧ x.Beat y d := by
  obtain ⟨z,rfl⟩ := mk_surjective X
  obtain ⟨a,rfl⟩ := mk_eq_mk.mp hx.symm
  obtain ⟨w,rfl,hw⟩ := h.frame
  exact ⟨_,mk_mul_map ..,(Gauge.beat_of_congr hw).mul_right _⟩

end Coset
end OAI.NumberTheory.Langlands.LatticeModifications
