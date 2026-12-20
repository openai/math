module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.Keelson.Helm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.HighSeas
open NSA Growth ScaleSeq Crystal.Deck Arena.Pt

variable {n : Type} [Fintype n] [DecidableEq n]
variable {A : Arena topS} {B : Arena gS} {V : A.Obj} {W' : B.Obj}
variable (T : Clocks → V.Pt) (w : ℝˢ)
variable (Loc : HChamber n → W'.Pt → Prop)

/-- Additive comparison in chamber coordinates. -/
structure HarborLaw : Prop where
  row : Flat T
  weight : w =ₐ[2] 1/2
  near {x X} : Loc x X → NS x
  compare {L x X c y Y d} :
    Loc x X → Chart L x c → Temperate c →
    Loc y Y → Chart L y d → Temperate d →
    (X.d Y).val ^ 2 - (((T c).d (T d)).val^2 + w * hdist x.c y.c ^ 2) ≺ (U^1834)⁻¹

variable {T w Loc}

theorem HarborLaw.distance (h : HarborLaw T w Loc) {x X y Y}
    (p : Loc x X) (q : Loc y Y) :
    (X.d Y).val =ₐ[2] hdist x y := by
  obtain ⟨L,c,d,s,t,a,b⟩ := exists_chart (h.near p) (h.near q)
  have k := h.row.distance a b
  rw [s.separation t] at k
  have m := (h.near p).ch_c.hdist (h.near q).ch_c
  have u : 0 ≤ hdist x y := by standardize; exact dist_nonneg
  xrtrop [h.weight,h.compare p s a q t b,dist_split (x:=x) (y:=y)]

private theorem bend (X Y Z : W'.Pt)
    (h : 2 * ((X.d Z).val ^ 2 + (Z.d Y).val ^ 2) - (X.d Y).val ^ 2 ≺ (U^1834)⁻¹) :
    ((X.seg Y (1/2)).d Z).val ≺ (U^917)⁻¹ := by
  rw [Z.d_comm] at h
  xrtrop [X.d_seg_sq Y Z (t:=1/2) (by cash) (by cash)]

theorem HarborLaw.mid (h : HarborLaw T w Loc) {x X y Y Z}
    (p : Loc x X) (q : Loc y Y) (r : Loc (x.chord y (1/2)) Z) :
    ((X.seg Y (1/2)).d Z).val ≺ (U^917)⁻¹ := by
  obtain ⟨L,c,d,s,t,a,b⟩ := exists_chart (h.near p) (h.near q)
  have u := s.halfway t
  have e := a.halfway b
  apply bend
  trop only [h.row.defect a b,
    h.compare p s a q t b,h.compare p s a r u e,h.compare r u e q t b,
    mid_split (x:=x) (y:=y) w]

end Igneous.HighSeas
end OAI.NumberTheory.RankCircuits
