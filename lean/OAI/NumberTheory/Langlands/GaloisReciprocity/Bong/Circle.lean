module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.FRep.WDInd
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Pair
import OAI.NumberTheory.Langlands.FRep.WDRes
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.WeightsInd
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen

/-! # Normalized local operations, including induction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open LocalWeil FinPlace

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData]
    (ι : QpBar p ≃+* ℂ) (v : FinPlace F)

def Homogeneous (X : FRep (QpBar p) (AbsGal F)) (w : ℤ) : Prop :=
  X.Geometric ∧ X.HasWeight ι w

variable (e : ClosureHom F L)

abbrev piece (X : FRep (QpBar p) (AbsGal L)) (w : ℤ) (u : v.over e.base) :
    WD ℂ (LocalWeil v.Comp) :=
  let h := (mapBar_isometry _ ((mem_over ..).mp u.2)).continuous
  (normalizedWD ι X w u.1).ind _ (compatible_map _ h) (isOpenEmbedding_map _ h).isOpenMap

structure Rules : Prop where
  ind {X w} (h : Homogeneous ι X w) :
    Homogeneous ι (X.galInd e) w ∧
    (normalizedWD ι (X.galInd e) w v).Iso (WD.pi (piece ι v e X w))
  res {X w} (h : Homogeneous ι X w) {u : FinPlace L} (hu : u.restrict e.base = v) :
    Homogeneous ι (X.galRes e) w ∧
    (normalizedWD ι (X.galRes e) w u).Iso ((normalizedWD ι X w v).comp _
      (compatible_map _ (mapBar_isometry _ hu).continuous))
  dual {X w} (h : Homogeneous ι X w) :
    Homogeneous ι X.dual (-w) ∧
    (normalizedWD ι X.dual (-w) v).Iso (normalizedWD ι X w v).dual
  tensor {X w} (h : Homogeneous ι X w) {Y z} (k : Homogeneous ι Y z) :
    Homogeneous ι (X.tensor Y) (w+z) ∧
    (normalizedWD ι (X.tensor Y) (w+z) v).Iso ((normalizedWD ι X w v).tensor
      (normalizedWD ι Y z v))
  finite {X : FRep (QpBar p) (AbsGal F)} (hc : X.IsContinuous)
      (hf : (Set.range X.ρ).Finite) :
    Homogeneous ι X 0 ∧ ∀ w, X.HasWeight ι w →
    (normalizedWD ι X w v).N = 0 ∧
    (normalizedWD ι X w v).r.Iso
      (((X.loc v).comp (toGalois v.Comp).toMonoidHom).map ι.toRingHom)


lemma prove_rules [GeoAPI] [IndGeomAPI] [IndFrobAPI] [LocalWDTheory] [LocalWDIndAPI] :
    Rules ι v e where
  ind {X w} h := by
    refine ⟨⟨h.1.galInd e, h.2.galInd h.1.finitelyRamified e⟩, ?_⟩
    refine ((((h.1.wd_galInd e v).map ι.toRingHom).trans (WD.map_pi_iso ..)).twist _).trans ?_
    rw [twist_pi]
    refine WD.Iso.pi fun u => ?_
    have hu := (mapBar_isometry _ ((mem_over ..).mp u.2)).continuous
    exact ((map_ind _ _ (isOpenEmbedding_map _ hu).injective ι.toRingHom _).twist _).trans
      (twist_ind ..)
  res h _ hu := by
    refine ⟨⟨h.1.galRes e, h.2.galRes h.1.finitelyRamified e⟩, ?_⟩
    rw [normalizedWD, normalizedWD, WD.comp_twist]
    exact ((h.1.wd_galRes e hu).map _).twist _
  dual h := by
    refine ⟨⟨h.1.dual, h.2.dual⟩, ?_⟩
    rw [normalizedWD, normalizedWD, WD.dual_twist, Int.cast_neg, neg_div]
    exact (((h.1.wd_dual v).map _).trans (WD.map_dual_iso ..)).twist _
  tensor h _ _ k := by
    refine ⟨⟨h.1.tensor k.1, h.2.tensor k.2⟩, ?_⟩
    unfold normalizedWD
    rw [WD.tensor_twist_twist, Int.cast_add, add_div]
    exact (((h.1.wd_tensor k.1 v).map _).trans (WD.map_tensor_iso ..)).twist _
  finite {X} hc hf := by
    have hk := hc.openKer_of_finite hf
    have hz : X.HasWeight ι 0 := X.hasWeight_of_finite hf
    refine ⟨⟨hk.geometric, hz⟩, fun w hw => ?_⟩
    obtain ⟨hN, hr⟩ := (hk.loc v).localWD_of_openKer
    let P := (X.wd v).map ι.toRingHom
    refine ⟨?_, FRep.Iso.trans ?_ (hr.map ι.toRingHom)⟩
    · change P.N = 0
      refine LinearMap.ext fun x => ?_
      induction x using ((X.wd v).isBC_toMap ι.toRingHom).inductionOn with
      | add _ _ hx hy => rw [map_add, hx, hy, map_add]
      | smul _ _ hx => rw [map_smul, hx, map_smul]
      | mem _ =>
        change ((X.wd v).map _).N _ = 0
        rw [WD.N_toMap, show (X.wd v).N = 0 from hN, LinearMap.zero_apply, map_zero]
    · rcases Nat.eq_zero_or_pos X.dim with hd | hd
      · have d : P.r.dim = 0 := by simp [P, WD.r_map, hk.geometric.wd_dim, hd]
        refine FRep.Iso.trans ((FRep.iso_zero_iff _).mpr ?_) ((P.r.iso_zero_iff).mpr d).symm
        have same (A : WD ℂ (LocalWeil v.Comp)) (z : ℂ) : (A.twist z).r.dim = A.r.dim := rfl
        exact (same P _).trans d
      · rw [normalizedWD, hw.unique hz hd, Int.cast_zero, zero_div, WD.twist_zero]
        rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong
