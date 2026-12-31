module

public import OAI.ArithmeticGeometry.Langlands.GeoRatAPI.RatAPI
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.RatLocalization
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Rationals at one place: effectiveness via filtration vanishing
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands


variable [PeriodRings] {p : ℕ} [Fact p.Prime]

private theorem vanishes {E G : Type} [Field E] [Algebra ℚ_[p] E] [Group G]
    {X Y : FRep E G} {ι : G →* Gp p} {n : ℤ}
    (e : X.Iso Y) (h : Y.DdRFil ι n = ⊥) : X.DdRFil ι n = ⊥ := by
  obtain ⟨e⟩ := e
  let f := e.toIntertwiningMap
  let F := f.toLinearMap
  refine bot_unique fun x hx => ?_
  have : PT.map F LinearMap.id x ∈ Y.DdRFil ι n := by
    refine ⟨FRep.map_left_mem_periods f hx.1, (PT.mem_fil_iff _).mpr ?_⟩
    let g := (BdR.fil p n).mkQ
    have hh : PT.map LinearMap.id g x = 0 := (PT.mem_fil_iff _).mp hx.2
    rw [PT.map_map]
    change PT.map (F.comp LinearMap.id) (LinearMap.id.comp g) x = 0
    rw [← PT.map_map, hh, map_zero]
  rw [h, Submodule.mem_bot] at this
  exact PT.map_injective (f := F) e.injective Function.injective_id
    (this.trans (map_zero _).symm)

theorem FRep.Iso.vanishes_fil {E G : Type} [Field E] [Algebra ℚ_[p] E] [Group G]
    {X Y : FRep E G} (e : X.Iso Y) {ι : G →* Gp p} {n : ℤ} :
    X.DdRFil ι n = ⊥ ↔ Y.DdRFil ι n = ⊥ :=
  ⟨vanishes e.symm, vanishes e⟩

private theorem geom (e : ClosureHom ℚ ℚ_[p]) (X : FRep (QpBar p) (AbsGal ℚ)) :
    X.Geometric ↔ X.IsContinuous ∧ X.FinitelyRamified ∧
      (X.galRes e).DRAdmissible (.id _) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := FRep.exists_rat_localization p
    exact ⟨h.isContinuous, h.finitelyRamified,
      ((hi X).1 h).iso (X.galRes_iso_of_base (Subsingleton.elim ..))⟩
  · rintro ⟨hc,hf,h⟩
    refine ⟨hc,hf,fun v => ⟨hc.galRes _, fun h' => ?_⟩⟩
    let c := pClosure _ _ h'
    have t : ((X.galRes e).galRes c).Iso (X.loc v) := by
      rw [FRep.galRes_galRes]
      exact X.galRes_iso_of_base (Subsingleton.elim ..)
    exact (h.comp (pGal _ _ h')).iso t

private theorem eff [PeriodRingFacts] (e : ClosureHom ℚ ℚ_[p])
    (X : FRep (QpBar p) (AbsGal ℚ)) (h : X.Geometric) :
    X.Effective ↔ (X.galRes e).DdRFil (.id _) 1 = ⊥ := by
  obtain ⟨i, hi⟩ := FRep.exists_rat_localization p
  have t : (X.galRes e).Iso (X.galRes i) :=
    X.galRes_iso_of_base (Subsingleton.elim ..)

  obtain ⟨d,w⟩ := hi X
  have op : IsOpen (Set.range (MonoidHom.id (Gp p))) := by
    change IsOpen (Set.range id)
    rw [Set.range_id]
    exact isOpen_univ
  rw [t.vanishes_fil, (d h).DdRFil_bot op]
  simp only [w]
  constructor
  · intro h σ k hk
    exact lt_of_lt_of_le (by decide : (-1:ℤ) < 0) (h _ k hk)
  · intro h τ k hk
    rw [Subsingleton.elim τ (algebraMap ℚ (QpBar p))] at hk
    have := h (fixedBase _).val k hk
    omega

theorem geoRatAPI [PeriodRingFacts] : GeoRatAPI where
  geometric_iff := geom
  effective_iff e := eff e _

end OAI.NumberTheory.Langlands
