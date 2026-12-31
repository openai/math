module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow

/-! # Finite families of record arrows are narrow at a common ordinary price -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission XP
open scoped Ac

variable [CastLaw] [Service] [MonocleAPI] [OpenWater] [CanvasLaw] [HoodAPI]
         [HarborCore] [WhAPI] [DayLaw]

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records} {b s}
  (hb : t.Backed U F a m b s)
  {c : Seal.Mode}

include hb

theorem narrow_corner {ι : Type*} [Finite ι]
    {w : ι → (x.scene U F m).seed.Obj}
    {P : ι → Paint x m}
    {X Z : ι → (x.venue U c F m).C.Obj}
    {f : ∀ i, X i ⟶ ((x.scene U F m).gen c).obj (w i)}
    {g : ∀ i, ((x.scene U F m).gen c).obj (w i) ⟶ Z i}
    (hf : ∀ i, Carve U b s c F m (w i) (P i) (f i))
    (h : ∀ i, (x.venue U c F m).C.triCat.tri (f i) (g i))
    {e : ℝ} (he : 0 < e) :
    ∃ z ∈ F.cone.tube,
      let band := ((x.venue U c F m).P.price z).Ioc (-e) e
      ∀ i, band (X i) ∧ band (((x.scene U F m).gen c).obj (w i)) ∧ band (Z i) := by

  obtain ⟨_,_,_,k,-,high⟩ := (HoodAPI.hood hb).wheel
  have pr := hb.choose_spec.age.polished.toProduction
  have good := (bare x U F m).studio.heart.master.toGood
  let d i := flowing c (w i) k.cal.pencil pr high good (pr.valid.sightline c good).some
  have u i : Bright (d i).lamp (f i) :=
    Exhibit.bright ((d i).has_slot hb) (hf i)
  obtain ⟨z,hz,l⟩ := (pr.valid.shines c good k.cal.pencil).tiny good.metal k.covers
    (fun a : ι ⊕ ι ⊕ ι => a.elim X (Sum.elim (fun i => ((x.scene U F m).gen c).obj (w i)) Z))
    (by
      rintro (i|i|i)
      · exact (u i).source
      · exact (u i).target
      · exact (u i).cone (h i)) he
  exact ⟨z,hz,fun i => ⟨l (.inl i),l (.inr (.inl i)),l (.inr (.inr i))⟩⟩


theorem Wh.zero_iso {z w X}
    {f : X ⟶ ((x.scene U F m).gen c).obj w}
    (hf : Wh t U F a m c z w 0 f) : IsIso f := by
  apply (bureauRim hb).top (hf.carve hb)
  have g := hb.choose_spec
  exact (upper_live g.age.nonempty g.lit.pos (y := 0) le_rfl).mono fun _ u => by
    conv => lhs; rw [← g.lit.pledge.flat.zero]
    exact g.lit.pledge.rates.anti u u (by change 0 ≤ (0 : ℚ) - 0; simp) false

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
