module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Connection
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison

/-!
# Integral Lefschetz (1,1) over ℂ

We use the exponential sequence on holomorphic line bundles, plus
algebraization, and read off F¹ via the exact sequence

    F¹ Ω^• → Ω^• → O .
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Analytic Betti Geo

namespace Fone
variable {S : Site} {T : CxSh.{0} S}

def proj (h : T.IsGE 0) : T.Hom ((T.term 0).single 0) :=
  (AbSh.Hom.id _).liftSingle (fun p x b => ((h p).bdry_iff x).mp b)

theorem criterion (h : T.IsGE 0) (i : ℤ) (x) :
    (∃ y, (T.cut 1).ι.rg.H i y = x) ↔ (proj h).rg.H i x = 0 := by
  have e : (proj h).comp (T.cut 0).ι = CxSh.cut.proj T 0 :=
    AbSh.single.lift_ext (fun _ _ => rfl)
  have q := (CxSh.cut.ι_qiso h).rg i
  obtain ⟨x,rfl⟩ := q.surjective x
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, e]
  symm
  refine ((CxSh.cut.shortExact T (show 0+1 = 1 from rfl)).rg.exact_mid i x).trans ?_
  refine exists_congr fun y => q.injective.eq_iff.symm.trans ?_
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, CxSh.Subcomplex.ι_inclusion]

variable (X : Type) [TopologicalSpace X] [Plots X]

abbrev forms := (holDiff X).cdga.cx
abbrev base : (HolSheaf X).toAbSh.Hom ((forms X).term 0) :=
  (holDiff X).base.toHom.toAbSh

abbrev augment : (Constant.complex (TopSite X) ℂ).Hom (forms X) :=
  (PlotCat.of .hol X).holScalar.constMap.single

theorem proj_augment :
    ((proj (holDiff X).isGE).comp (augment X)).comp (complexPost X) =
      (((base X).comp (intHom (HolSheaf X))).single 0) := by
  refine AbSh.single.lift_ext fun x z => ?_
  let n : ℤ := z.val
  change (holDiff X).base x (algebraMap ℂ _ (n:ℂ)) = (holDiff X).base x (n : HolOs x)
  rw [map_intCast]

theorem criterion_integral (i : ℤ) (c) :
    (∃ y, ((forms X).cut 1).ι.rg.H i y =
      (augment X).rg.H i ((complexPost X).rg.H i c)) ↔
      (intHom (HolSheaf X)).H i c = 0 := by
  rw [criterion (holDiff X).isGE, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_comp, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
    proj_augment]
  change (((base X).comp (intHom _)).H i c = 0) ↔ _
  rw [AbSh.Hom.comp_H, AddMonoidHom.comp_apply]
  exact map_eq_zero_iff _ ((base X).bijective_H (fun x => ((holDiff X).base x).bijective) i).injective

end Fone

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Hom.rg

theorem analytic_criterion [AnRegular] [HodgeComparison]
    {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsProjective X.π] (s : k →+* ℂ)
    (x : cohom ℤ (X.pt (Sp.pt s)) 2) :
    InF1 X s x ↔ ∃ L : HolLine (X.pt (Sp.pt s)), c1Hol L = x := by
  have hx := X.bettiRegular (Sp.pt s)
  have b := abBet_bijective ℤ 2 hx
  obtain ⟨c,rfl⟩ := b.surjective x
  unfold InF1
  have z := complexPost_zig hx 2 c
  refine (Cell.projective_mem_F s 2 1 X (z := (complexPost _).rg.H 2 c)
    (by rw [LinearEquiv.apply_symm_apply]; exact z)).trans ?_
  exact (Fone.criterion_integral _ 2 c).trans ((c1Ab_range _).trans
    (exists_congr fun _ => by rw [c1Hol_eq_abBet, b.injective.eq_iff]))

theorem Lefschetz.of_hypotheses [AnRegular] [HodgeComparison] [Algebraization] :
    Lefschetz where
  integral X _ _ x := by
    rw [analytic_criterion]
    refine ⟨?_, fun ⟨M,e⟩ => ⟨_,e⟩⟩
    rintro ⟨L,rfl⟩
    obtain ⟨M,h⟩ := Algebraization.exists_line X L
    exact ⟨M,c1Hol_eq h⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
