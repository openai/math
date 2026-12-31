module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Colors
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.AmpBuild
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ThroughQLinear

/-!
# Assembly (construction kit for expansion)

`supply` synthesizes a subquotient-generated category with the entries for
any small pack. See `Amplified.sound_iff` for the soundness criterion.

`promoted` closes the promotion theorem.

As an example enlargement, `enlarge_fresh` applies to any faithful tensor
functor. It keeps the old batteries on one store and adds all colors on
an extra store.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open ArithmeticGeometry.Langlands

open scoped Ac

variable {N L : Ac.{0}}
  [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {S : Store} {B : ChartBook S} {K : PackOn B N}

/-- Supply theorem. -/
theorem supply [QLinear N] (h : K.Small (len N)) :
    ∃ V : Amplified K, V.w.F.SubquotDense := by
  obtain ⟨w, A, f, d, u, p⟩ := Stock.ampBuild (WireSys.ofCategory N) K
    (fun i => (WireSys.mass_ofCategory ..).trans (h i))
  exact ⟨⟨⟨w, A, d, u⟩, f⟩, p⟩

variable (U : Amplified K)

include U in
theorem qLinear : QLinear N where
  isIso_nsmul_aid X n hn := by
    apply U.scales.faithful_one.of_map_isIso
    rw [show U.w.F.map (n • aid X) = n • U.w.F.map (aid X) from
      map_nsmul (U.w.F.mapHom _ _) _ _, U.w.F.map_aid]
    exact QLinear.isIso_nsmul_aid _ n hn

include U in
omit [Abel L] [Measured L] [TensorMeasured L] in
theorem qLinear_target (F : TFun N L) : QLinear L := by
  have := qLinear U
  exact F.qLinear_codomain

variable [U.w.Sound]

theorem promoted {T T' : Store} {D : ChartBook T} {σ : T.Hom T'} {J : PackOn D L}
    {ρ : S.Hom T} {p : B.Morphism D ρ} {F : TFun N L}
    (V : Packed J σ) (c : K.Transport J p F) :
    Nonempty (Relay U V c) := by
  have := reamp.{0}
  exact promote U V c

/-- Fresh colors example, given an enlargement of passive categories.

Sound if we have matching and splitting after adding length-one spectators. -/
theorem enlarge_fresh (F : TFun N L) (h : F.toAF.Faithful) :
    ∃ (J : PackOn (Slots.book {X // len L X = 1}) L)
      (V : Amplified (Tandem.pack K F J)),
      (∀ x, Nonempty (IsoA (J.bat (Slots.single x)) x.1.1)) ∧
      J.Small (len L) ∧ J.Rich (len L) ∧
      (Tandem.pack K F J).Rich (len L) ∧ V.w.F.SubquotDense ∧
      Nonempty (Relay U V.toPacked (Tandem.transport K F J)) ∧
      ((∀ X Y, len L X = len L Y →
        ∃ Z, len L Z = 1 ∧ Nonempty (IsoA (X ⊗ₒ Z) (Y ⊗ₒ Z))) →
       (∀ ⦃X Y⦄ (f : Mor X Y), f.Epic →
        ∃ Z, len L Z = 1 ∧ (f ▷ₐ Z).SplitEpi) →
       V.w.Sound) := by
  obtain ⟨J, q, s, r⟩ := fresh_pack L
  have r' := Tandem.rich K F r
  have := qLinear_target U F
  obtain ⟨V, d⟩ := supply (Tandem.small (U.small_after F h) s)
  refine ⟨J, V, q, s, r, r', d, promoted U _ _, fun m sp => (V.sound_iff d).mpr ?_⟩
  have c := (Tandem.pack K F J).cofinal r'
  exact ⟨U.allLengths_after F h, matches_cofinal c m, splits_cofinal c sp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
