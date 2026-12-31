module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.RealizationRank
import OAI.NumberTheory.Langlands.TensorPP.PPDesc
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Realizing arbitrary wire systems through portholes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

/-- In measured categories, rational linearity passes to subquotients.
(An endomorphism is invertible as soon as monic or epic.) -/
theorem AF.SubquotDense.qLinear {C D : Ac} [Abel D] [Measured D] [QLinear C]
    {F : AF C D} (h : F.SubquotDense) : QLinear D where
  isIso_nsmul_aid Y n hn := by
    obtain ⟨X, Z, i, p, hi, hp⟩ := h Y
    have nat {U V : D} (f : Mor U V) : (n • aid U) ≫ₐ f = f ≫ₐ (n • aid V) :=
      (map_nsmul (Mor.postHom f) n (aid U)).trans (by
        simpa [Mor.postHom, Mor.preHom] using (map_nsmul (Mor.preHom f) n (aid V)).symm)
    have m : F.map (n • aid X) = n • F.map (aid X) := map_nsmul (F.mapHom _ _) _ _
    have mi := hi.seq (F.map_isIso (QLinear.isIso_nsmul_aid X n hn)).monic
    rw [m, AF.map_aid, ← nat] at mi
    have e := (len_faithful D).epic_of_rk ((len D).rk_monic mi.of_seq)
    have e' := e.seq hp
    rw [nat] at e'
    exact ((len_faithful D).monic_of_rk ((len D).rk_epic e'.of_seq)).isIso e'.of_seq

variable {K : Ac.{u}} [Tensor K]

/-- Every wire system has a full heart realizing its cuts; no interchange needed. -/
theorem WireSys.exists_porthole [HasRealizations.{u}] (S : WireSys K) :
    ∃ (D : Ac.{u}) (_ : Abel D) (_ : Measured D)
      (F : AF K D) (p : Porthole F) (e : S.Emb p.sys),
        p.W = 1 ∧ F.SubquotDense ∧ e.Surjective ∧ (S.Complete → LengthComplete D) := by
  obtain ⟨D, _, _, F, R, h⟩ := S.exists_measured_realization
  obtain ⟨T, ht⟩ := S.ten.exists_desc R.hom R.surj (by
    intro Y X a b he
    rw [R.inj he])
  have sb {X} (a : S.pred X) : (len D).sb (R.hom a) = rk a := h a
  have lenF (X : K) : len D (F X) = S.mass X :=
    ((len D).sb_top _).symm.trans
      ((congrArg (len D).sb R.hom.app_top.symm).trans (h _))
  let p : Porthole F :=
    { ten := T, W := 1, pos := one_pos, unit := (lenF _).trans S.mass_unit
      sz := by
        intro X a Y
        obtain ⟨a,rfl⟩ := R.surj a
        rw [lenF, div_one, sb]
        exact (congrArg (len D).sb (ht Y a).symm).trans ((sb _).trans (S.len_cyl _ _)) }
  let e : S.Emb p.sys :=
    ⟨R.hom, ht, by intro X a; exact (div_one _).trans (sb _)⟩
  exact ⟨D, _, _, F, p, e, rfl, R.dense, R.surj, fun _ => h.lengthComplete⟩

end OAI.NumberTheory.Langlands
