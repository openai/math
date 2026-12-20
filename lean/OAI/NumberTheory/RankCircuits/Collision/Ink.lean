/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Baton

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096

namespace Collision

theorem pass_fits (b : Bool) :
    Pas.Fits (zRot (baton b)) (iid lane) (pass b) := by
  unfold baton pass
  standardize
  intro i j h
  simpa [eq_comm,pairPerm] using h

@[simp] theorem pass_false : pass false = iid lane := by unfold pass; standardize; funext; simp

theorem fits_marker (b) (d q j ε) (h : 0 < j ∨ d.rank = true) :
    Pas.Fits (zRot (baton b)) (marker d q j ε) (marker d q j ε) := by
  intro i k hk
  refine marker_independent _ _ _ h _ _ _ _ ?_
  have h1 : k = pass b i := by simpa using pass_fits b i k hk
  rw [h1]; unfold pass; standardize; rfl

private theorem inf_square {S : NSA.Obj} [HIdx S] (x : HP S lane)
    (P : zMat lane) (h : P * P = 1) : hpInf x P * hpInf x P = 1 := by
  standardize with h
  rw [← x.infM_mul,h]
  exact x.vary_one

end Collision

namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

theorem batonZ_fit (b) (d q j ε) (h : 0 < j ∨ d.rank = true) :
    Pas.Fits (F.batonZ b) (F.word d q j ε) (F.word d q j ε) :=
  (fits_marker b d q j ε h).inf F.air.mix

theorem batonZ_ht (b) : zHt (F.batonZ b) = 0 :=
  le_antisymm ((zHt_inf _ _).trans_eq (zHt_rot _)) (zHt_nonneg _)


theorem batonZ_sq (b) : F.batonZ b * F.batonZ b = 1 := by
  have h := zRot_mul_inv (baton b)
  rw [show (baton b)⁻¹ = baton b by unfold baton; standardize; rfl] at h
  exact inf_square _ _ h

theorem batonMat_sq (b) : F.batonMat b * F.batonMat b = 1 := by
  rw [batonMat, ← z.hawser.map_mul, batonZ_sq, z.hawser.map_one]

theorem batonOk (b) : Dye.Ok z (F.batonMat b) :=
  ⟨z.hawser.ok _, le_antisymm ((z.hawser.ht _).trans_eq
    (by rw [F.batonZ_ht,zero_div])) (z.main.ht_nonneg _)⟩

theorem batonMat_false : F.batonMat false = 1 := by
  rw [batonMat,batonZ,show zRot (baton false) = 1 by
    unfold baton; standardize; ext; simp [pairPerm,Matrix.one_apply]]
  rw [show hpInf F.air.mix 1 = 1 by standardize; exact Port.vary_one _, z.hawser.map_one]

theorem ink_sq (χ) : F.ink χ * F.ink χ = 1 := by
  rw [ink,Dye.mul, F.batonMat_sq,Dye.one]

theorem ink_ready (χ) : z.main.ReadyPilot (F.ink χ) := by
  refine ⟨?_, ?_⟩
  · have h := F.batonOk (active χ)
    unfold ink
    trop only [z.main.priceB_le h.branch,h.branch_ht]
  · have e := F.ink_sq χ
    have h := z.main.finite
    standardize with e h
    intro σ
    have i := congrFun e σ

    simp only [Pi.mul_apply,Pi.one_apply] at i
    let := @Fintype.ofFinite _ h
    refine Function.Involutive.injective ?_
    intro v
    rw [Matrix.mulVec_mulVec,i]
    exact @Matrix.one_mulVec _ _ _ _ (Classical.typeDecidableEq _) _

theorem ink_clear : F.ink Window.clear = 1 := by
  rw [ink,active_clear,F.batonMat_false,Dye.one]

theorem twist_hom {s} (hs : z.main.Live s) (χ) :
    (F.twist χ s).hom = z.main.br s (F.ink χ) :=
  z.main.pilot_hom hs (F.ink_ready χ)

theorem twist_clear (s) : F.twist Window.clear s = 1 := by
  by_cases hs : z.main.Live s
  · apply Iso.hom_injective
    rw [F.twist_hom hs,F.ink_clear,z.main.br_one hs]
    rfl
  · simp [twist, Station.pilot,hs]

theorem twist_sq (χ s) : F.twist χ s * F.twist χ s = 1 := by
  by_cases hs : z.main.Live s
  · apply Iso.hom_injective
    change (F.twist χ s).hom.comp (F.twist χ s).hom = Hom.id _
    have c := (F.ink_ready χ).cheap
    rw [F.twist_hom hs, ← z.main.br_mul hs c c, F.ink_sq, z.main.br_one hs]
  · simp [twist, Station.pilot,hs]


end Assembly.Cab
end OAI.NumberTheory.RankCircuits
