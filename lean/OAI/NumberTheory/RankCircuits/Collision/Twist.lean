/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Tie
public import OAI.NumberTheory.RankCircuits.Collision.Ink
public import OAI.NumberTheory.RankCircuits.Collision.Dye.Adhere

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


omit [PlaceAPI] in
private theorem dye_comm {P : z.main.mat} {B : z.main.branch}
    (h : z.main.vert P * B = B * z.main.vert P) :
    dye z P * B = B * dye z P := by
  have f := z.main.finite
  standardize with f h
  let := @Fintype.ofFinite _ f
  let := (fun {I : Type} (_ : Finite I) => Classical.typeDecidableEq I) f
  funext σ
  simp only [Pi.mul_apply]
  split
  · exact congrFun h σ
  · exact (one_mul _).trans (mul_one _).symm

namespace Assembly.Cab
variable {s t : Slot} {ε : ℝˢ} {p : HParam}

theorem twist_commute (d q j) (hj : 0 < j ∨ d.rank = true)
    (he : Eps ε) (hs : z.main.Live s) (χ) :
    Commute (F.twist χ s) (F.mark d q j ε s) := by
  have safe := (F.word_load d q j ε he).safe_flag F.torch
  have a := (F.ink_ready χ).cheap
  have b := safe.cheap F.torch
  let u := uniform (F.torch.flag (F.word d q j ε))
  apply Iso.hom_injective
  change (F.twist χ s).hom.comp (F.torch.cold s u).hom = (F.torch.cold s u).hom.comp _
  rw [F.twist_hom hs, F.torch.cold_hom hs safe,
    ← z.main.br_mul hs a b, ← z.main.br_mul hs b a]
  exact congrArg _ (dye_comm
    (F.torch.branch_hawser _ u u ((F.batonZ_fit (active χ) d q j ε hj).harmonic_flag F.torch)))


theorem twist_across {f : z.main.X s ⟶ₕ z.main.X t} (l : CabinLink z f) (χ) :
    Across f (F.twist χ s) (F.twist χ t) :=
  l.pilot _

theorem twist_bill (k : SQ.Setup z.main) (hs : s.Mod z.main.u) (χ) :
    (k.body s 0).Budget z.main.u (k.body s 0) (F.twist χ s).hom (6*z.main.tax s) := by
  rw [F.twist_hom (by trop)]
  exact (F.batonOk _).bill k hs

private theorem vert_lamp (hs : s.Good gS) (hp : NS p) (b t) :
    (z.main.ver s (F.batonMat b)).image ((F.lamp s p).cut t) ⊆ₐ[gS] (F.lamp s p).cut t := by
  refine ((F.dawn_ret hp).spectator (s := s) (by trop) _ ?_ t).weaken_eye (by trop)
  refine (show ∀ x : ℝˢ, x = 0 → pin.Mod (x / z.main.n) by intro x; trop only) _ ?_
  have ff : HFinite z.Spect := inferInstance
  have hm := F.batonZ_ht b
  standardize with ff hm
  let := @Fintype.ofFinite _ ff
  apply le_antisymm ((integral_icast _ _).rowPrice_le.trans ?_) (rowPrice_nonneg _)
  exact le_of_eq ((icast_zHeight ..).trans hm)

variable [SQ.Passage]

lemma twist_lamp (hs : s.Good gS) (hp : NS p) (χ t) :
    (F.twist χ s).hom.image ((F.lamp s p).cut t) ⊆ₐ[gS] (F.lamp s p).cut t := by
  rw [F.twist_hom (by trop)]
  exact (F.batonOk _).sticks (F.dawn_ret hp) hs t (vert_lamp F hs hp _ t)


lemma twist_hears (h : Spot ε p s) (χ) :
    Hears gS (F.base ε p s) (F.twist χ s).hom (F.base ε p s) := by
  rw [F.base_eq h.eps]
  have fits : (F.lamp s p).Fits gS := dawn_fits (F.dawn_ret h.ns) s
  exact (hears_of_cut (by trop) fits fits
    (fun t => (F.twist_lamp h.good h.ns χ t).tiny)).scale h.eps.2.2

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
