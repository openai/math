/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees Foam

namespace Square.Curve.Bundle.Budget

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable {X : C.Obj} {X' : HPrime → H.Obj}

variable [C.Compact] [W.Graded] {σ : Scale} {a : W.Bundle X X'}
variable {u : X.Aut} {c : ℝˢ}

theorem dg_aut_lower (h : a.Budget σ a u.hom c)
    {F : X.Flag} {A} (box : F.box A) (nn : 0 ≤ A) (m : σ.Mod A) :
    (a.dg F).val ≤ₐ[σ.v] a.dg (u.move F) + 2*A*c := by
  have p := a.dg_move a u box (by cash only [nn]) t.fast
    (by trop only [h.1, m]) (by trop only [h.1, m])
  foam only [h.1,m] at p
  xtrop only [p, h.1, h.2, m, nn]

theorem dg_aut (h : a.Budget σ a u.hom c)
    {F : X.Flag} {A} (box : F.box A) (nn : 0 ≤ A) (m : σ.Mod A) :
    |(a.dg (u.move F)).val - a.dg F| ≤ₐ[σ.v] 2*A*c := by
  have p := h.inv_aut.dg_aut_lower (box.move u) nn m
  rw [Iso.move_inv_move] at p
  trop only [h.dg_aut_lower box nn m, p]

end Square.Curve.Bundle.Budget

theorem SQ.fits_move_iff {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} (u : X ≃ₕ Y) (F : X.Flag) :
    (u.move F).Fits g ↔ F.Fits g := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← u.symm_move_move F]
  exact h.map _

namespace SQ.Setup

variable {z : Station} (k : Setup z) {s : Slot}

variable {A : z.mat} {u : k.space.Aut} {v : (z.X s).Aut}

theorem height_ver (ha : k.J.Mod (z.price A)) (hu : u.hom = z.ver k.B A)
    {F} (box : Flag.Fits F k.J) :
    k.height (u.move F) =ₐ[z.G.res k.J.v] k.height F := by
  obtain ⟨a,nn,m,b⟩ := box.bound
  have p := k.global_ver ha
  rw [←hu] at p
  unfold height
  foam only
  xtrop only [p.dg_aut b nn m]

theorem fixedFlag_ver_iff (ha : k.J.Mod (z.price A)) (hu : u.hom = z.ver k.B A) (F) :
    k.FixedFlag (u.move F) ↔ k.FixedFlag F := by
  have b := fits_move_iff (g := k.f) u F
  exact ⟨fun h => ⟨b.mp h.fits, fun t => (k.fixed_ver_iff ha hu _).mp (h.cut t)⟩,
    fun h => ⟨b.mpr h.fits, fun t => (k.fixed_ver_iff ha hu _).mpr (h.cut t)⟩⟩

theorem cleanFlag_ver_iff (ha : k.f.Mod (z.price A)) (hu : u.hom = z.ver k.B A) (C F) :
    k.CleanFlag C (u.move F) ↔ k.CleanFlag C F := by
  have b := fits_move_iff (g := k.f) u F
  exact ⟨fun h => ⟨b.mp h.fits, fun t => (k.clean_ver_iff ha hu _).mp (h.cut t)⟩,
    fun h => ⟨b.mpr h.fits, fun t => (k.clean_ver_iff ha hu _).mpr (h.cut t)⟩⟩

theorem paidFlag_ver_iff (hs : s.Good k.f) (ha : k.f.Mod (z.price A)) (hv : v.hom = z.ver s A)
    (U) : k.PaidFlag s (v.move U) ↔ k.PaidFlag s U := by
  have b := fits_move_iff (g := k.f) v U
  exact ⟨fun h => ⟨b.mp h.fits, fun t => (k.paid_ver_iff hs ha hv _).mp (h.cut t)⟩,
    fun h => ⟨b.mpr h.fits, fun t => (k.paid_ver_iff hs ha hv _).mpr (h.cut t)⟩⟩

theorem portrait_ver_iff [Soundness] (hs : s.Good k.f) (ha : k.f.Mod (z.price A))
    (hu : u.hom = z.ver k.B A) (hv : v.hom = z.ver s A) (F U) :
    k.Portrait s (u.move F) (v.move U) ↔ k.Portrait s F U := by
  have a := fits_move_iff (g := k.f) u F
  have b := fits_move_iff (g := k.f) v U
  have p := k.depicts_ver_iff hs ha hu hv
  exact ⟨fun h => ⟨a.mp h.globalFits, b.mp h.fits, fun t => (p _ _).mp (h.cut t)⟩,
    fun h => ⟨a.mpr h.globalFits, b.mpr h.fits, fun t => (p _ _).mpr (h.cut t)⟩⟩

end SQ.Setup

end OAI.NumberTheory.RankCircuits
