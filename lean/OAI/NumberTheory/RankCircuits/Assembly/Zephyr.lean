/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Halo
public import OAI.NumberTheory.RankCircuits.Pas.Seam

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq

section
omit [PlaceAPI]

/-- Slim band at macroscopic motion. -/
@[trop_unfold] def LeanBand (s : Slot) := s.Good gS ∧ s.ell ≺ 1

end

namespace Cab

variable {F : Cab z} {s : Slot}

theorem PAS.short (pas : F.PAS) (h : LeanBand s) : Short z.rankR (F.sky s) := by
  intro p q
  have t := pas.upper h.1 h.2 (ns_std p) (ns_std q)
  rw [show HParam.ρ (std z.rankR) (std p) (std q) = std (ρ z.rankR p q) by standardize; rfl,
    Scale.res_std] at t
  exact t


variable (F)

theorem orbit_shear (s) (p : HParam) (k) :
    F.orbit s (p.shear k) = F.move s (k * hsqrt s.a + p.θ * hsqrt s.a) p := by
  rw [orbit,show (p.shear k).θ = k + p.θ by standardize; exact add_comm ..,add_mul,
    move,F.lamp_shear]
  rfl

theorem sky_eq (s) (p : Param) :
    F.sky s p = view (F.glide s (std p.θ * hsqrt s.a)) (F.lamp s (std p)).unitPt := by
  rw [view_unitPt,sky,orbit,show HParam.θ (std p) = std p.θ by standardize; rfl]
  rfl

theorem sky_diag (h : s.Good gS) (p q : Param) (e : p.θ = q.θ) :
    HasSt ((F.sky s p).d (F.sky s q)) (ρ z.rankR p q) := by
  rw [sky_eq,sky_eq,e,Arena.Obj.Iso.d]
  have a := (F.beacon h).mirror (HParam.ns_dome _ (ns_std p)) (HParam.ns_dome _ (ns_std q))
  have b : hdist (HParam.dome z.E (std p)) (HParam.dome z.E (std q)) = std (ρ z.rankR p q) := by
    standardize
    rw [Panel.dist_eq,← Panel.dsq_chamber _ _ p.θ,e]
    nth_rw 1 [← e]
    rw [dsq_chamber,show Fintype.card (Dot z.E) = z.E.r by simp [Dot]]
    rfl
  rw [b,Scale.res_std] at a
  exact a


variable {F}

theorem PAS.ui (pas : F.PAS) (h : LeanBand s) (p q) : (F.sky s p).UI (F.sky s q) := by
  refine (pas.short h).ui ?_ p q
  intro x y e
  rw [sky_eq,sky_eq,e]
  have r := (F.beacon h.1).ui (HParam.ns_dome _ (ns_std x)) (HParam.ns_dome _ (ns_std y))
  exact ⟨fun a ha hb => by rw [Arena.Obj.Iso.tail]; exact r.pos ha hb,
    fun a ha hb => by rw [Arena.Obj.Iso.tail]; exact r.neg ha hb⟩

theorem PAS.glide (pas : F.PAS) (h : s.Good gS) (p : Param) (k : ℝ) :
    (view (F.glide s (std k * hsqrt s.a)) (F.sky s p)).d (F.sky s (p.shear k)) ≺ 1 := by
  rw [sky,view_unitPt,sky,show std (p.shear k) = HParam.shear (std p) (std k) by standardize; rfl,
    orbit_shear,orbit]
  rw [show HParam.θ (std p) = std p.θ by standardize; rfl]
  apply (show ∀ x : z.main.G.R, x ≺ₐ[z.main.G.res (Q 1300)] 1 → x ≺ 1 by intro x; trop only)
  exact pas.compose h (ns_std p) (by trop) (by trop)

theorem PAS.slides (pas : F.PAS) (h : s.Good gS) : TailSlip (F.sky s) := by
  intro p q k u
  let g := view (F.glide s (std k * hsqrt s.a))
  rw [← g.tail (F.sky s p)]
  apply AlmostEq.symm
  have d (x) : (g (F.sky s x)).d (F.sky s (x.shear k)) ≺ 1 := pas.glide h x k
  trop [d p,d q,Arena.Pt.abs_tail_sub (g (F.sky s p)) (g (F.sky s q))
    (F.sky s (p.shear k)) (F.sky s (q.shear k)) (z.main.G.ofReal u)]


/-- Calibration inputs. -/
structure Lit (F : Cab z) : Prop where
  pas : F.PAS
  lease : F.Lease
  gauges : F.Gauges
  coupons : F.Coupons

variable [SQ.Passage] [SQ.PassagePlus]

theorem Lit.rig (r : F.Lit) (h : Needle s) :
    Rig z.rankR (F.halo s) (voucher z s (z.main.X s).volumeUnit testCap) := by
  have k : LeanBand s := by trop [h.good]
  exact Cab.rig r.coupons r.gauges r.lease h (r.pas.short k) (r.pas.ui k)

theorem Lit.needle (r : F.Lit) (h : Needle s) : Sheet z.rankR (F.sky s) := by
  have k : LeanBand s := by trop [h.good]
  have e := F.halo_zero (show z.main.Live s by trop [k.1])
  rw [← e]
  refine (r.rig h).sheet 0 ?_ ?_
  · rw [e]; exact (r.pas.slides k.1).slip (r.pas.short k)
  · rw [e]; exact F.sky_diag k.1
