module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMark
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPowerPaths

/-!
# Matching expansions
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site LaurentSeries L.Base

variable {B : L.Base} {A : Cover B.line}

-- From L.WholeProof (private there)

variable (B) in
lemma denom_ne (x : B.plane) :
    B.line.d.eval₂ (algebraMap ℚ ℂ) x ≠ 0 :=
  mt (B.line.mem_poles ..).mpr x.prop

variable (B) in
abbrev evalB (x : B.plane) : Sol (algebraMap ℚ ℂ) B.line.R :=
  B.line.eval _ x (denom_ne B x).isUnit

variable (B) in
lemma coeff_arch (x : B.plane) (hx : ‖(x:ℂ)‖ < B.cuspR) (a : B.line.R) :
    HasSumAt (mapHom (algebraMap ℚ ℂ) (algebraMap B.line.R ℚ⸨X⸩ a))
      x ((evalB B x) a) := by
  let f := (mapHom (algebraMap ℚ ℂ)).comp (algebraMap B.line.R ℚ⸨X⸩)
  let p := algebraMap ℚ[X] B.line.R
  let φ (q : ℚ[X]) (z : ℂ) := q.eval₂ (algebraMap ℚ ℂ) z
  have hp (q : ℚ[X]) :
      LaurentSeries.Represents (f (p q)) B.cuspR (φ q) := by
    intro z _ _
    rw [show φ q z = (q.map (algebraMap ℚ ℂ)).eval z from (eval_map ..).symm]
    unfold f p
    rw [RingHom.comp_apply, B.line.cusp_poly]
    have he : PowerSeries.map (algebraMap ℚ ℂ) q = ↑(q.map (algebraMap ℚ ℂ)) := by
      ext
      rw [PowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]
    rw [algebraMap_hahnSeries_apply, mapHom_coe, he]
    exact HasSumAt.polynomial ..

  obtain ⟨n,q,h⟩ := IsLocalization.Away.surj B.line.d a
  let r := B.line.d ^ n
  have he : a * p r = p q := by simpa only [r, map_pow] using h
  have hr : IsUnit (p r) := by simpa only [r, map_pow] using B.line.d_unit.pow n
  have hn (z : ℂ) (hz : z ∈ punctured B.cuspR) : φ r z ≠ 0 := by
    unfold φ r
    rw [eval₂_pow]
    exact pow_ne_zero _ (denom_ne B ⟨z, B.plane_of_cusp (norm_pos_iff.mpr hz.1) hz.2.le⟩)
  have hf : f a = f (p q) * (f (p r))⁻¹ := by
    rw [← he, map_mul, mul_assoc, mul_inv_cancel₀ (hr.map f).ne_zero, mul_one]
  have hg (w) : (evalB B x) (p w) = φ w x := by rw [evalB, Line.sol_poly, Line.eval_t]
  have ha : (evalB B x) a = φ q x * (φ r x)⁻¹ := by
    rw [← hg, ← hg, ← he, map_mul, mul_assoc,
      mul_inv_cancel₀ (hr.map ((evalB B x))).ne_zero, mul_one]
  change HasSumAt (f a) x _
  rw [hf, ha]
  exact ((hp q).mul ((hp r).inv hn)) (B.ne_zero x) hx


/-- The series sums to the given function on cusp paths sufficiently near zero. -/
def Calibrates (s : ℚ⸨X⸩) (f : Route B → ℂ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ r, ‖r.z‖ < d → LocalPath r.path →
    HasSumAt (mapHom qc s) r.z (f r)

namespace Calibrates

variable {s t : ℚ⸨X⸩} {f g : Route B → ℂ}

lemma congr (h : Calibrates s f) (e : ∀ r, f r = g r) : Calibrates s g :=
  funext e ▸ h

lemma unique (h : Calibrates s f) (k : Calibrates t f) : s = t := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  have z : (mapHom qc s - mapHom qc t).Represents
      (min B.cuspR (min d e)) (fun _ => 0) := by
    intro w hw m
    obtain ⟨m,r⟩ := lt_min_iff.mp m
    let x : B.plane := ⟨w,B.plane_of_cusp (norm_pos_iff.mpr hw) m.le⟩
    obtain ⟨p,l⟩ := exists_inCusp (x := x) m
    let R : Route B := ⟨x,.mk p⟩
    have := (h R (lt_min_iff.mp r).1 l.localPath).sub
      (k R (lt_min_iff.mp r).2 l.localPath)
    rwa [sub_self] at this
  exact mapHom_injective (qc).injective
    (sub_eq_zero.mp (z.unique .zero (lt_min B.cuspR_pos (lt_min hd he))))

lemma add (h : Calibrates s f) (k : Calibrates t g) : Calibrates (s+t) (f+g) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨_,lt_min hd he,fun r m p => ?_⟩
  rw [_root_.map_add]
  exact (h r (lt_min_iff.mp m).1 p).add (k r (lt_min_iff.mp m).2 p)

lemma mul (h : Calibrates s f) (k : Calibrates t g) : Calibrates (s*t) (f*g) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨_,lt_min hd he,fun r m p => ?_⟩
  rw [_root_.map_mul]
  exact (h r (lt_min_iff.mp m).1 p).mul (k r (lt_min_iff.mp m).2 p) (B.ne_zero r.x)

lemma scalar (a : B.line.R) :
    Calibrates (algebraMap B.line.R ℚ⸨X⸩ a)
      (fun r : Route B => ((cx B r.x).geo.rv a : ℂ)) :=
  ⟨_, B.cuspR_pos, fun r m _ => by dsimp only; rw [TracePt.rv_geo]; exact coeff_arch B r.x m a⟩

end Calibrates

variable [EtaleAnFacts]

def readsAt (seed : AnchorFiber B A) (a : A) (r : Route B) : ℂ :=
  (walk B r.path).trSol seed a

variable {seed : AnchorFiber B A} {s : CuspPoint B A}

omit [EtaleAnFacts] in
lemma calibrates_iff (s : ℚ⸨X⸩) (f : Route B → ℂ) :
    (∃ d : ℝ, 0 < d ∧ ∀ x : B.plane, ‖(x : ℂ)‖ < d →
      ∀ p : Path B.anchor x, B.InCusp p →
      HasSum (fun l => (s.coeff l : ℂ) * (x : ℂ)^l) (f ⟨x,.mk p⟩)) ↔
    Calibrates s f := by
  constructor
  · rintro ⟨d,hd,k⟩
    refine ⟨_,hd,?_⟩
    rintro ⟨x,p⟩ m hp
    change LocalPath p at hp
    obtain ⟨q,rfl,l⟩ := hp
    exact (hasSumAt_mapHom qc s).mpr (k x m q l)
  · rintro ⟨d,hd,k⟩
    exact ⟨_,hd,fun x m p l => (hasSumAt_mapHom qc s).mp (k ⟨x,.mk p⟩ m l.localPath)⟩

lemma matches_iff :
    Matches B seed s ↔ ∀ a, Calibrates (s a) (readsAt seed a) :=
  forall_congr' fun a => calibrates_iff (s a) (readsAt seed a)

lemma Matches.unique {t} (h : Matches B seed s) (k : Matches B seed t) :
    s = t :=
  AlgHom.ext (fun a => (matches_iff.mp h a).unique (matches_iff.mp k a))

lemma Matches.comp {D : Cover B.line} (h : Matches B seed s)
    (f : D →ₐ[B.line.R] A) :
    Matches B (seed.comp f) (s.comp f) := by
  refine matches_iff.mpr fun a => (matches_iff.mp h (f a)).congr (fun r => ?_)
  unfold readsAt
  rw [FPath.trSol_comp]
  rfl

structure Bright (seed : AnchorFiber B A) (s : CuspPoint B A) : Prop where
  matches_seed : Matches B seed s
  denom (a) : HasDenom (s a)

lemma Bright.comp {D : Cover B.line} (h : Bright seed s)
    (f : D →ₐ[B.line.R] A) :
    Bright (seed.comp f) (s.comp f) :=
  ⟨h.matches_seed.comp _, fun _ => h.denom _⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
