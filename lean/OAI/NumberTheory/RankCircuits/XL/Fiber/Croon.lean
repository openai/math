module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Spires
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Cleat

/-!
# Motion over inertia

We separate off the pure coefficient action (`croon`).
Record action at knots. Also upper unipotent toolkit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

/-- Pure coefficient action, diagonal pair. -/
def croon (q) : GLoc q →* CX :=
  (Duo.diag cyclC).comp (rise q)

lemma croon_base (τ : GLoc q) : (croon q τ).base = rise q τ := rfl

lemma croon_mem (τ : GLoc q) : croon q τ ∈ harbor q :=
  mem_harbor.mpr ⟨τ,rfl⟩

lemma croon_ga {τ : GLoc q} (h : τ ∈ inertia q) :
    (croon q τ).ga = hereK q (mirror q τ) := by
  change (Duo.diag cyclC (rise q τ)).ga = _
  rw [Duo.diag_ga]
  change ig (KA.diagA (cyclHat (resC (rise q τ)))) = _
  rw [resC_rise, Glacier.inertia_cyclHat h,← ig_single]
  congr 1
  funext l
  by_cases e : l = q
  · subst l; simp [mirror]
  simp [e]

lemma croon_cv {τ : GLoc q} (h : τ ∈ inertia q) :
    cxCV (croon q τ) = Glacier.bow q τ h :=
  Duo.ext (croon_ga h) (resC_rise ..)

/-- Integral motion matched with inertia. -/
structure Verse (a : CX) (τ : GLoc q) (k : Kq q) : Prop where
  inert : τ ∈ inertia q
  base : a.base = rise q τ
  ga : a.ga = hereK q k

variable {a : CX} {τ : GLoc q} {k : Kq q}

lemma croon_verse (h : τ ∈ inertia q) : Verse (croon q τ) τ (mirror q τ) :=
  ⟨h,rfl,croon_ga h⟩

lemma Verse.make (h : τ ∈ inertia q) (e : k.det = cycl q (North.loc q τ)) :
    ∃ a, Verse a τ k ∧ cxCV a = Glacier.tie q τ h k e :=
  ⟨gust _ τ rfl, ⟨h,rfl,rfl⟩, gust_cv (Glacier.tie q τ h k e) τ rfl⟩

lemma Verse.inv (h : Verse a τ k) : Verse a⁻¹ τ⁻¹ k⁻¹ :=
  ⟨inv_mem h.inert,by rw [map_inv, Duo.inv_base,h.base],by rw [map_inv,Duo.inv_ga,h.ga]⟩

lemma Verse.mem (h : Verse a τ k) : a ∈ harbor q :=
  mem_harbor.mpr ⟨τ,h.base.symm⟩

lemma Verse.factor (h : Verse a τ k) :
    ∃ g : Reel q, a = helm g * croon q τ := by
  let b := a * (croon q τ)⁻¹
  have z : b.base = 1 := by simp [b,croon_base,h.base]
  let l := k * (mirror q τ)⁻¹
  have t : b.ga = hereK q l := by simp [b,h.ga,croon_ga h.inert,l]
  have e : dpos (hereK q l) = 1 := by rw [← t,b.eqn,z,map_one]
  have d : l.det = 1 := by
    rw [dpos_hereK] at e
    simpa using congrFun e q
  exact ⟨⟨l,d⟩,mul_inv_eq_iff_eq_mul.mp (show b = _ from Duo.ext t z)⟩

variable [FiberAPI]

lemma croon_small (h : τ ∈ inertia q) {x} (b : glow q x ≤ 1) :
    glow q (croon q τ • x - x) < 1 := by
  rw [glow_eq] at *
  refine residue_inertia (v_nonarch q) (v_rise _ _) (fun c u => ?_) b
  rw [← rem_eq_iff _ ((v_rise ..).trans_le u) u,rem_inertia q h]

namespace Verse

variable (h : Verse a τ k)
include h

lemma keeps (A : Page q) : Sends a A.F A.F :=
  fun _ => A.keep ⟨_,(ig_single ..).trans h.ga.symm⟩ (by rw [h.base]; exact A.inert h.inert)

lemma peg (A : Page q) (T) :
    a • A.peg T = A.peg (act k T) := by
  rw [A.peg_act (h.ga.trans (ig_single ..).symm),KA.single_self]
  rw [Level.single_mem_ka,Level.full_of_not_dvd (tame_plinth q)]
  trivial

variable {A : Page q} {x : A.Point} (z : x.Knot)
include z

lemma knot : Sends a x.R x.R := by
  obtain ⟨g,e⟩ := h.factor
  rw [e]
  refine (z.spin g).mul
    (z.clear.by_power (croon_mem τ) ((croon_verse h.inert).keeps A)
      le_rfl (z.on (mast q)) one_ne_zero (k := 1) ?_)
  intro f m
  rw [pow_one,pow_one]
  exact croon_small h.inert (x.cuts.bound (z.on (mast q)) m)

lemma echo : Echo a x.R x.m := by
  intro f m
  obtain ⟨c,s,_,e⟩ := x.residue m
  have b := (h.knot z).m h.mem e
  rw [smul_sub,smul_constX,h.base,rise_fix q h.inert s] at b
  silk

end Verse

/-- Full determinant-one motion supported at q. -/
abbrev FullReel (q) := ↥(det.ker : Subgroup (Gq q))

def stride : FullReel q →* CX where
  toFun g := ⟨hereG q g.1,1,by rw [map_one, Glacier.dpos_local q g.property]⟩
  map_one' := Duo.ext (map_one _) rfl
  map_mul' _ _ := Duo.ext (map_mul (hereG q) _ _) (mul_one _).symm

omit [FiberAPI] in
lemma stride_mem (g : FullReel q) : stride g ∈ harbor q := harbor_base rfl

omit [FiberAPI] in
lemma stride_cv (g : FullReel q) :
    cxCV (stride g) = Glacier.slot q g.1 g.2 := Duo.ext rfl (map_one resC)

def leeward (x : ℚ_[q]) := stride (q := q) ⟨_,det_upper x⟩

omit [FiberAPI] in
lemma leeward_mem (x : ℚ_[q]) : leeward x ∈ harbor q := stride_mem _

lemma leeward_small (x : ℚ_[q]) {f} (b : glow q f ≤ 1) :
    glow q (leeward x • f - f) < 1 := by
  rw [glow_eq] at *
  exact residue_upper (reduces q) (t := x) rfl rfl b

-- Generation.
omit [FiberAPI] in
lemma stride_induct (P : CX → Prop)
    (k : ∀ g : Reel q, P (helm g))
    (u : ∀ x : ℚ_[q], P (leeward x))
    (mul : ∀ ⦃a b⦄, P a → P b → P (a*b)) (g : FullReel q) :
    P (stride g) := by
  have low (x : ℚ_[q]) : P (stride (q := q) ⟨_,det_lower x⟩) := by
    let t := Reel.turn (q := q)
    suffices stride (q := q) ⟨_,det_lower x⟩ = helm t * leeward (-x) * helm t⁻¹ from
      this ▸ mul (mul (k _) (u _)) (k _)
    rw [map_inv,eq_mul_inv_iff_mul_eq]
    refine Duo.ext ?_ ((one_mul _).trans (one_mul _).symm)
    have e : (helm t).ga = hereG q turn := by
      rw [helm_ga,← hereG_kin]
      exact congrArg _ (kin_turn _)
    rw [Duo.mul_ga,Duo.mul_ga,e]
    change hereG q (lower x) * _ = _ * hereG q (upper (-x))
    rw [← map_mul,← map_mul,turn_mul_upper,neg_neg]
  obtain ⟨w,x,y,z,e⟩ := factor_SL _ g.property
  rw [show g = (⟨_,det_lower w⟩ : FullReel q) *
    ((⟨_,det_upper x⟩ : FullReel q) * ⟨_,det_lower y⟩ * ⟨_,det_upper z⟩)
    from Subtype.ext e, map_mul,map_mul,map_mul]
  exact mul (low w) (mul (mul (u x) (low y)) (u z))

end OAI.NumberTheory.RankCircuits.XL.Fiber
