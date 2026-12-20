module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Knots

/-!
# Motions of pages and Frobenius

General field transport criteria; the coupled motion with Frobenius
power-law on the canonical residue field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page

variable {A E : Page q} {a : CX}

lemma diag_res (A : Page q) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ A.K, σ c = c) :
    UnitHat.res A.M (cyclC σ) = 1 := by
  rw [FieldChart.cyclC_res, FieldChart.cyc_fixed A.roots h]

lemma diag_mem (A : Page q) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ A.K, σ c = c) :
    (Duo.diag cyclC σ).ga ∈ (Level.full A.M).ga := by
  rw [Duo.diag_ga,Level.ig_mem_ga,Level.mem_full,KA.res_diagA,A.diag_res h,map_one]

variable [FiberAPI]

lemma fixed (A : Page q) {x} :
    x ∈ A.F ↔ ∀ a : CX, a.ga ∈ (Level.full A.M).ga →
      (∀ c ∈ A.K, a.base c = c) → a • x = x :=
  ⟨fun hx _ => fiber_fixed (A.mem_F.mp hx),
   fun h => A.mem_F.mpr ⟨full_iff.mpr (fun b m e => h b m (by rw [e]; intros; rfl)),
     based_iff.mpr fun _ k => h _ (A.diag_mem k) k⟩⟩

lemma sends_page (h : ∀ g ∈ (Level.full E.M).ga,
      a.ga⁻¹ * g * a.ga ∈ (Level.full A.M).ga)
    (k : ∀ c ∈ A.K, a.base c ∈ E.K) :
    Sends a A.F E.F := by
  intro x hx
  refine E.fixed.mpr fun b d f => ?_
  rw [← inv_smul_eq_iff, ← mul_smul,← mul_smul]
  refine A.fixed.mp hx _ (h _ d) (fun c hc => ?_)
  change a.base.symm (b.base (a.base c)) = c
  rw [f _ (k _ hc),AlgEquiv.symm_apply_apply]

end Page

/-- Lift a link with local Galois coordinate to an actual motion. -/
def gust (a : CV) (τ : GLoc q) (e : a.base = North.loc q τ) : CX :=
  ⟨a.ga,rise q τ,by rw [a.eqn,e,← resC_rise]; rfl⟩

lemma gust_cv (a : CV) (τ : GLoc q) (e) :
    cxCV (gust a τ e) = a :=
  Duo.ext rfl ((resC_rise q τ).trans e.symm)

lemma gust_mem (a : CV) (τ : GLoc q) (e) :
    gust a τ e ∈ harbor q := mem_harbor.mpr ⟨τ,rfl⟩

/-- Coupled Frobenius motion. -/
def dawn (q : Primes) : CX := gust (Glacier.skid q) (Glacier.glide q) rfl

lemma dawn_mem (q) : dawn q ∈ harbor q := gust_mem ..

lemma dawn_ga (q) :
    (dawn q).ga = hereG q (GL2.diagA (uniformizer q)⁻¹) := by
  rw [map_inv,map_inv]; rfl

namespace Dawn

lemma cst (q : Primes) (c) (h : v q c ≤ 1) :
    v q ((dawn q).base c - c ^ q.val) < 1 := by
  have k : v q ((dawn q).base c) ≤ 1 := (v_rise ..).trans_le h
  rw [← rem_eq_iff _ k (by mist only [h])]
  change rem q (rise q _ _) = _
  rw [rem_pow, rem_rise,(air_eq_drift q).mpr (Glacier.glide_froben q),drift_apply]

variable [FiberAPI]

lemma glow_same (q) (x) : glow q (dawn q • x) = glow q x := by
  rw [glow_eq]
  exact gauss_froben (reduces q).nonarch (dawn_ga q) (v_rise _ _) _

lemma power {x} (h : glow q x ≤ 1) :
    glow q (dawn q • x - x ^ q.val) < 1 := by
  rw [glow_eq] at *
  exact residue_froben (reduces q) (dawn_ga q) (v_rise _ _) (cst q) h

lemma iter {x} (h : glow q x ≤ 1) (n : ℕ) :
    glow q (dawn q ^ n • x - x ^ (q.val ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,pow_succ,pow_mul]
    have a := power (show glow q (x ^ (q.val ^ n)) ≤ 1 by mist only [h])
    have b := glow_same q (dawn q ^ n • x - x ^ (q.val ^ n))
    rw [smul_sub] at b
    rw [← sub_add_sub_cancel _ (dawn q • (x ^ (q.val ^ n)))]
    mist only [a,b,ih]

end Dawn
end OAI.NumberTheory.RankCircuits.XL.Fiber
