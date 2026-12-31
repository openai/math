module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Grades
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Velocity
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Schur

/-!
# The on-grade uncharged slide
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}

/-- A grade with an admissible vertical test. -/
structure Play (G : FlagChain L n) (Y : M.Sq ι) (A : ℝ) : Prop extends K.Laws where
  bounds : K.Bounded A
  fly : K.Flying A
  reg : K.regular G
  pd : M.PD Y
  fin : K.variance G Y ≠ ∞

variable (G : FlagChain L n) (Y : M.Sq ι)

def vel (x) (i) := M.pace (K.mean G i) Y x

def m (i) := M.bill (K.mean G i)

def budget (x : M.Probe ι) : ℝ :=
  M.a ^ 2 * (K.variance G Y).toReal - 2 * M.a * K.deficit G (M.square x) Y

variable {K G Y} {A : ℝ}

/-- Linear Euler test at a fixed input. -/
def Laws.eform (l : K.Laws) (Y : M.Sq ι) : M.Sq ι →ₗ[ℝ] ℝ where
  toFun X := K.e X Y
  map_add' X Z := by rw [l.e_sym, l.e_add, l.e_sym X Y, l.e_sym Z Y]
  map_smul' r X := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [l.e_sym, l.e_smul, l.e_sym]

namespace Play

variable (P : K.Play G Y A)
include P

def mixed (P : K.Play G Y A) := M.probeForm (P.toLaws.eform Y)

variable [CutOK L]

abbrev ends := P.toLaws.hends P.reg

abbrev horiz (x) := piece G (K.h x) (P.ends x)

lemma means (x i) : (P.horiz x i).total = G.mass i * K.m G i x x :=
  ((P.reg.piece (P.toLaws.hon x) i).total).trans (K.total_eq ..)

def vert := (P.toLaws.fits P.pd).choose

omit [CutOK L] in
lemma vert_fits : Fits K.reg (K.d Y) P.vert := (P.toLaws.fits P.pd).choose_spec

abbrev vends := P.reg.ends P.vert_fits.toOn

abbrev base := piece G P.vert P.vends

lemma fit (i) : Fits (K.rc G i) (K.cell G Y i) (P.base i) :=
  P.reg.fit P.vert_fits i

lemma finite (i) : FiniteFuel (K.rc G i) (K.cell G Y i) :=
  ⟨(P.fit i).isRaw, (P.reg.variance_finite P.vert_fits.toOn).mp P.fin i⟩

lemma finite_base (i) : (P.base i).energy ≠ ∞ := by
  rw [(P.fit i).energy]
  exact (P.finite i).ne

lemma av (i) : (P.base i).total = G.mass i * K.slope G Y i :=
  (P.fit i).total.trans (K.total_eq ..)

lemma residual_eq :
    residual G P.vert P.vends (K.slope G Y) = (K.variance G Y).toReal := by
  rw [P.reg.variance_real P.vert_fits.toOn P.fin, Slide.residual]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ≥0∞ =>
    z.toReal - G.mass i * K.slope G Y i ^ 2) (P.fit i).energy)

lemma cert :
    Certificate (K.W G) (fun v => M.fee Y v v) (fun x => P.mixed x x)
      (fun i => (P.base i).total) (fun i => (P.base i).profit) A := by
  convert! P.fly G P.reg Y P.pd 0 le_rfl (fun _ => ⊥) (fun _ => P.reg _) using 1
  · exact funext (fun i => (P.fit i).total)
  · funext i
    simp [call]
    exact (P.fit i).profit
  · funext x p q i s; simp [penalty, pinPenalty]

variable [Theorem.{0,0,0}]

omit P [Theorem] in
private lemma rescale {a e v w : ℝ} (ha : 0 < a)
    (h : e + (a⁻¹/2)*v ≤ w/(2*a⁻¹)) :
    v ≤ a^2*w - 2*a*e := by
  field_simp at h
  linarith only [h]

lemma weak {x} (hx : M.PD (Y - M.square x)) : K.Weak G Y x := by
  obtain ⟨hf, h⟩ := Theorem.bound G K.h G P.vert P.ends P.vends (fun _ => rfl)
    (K.m G) (K.slope G Y) P.means P.av P.finite_base (M.fee Y) P.mixed A
    P.bounds.nonneg P.bounds.pos P.bounds.neg P.cert x
  have hv := (P.toLaws.hvar_finite P.reg x).mpr hf
  rw [weak_iff, P.toLaws.hvar_real P.reg x hv]
  refine ⟨hv, rescale M.a_pos ?_⟩
  rw [← P.residual_eq]
  convert! h (K.vel G Y x) M.a⁻¹ (inv_pos.mpr M.a_pos)
    ((inv_mul_le_one₀ M.a_pos).mpr (P.pd.fee_le hx.psd)) using 2
  rw [deficit, paid, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (fun z => K.e (M.square x) Y + z)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_neg]
  exact congrArg _ (P.pd.euler_pace (K.mean G i) x).symm

lemma budget_nonneg {x} (hx : M.PD (Y - M.square x)) :
    0 ≤ K.budget G Y x :=
  ENNReal.toReal_nonneg.trans (weak_iff.mp (P.weak hx)).2

omit [Theorem] in
lemma cost_eq (z) (hz : K.hvar G z ≠ ∞) (g) :
    Slide.cost G (K.h z) (P.ends z) g =
      (K.hvar G z).toReal + ∑ i, G.mass i * (K.slope G (M.square z) i - g i)^2 := by
  rw [P.toLaws.hvar_real P.reg z hz, Slide.cost, Slide.residual, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : (piece G (K.h z) (P.ends z) i).total =
      G.mass i * K.slope G (M.square z) i := P.means z i
  rw [e]
  ring

open scoped ModeAlg.BlockNorm
open Filter Topology

omit [Theorem] [CutOK L] in
lemma budget_cont :
    Continuous (K.budget G Y) := by
  have h : Continuous (fun X => K.e X Y) :=
    (P.toLaws.eform Y).continuous_of_finiteDimensional
  have hh (i) : Continuous (fun X => M.cost (K.mean G i) X Y) := by
    simp_rw [M.cost_comm _ _ Y]
    exact (M.costPairing _ Y).continuous_of_finiteDimensional
  have hd : Continuous (fun X => K.deficit G X Y) :=
    h.sub (continuous_finsetSum _ (fun i _ => continuous_const.mul (hh i)))
  exact continuous_const.sub (continuous_const.mul (hd.comp M.continuous_square))

lemma avg {x} (hx : M.PD (Y - M.square x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, (∀ i, (P.horiz z i).energy ≠ ∞) ∧
      Slide.cost G (K.h z) (P.ends z) (K.slope G (M.square x)) ≤ K.budget G Y x + ε := by
  let s z i := K.slope G (M.square z) i
  let b z := K.budget G Y z + ∑ i, G.mass i * (s z i - s x i)^2
  have hs (i) : Continuous (fun z => s z i) :=
    (M.eval _).continuous_of_finiteDimensional.comp M.continuous_square
  have hb : Continuous b := P.budget_cont.add (continuous_finsetSum _
    (fun i _ => continuous_const.mul (((hs i).sub continuous_const).pow _)))
  have hcost := (hb.tendsto x).eventually
    (gt_mem_nhds (show b x < K.budget G Y x + ε by simpa [b]))
  have hc : Continuous (fun x => Y - M.square x) := continuous_const.sub M.continuous_square
  filter_upwards [hcost, (hc.tendsto x).eventually hx.near] with z hbound hz
  obtain ⟨hf, h⟩ := weak_iff.mp (P.weak (hz (P.pd.hermitian.sub (M.hermitian_square _))))
  refine ⟨(P.toLaws.hvar_finite P.reg _).mp hf, ?_⟩
  rw [P.cost_eq z hf]
  exact le_trans (add_le_add h le_rfl) (le_of_lt hbound)

end Play
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
