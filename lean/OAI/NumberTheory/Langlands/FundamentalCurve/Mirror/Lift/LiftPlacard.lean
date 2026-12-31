module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Interior
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradePacket
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootSheet

/-!
# Shifting a regular placard

Change of all sector prices by a common additive slope g. On packets,
this is a charge at top with supported tail. Adjust the axes until
the charge is allowed; arbitrary axial shifts work by expanding the
rectangle and removing quadratic slack.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

namespace Lift
open Entangle Packet
open scoped Matrix.Norms.Elementwise

section

variable {L α : Type*} [CompleteLattice L] [Ranked L] [Fintype α]
variable {P : Packet L α} {p : L → Prop}

private lemma swap (T : Packet L α) (x y : L) (u v : Lor α) :
    (T.one x u).one y v = (T.one y v).one x u := by
  apply Packet.ext
  · funext z
    simp only [one]
    abel
  · simp only [one,dot,Lor.pair_add,Lor.pair_smul,inf_comm x y]
    rw [Lor.sym u v]
    ring

private lemma unreach (v : Lor α) (ok : L → Lor α → Prop) (T)
    (h : (P.one ⊤ v).Reach ok T) :
    ∃ S, P.Reach ok S ∧ T = S.one ⊤ v := by
  induction h with
  | refl => exact ⟨P,.refl,rfl⟩
  | one _ o ih =>
    obtain ⟨S,hS,rfl⟩ := ih
    exact ⟨_,hS.one o,swap ..⟩

private lemma axial [CutOK L] (h : P.Rect p) (ha : Warm p P.a) (hb : Warm p P.b) (s t : ℝ) :
    (P.one ⊤ (s,t,0)).Rect p := by
  let T := P.one ⊤ (s,t,0)
  have A : T.a = fun x => P.a x + s * rk x := by funext x; simp [T,a,one,mul_comm]
  have B : T.b = fun x => P.b x + t * rk x := by funext x; simp [T,b,one,mul_comm]

  have E : T.e = P.e + (s * P.b ⊤ + P.a ⊤ * t) + rk (⊤ : L) * (s*t) := by
    simp [T,a,b,one,dot,Lor.pair,Lor.Q_axial,mul_comm]
  let f := fun z : ℝ => (fuel p (T.a + z • T.b)).toReal
  have f0 : f 0 = (fuel p T.a).toReal := by simp [f]
  intro z hz
  change (fuel p T.a).toReal + 2*z*T.e ≤ f z
  rw [← f0,mul_comm 2,mul_assoc]
  refine remove_slack f _ (2*t*P.b ⊤ + t^2 * rk (⊤ : L)) ?_ ?_ z hz
  · intro x hx
    have add : T.a + x • T.b =
        fun u => (P.a + x • P.b) u + (s + x*t) * rk u := by
      funext
      simp [A,B]
      ring
    rw [f0,E]
    unfold f
    rw [add,A,ha.real_shift,(ha.add (hb.smul hx.le)).real_shift]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination h x hx
  · have g : Warm p T.a := A.symm ▸ ha.shift _
    have g' : Warm p T.b := B.symm ▸ hb.shift _
    intro x hx b hb'
    rw [f0]
    exact g.seg g' hx.le hb'

variable [CutOK L] {ι : Type} [Fintype ι]
variable {c d : Chart L ι} {κ : Fin 2 → ℝ} {e e' : Form (Test ι)}
variable {I J : Type} [Fintype I] [Fintype J] {x : Probes ι I} {y : Probes ι J}

private lemma lift_rect (h : AX c κ e) (hr : d.reg = c.reg)
    (v : Lor (I × J)) (hv : x.Supported y v.2.2)
    (hd : d.packet κ e' x y = (c.packet κ e x y).one ⊤ v) :
    d.Rect κ e' x y := by
  refine Chart.rect_iff_reach.mpr ?_
  rw [hr,hd]
  intro T hT
  obtain ⟨S,hS,rfl⟩ := unreach _ _ _ hT
  obtain ⟨s,t,g⟩ := hv.exists_allowed
  have add : v = ((s,t,v.2.2) : Lor (I × J)) + ((v.1-s,v.2.1-t,0) : Lor (I × J)) := by
    ext <;> simp
  rw [add,← one_add]
  have h' := hS.one ⟨c.reg_top,g⟩
  obtain ⟨a',b'⟩ := Chart.warm_reach (h.warm x.mem) (h.warm y.mem) h'
  exact axial (Chart.rect_iff_reach.mp (h.rect _ _) h') a' b' _ _

end

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {σ ι : Type} [Fintype σ] [Fintype ι]
variable {X : σ → C} {κ : Fin 2 → ℝ} {P : Placard X ι}

def cov (X : σ → C) (f : σ → Test ι →ₗ[ℝ] ℝ) : Form (Test ι) :=
  ∑ s, len C (X s) • Form.square (f s)

def due (κ) (X : σ → C) (f : σ → Test ι →ₗ[ℝ] ℝ) :=
  cov X f - cross κ (cov X f)

def sign (κ : Fin 2 → ℝ) (X : σ → C) (f : σ → Test ι →ₗ[ℝ] ℝ)
    (c : Chart (Sb (bipro X)) ι) : Placard X ι :=
  ⟨c, due κ X f, f⟩

omit [LengthComplete C] in section
lemma cov_apply (X : σ → C) (f : σ → Test ι →ₗ[ℝ] ℝ) (x y) :
    cov X f x y = ∑ s, len C (X s) * (f s x * f s y) := by
  simp [cov,Form.sum_app]

lemma sees_due (κ) {f : σ → Test ι →ₗ[ℝ] ℝ} (h : ∀ s x, f s (sym x) = f s x) :
    SeesSym (due κ X f) := by
  intro x y
  simp [due,sees_cross κ _ x y,cov_apply,h]

end

def raise (P : Placard X ι) (κ) (g : Test ι →ₗ[ℝ] ℝ) (hs : ∀ x, g (sym x) = g x) :=
  sign κ X (fun i => P.slope i + g) (P.chart.shift g hs)

variable (g : Test ι →ₗ[ℝ] ℝ) (hs : ∀ x, g (sym x) = g x)

lemma total (h : P.Regular κ) (x) :
    P.chart.deg ⊤ x = ∑ s, P.slope s x * len C (X s) := by
  simpa using h.sectors.value Set.univ x

private lemma delta (h : P.Regular κ) (x y) :
    cov X (fun i => P.slope i + g) x y =
      P.cov x y + (g x * P.chart.deg ⊤ y + g y * P.chart.deg ⊤ x)
        + rk (⊤ : Sb (bipro X)) * (g x * g y) := by
  have mass : rk (⊤ : Sb (bipro X)) = ∑ s, len C (X s) := by
    simpa using AlignCal.Roots.rk_face (X := X) Set.univ
  rw [cov_apply,P.cov_apply,total h y,total h x,mass]
  simp only [LinearMap.add_apply,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma packet (h : P.Regular κ) {I J : Type} [Fintype I] [Fintype J]
    (x : Probes ι I) (y : Probes ι J) :
    (raise P κ g hs).chart.packet κ (raise P κ g hs).e x y =
      (P.chart.packet κ P.e x y).one ⊤ (x.val y κ g) := by
  apply Packet.ext
  · funext u
    change x.val y κ (P.chart.deg u + rk u • g) = x.val y κ _ + _ • _
    rw [inf_top_eq]
    rfl
  · have hk b := (h.ax.coeff b).1.le
    change due κ X (fun i => P.slope i + g) x.test y.test =
      P.e x.test y.test + Lor.pair (x.val y κ g) (x.val y κ (P.chart.deg ⊤))
        + _ * Lor.Q (x.val y κ g)
    rw [h.e_eq,due,Lor.Q_eq]
    simp only [Lor.pair,Probes.val, Form.sub_app,x.cross_test y κ _ hk,delta g h]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,sq]
    ring

lemma deg_raise (P : Placard X ι) (κ) (u x) :
    (raise P κ g hs).chart.deg u x = P.chart.deg u x + g x * rk u := by
  rw [mul_comm]
  rfl

theorem regular (h : P.Regular κ)
    (hp : ∀ s x, P.slope s (sym x) = P.slope s x) :
    (raise P κ g hs).Regular κ where
  closed := h.closed.shift g hs
  ax := {
    coeff := h.ax.coeff
    sym := sees_due κ (f := fun i => P.slope i + g) (by simp [hp,hs])
    finite x hx := by
      have W := h.ax.warm hx
      unfold Chart.w Chart.d
      simp_rw [deg_raise]
      exact (W.shift _).finite
    rect x y := lift_rect h.ax (by rfl) _ (x.supported_val y κ g) (packet g hs h x y)
  }
  sectors := {
    reg := h.sectors.reg
    value A x := by
      rw [deg_raise,h.sectors.value,AlignCal.Roots.rk_face,
        Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [hi,raise,sign,add_mul]
  }
  semi i u hi hu x hx := by
    rw [deg_raise]
    change _ ≤ (P.slope i x + g x) * rk u
    rw [add_mul]
    gcongr
    exact h.semi i u hi hu x hx
  e_eq := rfl
