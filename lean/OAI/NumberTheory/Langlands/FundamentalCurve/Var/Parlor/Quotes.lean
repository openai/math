module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Season.Soar

/-!
# Sum of probe costs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice
namespace Parlor
open Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}

variable (P) in
/-- Total probe charges. -/
def charge (x : M.Rect ι κ) (r s : ℝ) (α : L) :=
  ∑ j, toll (P.main (fun i => x i j)) r s α

variable (P) in
/-- Finite asymptotic total. -/
structure Quoted (x : M.Rect ι κ) (α : L) (k : ℝ) : Prop where
  cap {r s} : 0 ≤ r → 0 ≤ s → P.charge x r s α ≤ k
  tight : ∀ h < k, ∃ r, 0 ≤ r ∧ h < P.charge x r r α

lemma charge_nn (x : M.Rect ι κ) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ P.charge x r s α :=
  Finset.sum_nonneg fun _ _ => toll.nonneg _ (P.hires _).nonpos hr hs α

lemma Quoted.nonneg {x : M.Rect ι κ} {k} (h : P.Quoted x α k) : 0 ≤ k :=
  (charge_nn _ le_rfl le_rfl).trans (h.cap le_rfl le_rfl)

lemma charge_eq (B : Book g ι m) (ht : D.Formula T) (x : M.Rect ι κ) (r s) :
    V.taxes B.X (B.aim*x) r s T = P.charge x r s (P.view B T) := by
  unfold taxes charge
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show M.point (B.aim*x) j = B.aim * M.col (fun i => x i j) by rfl]
  exact (P.hires _).tax B ht r s

lemma gap_view (B : Book g ι m) (ht : D.Formula T) (hu : D.Formula U) :
    D.short T U B.X = gap (P.view B T) (P.view B U) := by
  rw [short,gap,← P.inf, P.rk_view B ht, P.rk_view B (ht.inf hu)]

variable [MetricSpace L] [RankMetric L]

lemma continuous_toll (φ : Degree L) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Continuous (toll φ r s) := by
  let c : NNReal := ⟨r+s,add_nonneg hr hs⟩
  have e (a b : L) : toll φ r s a - toll φ r s b ≤ c * dist a b := by
    refine (sub_le_iff_le_add'.mpr (toll.lip φ hr hs _ _)).trans ?_
    rw [dist_eq_rdist]
    change _ ≤ (r+s)*_
    rw [add_mul,rdist]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gap_nonneg ..)) hr)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gap_nonneg ..)) hs)
  refine (LipschitzWith.of_dist_le_mul (K := c) (fun a b => ?_)).continuous
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨e a b, by rw [dist_comm]; exact e b a⟩

lemma cont_charge (x : M.Rect ι κ) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Continuous (P.charge x r s) :=
  continuous_finsetSum _ fun _ _ => continuous_toll _ hr hs

omit [CutOK L] in
lemma gap_const (a : L) : Continuous (fun b => gap a b) :=
  continuous_gap.comp (continuous_const.prodMk continuous_id)

omit [CutOK L] in
lemma const_gap (a : L) : Continuous (fun b => gap b a) :=
  continuous_gap.comp (continuous_id.prodMk continuous_const)

omit [RankMetric L] in
lemma Seen.more (h : P.Seen α) (b : Book g ι m) {p : L → Prop} (f : ∀ᶠ β in 𝓝 α, p β) :
    ∃ d, ∃ B : Book g ι d, ∃ i, b.Into B i ∧ ∃ T, D.Formula T ∧ p (P.view B T) := by
  obtain ⟨_,hp,hq⟩ := mem_closure_iff_nhds.mp h _ f
  obtain ⟨d,B,i,hi,T,ht,rfl⟩ := Plain.above hq b
  exact ⟨_,B,i,hi,T,ht,hp⟩

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
