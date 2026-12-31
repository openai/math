module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Events

/-!
# Lipschitz driving
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {y : Fin (n+1) → ℝ} {η δ : ℝ}

variable (V)

/-- Visit along motion. -/
def Table.path (F : Table T n) (B : Book g ι m) (Y : M.Sq ι) (k R : ℝ)
    (h : ℝ) (x : M.Probe ι) :=
  F.visit V (B.turn Y h) (B.link x) k R

variable {V}
variable [SurfaceTheorem] [PriceTheorem]

private lemma wheels (v : V.Audible) (F : Table T n) (B : Book g ι m)
    (hy : M.PSD Y) (k : ℝ) (pR : 0 ≤ R) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x x' p, Box R p →
      |F.path V B Y k R h x p - F.path V B Y k R t x' p| ≤
        c * (|h - t| + ‖x - x'‖) := by
  have e (h) : B.turn Y h = B.X + h • M.sandwich B.aim Y := B.swing_smul ..
  have ct : Continuous (B.turn Y) := by rw [funext e]; fun_prop
  have leg : ∀ X ∈ B.turn Y '' Set.Icc (0:ℝ) 1, D.Legal m X := by
    rintro _ ⟨h,ph,rfl⟩; exact B.turn_legal hy ph.1
  have good : ∀ U ∈ Set.range F.cut, D.Formula U := by
    rintro _ ⟨_,rfl⟩; exact F.formula _

  obtain ⟨c,hc⟩ := v.price_lip (isCompact_Icc.image ct) leg (Set.finite_range _) good
    (ticket k R + (2:ℝ)*R) (by positivity)
  let f : ℝ × M.Probe ι →ₗ[ℝ] M.Sq m.A.pos × M.Rect m.A.pos Unit × ℝ :=
    { toFun := fun p => (p.1 • M.sandwich B.aim Y,B.link p.2,0)
      map_add' := by
        intro p q
        have z : M.col (p.2+q.2) = M.col p.2 + M.col q.2 := rfl
        simp [Book.link,z,Matrix.mul_add,add_smul]
      map_smul' := by
        intro r p
        have z : M.col (r • p.2) = r • M.col p.2 := rfl
        simp [Book.link,z,Matrix.mul_smul,mul_smul] }
  refine ⟨c * ‖f.toContinuousLinearMap‖,by positivity,?_⟩
  intro h ph t pt x x' p hp
  specialize hc ((ticket k R,T)::pulses F.cut p R)
    ((CutTilt.uses_cons ..).mpr ⟨⟨_,F.top⟩,pulses_uses _ _ (fun _ => ⟨_,rfl⟩)⟩)
    (by rw [CutTilt.weightSum_cons]; exact add_le_add le_rfl (pulses_small hp pR ..))
  have b := hc.dist_le_mul (B.turn Y h,B.link x,R) ⟨_,ph,rfl⟩ (B.turn Y t,B.link x',R) ⟨_,pt,rfl⟩
  rw [Real.dist_eq,dist_eq_norm] at b
  apply b.trans
  rw [mul_assoc,show (B.turn Y h,B.link x,R) - (B.turn Y t,B.link x',R) = f (h,x)-f (t,x') from
    by simp [e,f], ← map_sub]

  refine mul_le_mul_of_nonneg_left ((f.toContinuousLinearMap.le_opNorm _).trans ?_) c.prop
  rw [Prod.norm_def]
  gcongr
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

namespace Permit

variable (a : Permit P b K A Y B T income) (bo : OnBox B V T Y income k R)
  (sh : F.Shows (b.dn ∘ P.view B) G) (pR : 0 ≤ R)
include a bo pR

omit [CutOK L] in
lemma lip (F : Table T n) :
    ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x x' p p',
    ‖x‖ ≤ R → ‖x'‖ ≤ R → Box R p → Box R p' →
    |F.path V B Y k R h x p - F.path V B Y k R h x' p'| ≤ c * (‖x-x'‖ + ‖p-p'‖) := by
  obtain ⟨c,pc,w⟩ := wheels a.resident.toAudible F B a.pd.psd k pR
  refine ⟨max c (len N E),?_⟩
  filter_upwards [a.staged bo,Icc_mem_nhdsGT zero_lt_one] with h s ph x x' p p' hx _ hp hp'
  have f := (s x hx).stable F (B.turn_legal a.pd.psd ph.1) pR hp hp'
  have e := w h ph h ph x x' p' hp'
  rw [sub_self,abs_zero,zero_add] at e
  rw [mul_add,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (f.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
    (e.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))

include sh

omit [SurfaceTheorem] [PriceTheorem] in
lemma zero (hx : ‖x‖ ≤ R) {p} (hp : Box R p) :
    F.path V B Y k R 0 x p = K.W G x p := by
  rw [Table.path,B.turn_zero]
  simpa [Kite.W] using (a.venue bo hx).visit sh pR hp

lemma steady (pδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x p, ‖x‖ ≤ R → Box R p →
    |F.path V B Y k R h x p - K.W G x p| ≤ δ := by
  obtain ⟨c,pc,w⟩ := wheels a.resident.toAudible F B a.pd.psd k pR
  have m : ∀ᶠ h in 𝓝 (0:ℝ), c * |h| < δ :=
    (show ContinuousAt (fun h => c*|h|) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by simpa))
  filter_upwards [Icc_mem_nhdsGT zero_lt_one,mem_nhdsWithin_of_mem_nhds m] with h ph sm x p hx hp
  rw [← a.zero bo sh pR hx hp]
  apply (w h ph 0 (by norm_num) x x p hp).trans
  simpa using sm.le

omit sh in
lemma high {s} (hx : ‖x‖ ≤ R) (hs : Box R s) (hi : ∀ i, A * ‖x‖^2 + 1 ≤ s i) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), F.path V B Y k R h x s = K.W G x s := by
  have := a.support.nonneg
  have hn i := le_trans (by positivity) (hi i)
  filter_upwards [a.staged bo] with h w
  rw [Table.path,(w x hx).high F pR hs hn,Kite.W,
    pressure_high _ (a.venue bo hx).semistable hn]

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
