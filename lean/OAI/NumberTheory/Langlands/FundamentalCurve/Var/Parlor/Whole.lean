module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Cylinder

/-!
# Stability with an inert spectator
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
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable {H' : Type} [CompleteLattice H'] [Ranked H'] [CutOK H']
variable {Q : Parlor g V κ G H'} {β : H'} {e : ι ↪ κ}
variable {G' : N} {f : IsoA (E ⊗ₒ G') G} {cyl : L → H'}
variable {Y : M.Sq ι}

namespace Parlor
variable [MetricSpace L] [RankMetric L]

variable (P) in
def Cap (Y : M.Sq ι) (J : CutTilt L) (t u : ℝ) :=
  ∀ α, P.Clear α → P.glow Y α + J.bonus α - t * rk α ≤ u

omit [CutOK L] in
lemma cont_bonus (J : CutTilt L) : Continuous J.bonus := by
  induction J with
  | nil => exact continuous_const
  | cons p J ih =>
    change Continuous (fun x => (_:ℝ) * rk (x ⊓ p.2) + CutTilt.bonus J x)
    exact (continuous_const.mul (continuous_rk.comp
      (lipschitz_rk_inf.continuous.comp (continuous_id.prodMk continuous_const)))).add ih

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] {t : ℝ}
variable (v : V.Resident)
include v

lemma cap_iff (p : M.PSD Y) (J : CutTilt L) :
    P.Cap Y J t u ↔ ∀ α w, P.Stroll Y w α → -w + J.bonus α - t * rk α ≤ u := by
  constructor
  · rintro h α w ⟨_,B,T,ht,rfl,hb⟩
    linarith only [h _ (P.clear v B ht), walk_bound (P := P) v ht p hb]
  · intro h α c
    by_contra! d
    rw [lt_sub_iff_add_lt, ← sub_lt_iff_lt_add] at d
    obtain ⟨w,lo,hi⟩ := exists_between d
    have f := ((continuous_const.add (continuous_const.mul continuous_rk)).sub
      (cont_bonus J)).continuousAt.eventually (eventually_lt_nhds lo)
    obtain ⟨β,b,t⟩ := c.near v p (neg_lt_neg hi) f
    dsimp at t; linarith only [t,h _ _ b]

variable [MetricSpace H'] [RankMetric H'] [Nonempty ι]

lemma Tube.cap_plain (s : P.Tube Q e f cyl) (pos : 0 < len N G') (p : M.PSD Y)
    {J} (refs : J.Uses P.Plain) (cap : P.Cap Y J t u) :
    Q.Cap (M.sandwich (M.entry e) Y) (J.refMap cyl) t (len N G'*u) := by
  rw [cap_iff v (p.sandwich _)]
  intro β w h
  obtain ⟨_,B,F,hF,rfl⟩ := bill refs
  obtain ⟨α,a,b,r⟩ := s.move v p pos h B
  have eq (I : CutTilt _) (i : I.Uses D.Formula) :
      ((I.refMap (P.view B)).refMap cyl).bonus β =
        (I.refMap (P.view B)).bonus α * len N G' := by
    induction I with
    | nil => simp
    | cons x I ih =>
      rw [CutTilt.uses_cons] at i
      simp only [CutTilt.refMap_cons,CutTilt.bonus_cons]
      rw [ih i.2, r x.2 i.1,add_mul,mul_assoc]
  rw [eq F hF,b,← mul_assoc t,mul_comm _ u]
  have k := mul_le_mul_of_nonneg_right ((cap_iff v p _).mp cap _ _ a) pos.le
  rwa [sub_mul,add_mul,neg_mul,div_mul_cancel₀ _ pos.ne'] at k

omit v [PriceTheorem] [GrowthTheorem] [Nonempty ι] [MetricSpace L] [RankMetric L] in
lemma top_rank (P : Parlor g V ι E L) : rk (⊤ : L) = len N E := by
  let b := Book.empty g ι
  have t := Rule.Template.full (B := D.B) D.scene (Panel D.P Shape.one) E
  obtain ⟨_,i,h⟩ := b.legal.exists_at
  rw [← P.full b,P.rk_view b t, h.weight b.legal t]
  exact Rule.weight_full _ _ (D.jewel.positive h.green)

lemma Tube.cap (s : P.Tube Q e f cyl) (p : M.PSD Y)
    {J} (refs : J.Uses P.Seen) (cap : P.Cap Y J t u) :
    Q.Cap (M.sandwich (M.entry e) Y) (J.refMap cyl) t (len N G'*u) := by
  intro β cb
  rcases (len N).nonneg G' |>.eq_or_lt with z|pos
  · have b : β = ⊥ := by
      refine (eq_of_le_of_rk_ge bot_le ((rk_mono le_top).trans ?_)).symm
      rw [Q.top_rank, ← (len N).iso f]
      simp [← z]
    simp [b,Q.glow_bot v, ← z]
  have l : Tendsto (fun ε => len N G' * (u + 2*ε)) (𝓝[>] 0) (𝓝 (len N G' * u)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show ContinuousAt (fun ε => len N G' * (u+2*ε)) 0 by fun_prop).tendsto
  refine ge_of_tendsto l (eventually_nhdsWithin_of_forall ?_)
  intro ε pe
  obtain ⟨K,n,r⟩ := CutTilt.exists_near_uses J {α | P.Plain α} refs pe
  have cap' : P.Cap Y K t (u+ε) := by
    intro α c
    linarith only [cap α c,n.symm.bonus_sub_le α]
  linarith only [s.cap_plain v pos p r cap' β cb,
    (n.map cyl pos.le s.scale).bonus_sub_le β]

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
