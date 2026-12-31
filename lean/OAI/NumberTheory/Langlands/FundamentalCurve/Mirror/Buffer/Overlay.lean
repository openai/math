module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Buffer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Climbs.Exchange
public import OAI.NumberTheory.Langlands.Degree.CompatDefs
import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Lovasz
import OAI.MeasureTheory.Langlands.ReverseFatou
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Mixed compatibility by overlays

See `Buffer` and Paper-2 Mirror project (BSDRank, in particular
Section 10.17 for the testing argument). General sufficient condition.

* At each shadow approximate E by the intersection rank against
  a fixed column cut y, less k times rank.
* After tilting D and its column analogue G by corresponding scores,
  optimizer cuts correspond: by exchange along column maps, both for
  original degrees and tilts. Thus HN scores correspond.
* HN support at y bounds the pairing gain from the tilted score by
  below in terms of G(y), the mixed payment. After centering this
  gives the gain on the Lovász readout of the shadow.
* These are genuine integrable layer readouts on shadows, by the L¹
  paired-layer formula (arbitrary cuts). Pass down along the decreasing
  sequence by reverse Fatou, even if actual readouts are −∞.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac

namespace Buffer

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter _root_.Topology
open Spindle
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C} [LengthComplete C]
variable (c : Col)

private def copy (F : Score2 (Sb X)) : Score (Sb (c.eval X)) :=
  c.functor_scales.score F

private theorem copy_ge (F : Score2 (Sb X)) (t : ℝ) :
    (copy c F).ge t = c.repeatCut (F.ge t) := rfl

private theorem copy_l1 (F : Score2 (Sb X)) : (copy c F).L1 :=
  F.l2.l1.mapScore _

private theorem prox_hn {D : Degree (Sb X)} (hd : D.hn.L2) (F : Score2 (Sb X)) :
    (D.prox F).toScore = (D + F.degree).hn :=
  (D + F.degree).hn2_eq (D.tilt_l2 hd F)

variable {c} {D : Degree (Sb X)} {G : Degree (Sb (c.eval X))}

private theorem hn_copy (hd : D.hn.L2)
    (inbound : ∀ i, Climbs ((c.pack X).inc i) D G)
    (outbound : ∀ i, Climbs ((c.pack X).proj i) G D)
    (F : Score2 (Sb X)) :
    (G + (copy c F).degree).hn = copy c (D.prox F) := by
  refine Score.ext (funext fun t => ?_)
  rw [copy_ge, prox_hn hd]
  apply le_antisymm
  · refine c.le_repeatCut.mpr fun i => ((outbound i).add
      (Climbs.score (copy_l1 c F) F.l2.l1
        (fun _ => c.le_repeatCut.mp le_rfl i))).hn t
  · refine c.repeatCut_le.mpr fun i => ((inbound i).add
      (Climbs.score F.l2.l1 (copy_l1 c F)
        (fun _ => c.repeatCut_le.mp le_rfl i))).hn t

private def shadowLayer (v : Sb X → ℝ) (F : Score2 (Sb X)) (t : ℝ) :=
  v (F.ge t) - if t ≤ 0 then v ⊤ else 0

private theorem calc_layer (y : Sb (c.eval X)) (k : ℝ) (F : Score2 (Sb X)) :
    Integrable (shadowLayer (shadow c y k) F) ∧
    ∫ t, shadowLayer (shadow c y k) F t =
      (copy c F).pair (.ind y) - k * F.mean := by
  have eq : shadowLayer (shadow c y k) F = fun t =>
      (rk (y ⊓ (copy c F).ge t) - if t ≤ 0 then rk y else 0) -
        k * (rk (F.ge t) - if t ≤ 0 then rk (⊤ : Sb X) else 0) := by
    have top : c.repeatCut (⊤ : Sb X) = ⊤ :=
      (c.functor_scales.rankHom X).map_top'
    funext t
    simp only [shadowLayer, shadow, copy_ge, top, inf_top_eq]
    split <;> ring
  obtain ⟨i,h⟩ := Score.pair_ind_by_layer (copy_l1 c F) y
  obtain ⟨j,h'⟩ := Score.mean_by_layer F.l2.l1
  rw [eq]
  refine ⟨i.sub (j.const_mul k), ?_⟩
  rw [integral_sub i (j.const_mul k), integral_const_mul, h,h']

private theorem push_layer (hd : D.hn.L2)
    (inbound : ∀ i, Climbs ((c.pack X).inc i) D G)
    (outbound : ∀ i, Climbs ((c.pack X).proj i) G D)
    {y : Sb (c.eval X)} {k q : ℝ} (paid : ((k * D.total + q : ℝ) : EReal) ≤ G y)
    (F : Score2 (Sb X)) :
    (∫ t, shadowLayer (shadow c y k) F t) + q ≤
      ∫ t, shadowLayer (shadow c y k) (D.prox F) t := by
  have support := (G + (copy c F).degree).le_pair_hn y
  rw [hn_copy hd inbound outbound, Degree.add_apply, Score.degree_apply (copy_l1 c F)]
    at support
  have h := (add_le_add paid le_rfl).trans support
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [(calc_layer ..).2, (calc_layer ..).2]
  have mean : (D.prox F).mean = D.total + F.mean := by
    rw [prox_hn hd, Degree.mean_hn, Degree.total_add, Score.degree_total F.l2.l1]
  rw [mean,mul_add]
  linarith only [h]

private theorem sandwiched (E : Degree (Sb X)) (F : Score2 (Sb X))
    {v : ℕ → Sb X → ℝ} (anti : Antitone v)
    (lim : ∀ u, Tendsto (fun n => (v n u : EReal)) atTop (𝓝 (E u)))
    (top : ∀ n, E ⊤ = v n ⊤)
    (int : ∀ n, Integrable (shadowLayer (v n) F)) :
    let I := fun n => ((∫ t, shadowLayer (v n) F t : ℝ) : EReal)
    (∀ n, E.lovasz F ≤ I n) ∧ limsup I atTop ≤ E.lovasz F := by
  let f := fun n => shadowLayer (v n) F
  have step : Antitone f := by
    intro i j h t
    have eq : v j ⊤ = v i ⊤ :=
      EReal.coe_eq_coe_iff.mp ((top j).symm.trans (top i))
    simp only [f,shadowLayer,eq]
    exact sub_le_sub (anti h _) le_rfl
  have conv (t) : Tendsto (fun n => (f n t : EReal)) atTop (𝓝 (E.layer F t)) := by
    simp only [Degree.layer,f,shadowLayer,EReal.coe_sub]
    split
    · simp_rw [← top]
      rw [top 0]
      simp only [sub_eq_add_neg]
      have h := EReal.continuousAt_add (p := (E (F.ge t), -(↑(v 0 ⊤) : EReal)))
        (Or.inr (by simp)) (Or.inr (by simp))
      exact h.tendsto.comp ((lim _).prodMk_nhds tendsto_const_nhds)
    simpa using lim (F.ge t)
  have low n t : E.layer F t ≤ f n t :=
    le_of_tendsto (conv t) ((eventually_ge_atTop n).mono fun j h =>
      EReal.coe_le_coe_iff.mpr (step h t))
  constructor
  · intro n
    dsimp only
    rw [← eIntegral_coe (int n)]
    exact eIntegral_mono (low n)

  have fat : limsup (fun n => eIntegral volume (fun t => ↑(f n t))) atTop ≤
      eIntegral volume (E.layer F) :=
    limsup_eIntegral_le
      (fun n => (int n).aestronglyMeasurable.aemeasurable.coe_real_ereal)
      (E.measurable_layer F).aemeasurable
      (fun _ => int 0) (int 0)
      (fun n => ae_of_all _ fun t => EReal.coe_le_coe_iff.mpr (step (Nat.zero_le _) t))
      (ae_of_all _ (low 0))
      (ae_of_all _ fun _ => tendsto_const_nhds)
      tendsto_const_nhds
      (ae_of_all _ fun t => (conv t).limsup_eq.le)
  simp_rw [f, eIntegral_coe (int _)] at fat
  exact fat

/-- Buffered compatibility criterion: the tilting step gains a mixed
payment. Only the tilting degree must have finite energy. -/
public theorem compat {E : Degree (Sb X)} {q : ℝ}
    {Allow : ∀ c : Col, Sb (c.eval X) → ℝ → Prop}
    (hd : D.hn.L2) (buff : Buffer E Allow)
    (pay : ∀ c y k, Allow c y k →
      ∃ G : Degree (Sb (c.eval X)),
        (∀ i, Climbs ((c.pack X).inc i) D G) ∧
        (∀ i, Climbs ((c.pack X).proj i) G D) ∧
        ((k * D.total + q : ℝ) : EReal) ≤ G y) :
    D.Compat E q := by
  obtain ⟨v, anti, lim, top, sh⟩ := buff
  have int (F) (n) : Integrable (shadowLayer (v n) F) := by
    obtain ⟨c,y,k,h,_⟩ := sh n
    rw [h]; exact (calc_layer ..).1
  intro F
  refine le_trans ?_ (sandwiched E _ anti lim top (int _)).2
  refine le_limsup_of_frequently_le ?_
  apply (Eventually.of_forall _).frequently
  intro n
  refine le_trans (add_le_add ((sandwiched E F anti lim top (int _)).1 n) le_rfl) ?_
  obtain ⟨c,y,k,h,hk⟩ := sh n
  obtain ⟨G,up,down,hp⟩ := pay c y k hk
  dsimp only
  rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact push_layer hd up down hp F
