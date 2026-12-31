module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Bounce
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Emit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Flush
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin.Visit
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
Local triangle from twin placements
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]


open scoped NNReal
namespace Session.Twin
variable [PriceTheorem] [SurfaceTheorem]
variable {A : Shape} [Nonempty A.pos] {s : Session g A.pos} (T : s.Twin)
  {P : Parlor g V A.pos E L} {φ ψ : Degree L}

lemma triangle (v : V.Regulated)
    (b : Book g A.pos m) (hb : b.support ⊆ T.openAir)
    (p q : A.pos → Bool) (ne : ∀ i, p i ≠ q i)
    (u w : V.Air A) (live : V.live u = true)
    {x y} (cu : V.col u = M.col y) (cw : V.col w = M.col x)
    (f : P.Hire x φ) (g : P.Hire y ψ)
    (t : ℝ) (J : CutTilt (Rule m E)) (hj : J.Uses D.Formula)
    (r : ℝ≥0) (hr : 0 < r)
    (z : Sb (s.scene.amb ⊗ₒ E)) (hz : D.Scope s.scene z)
    (h : s.Sees b) :
    let K := J.refMap (fun U => U _ h.showing)
    let Ju := J.refMap (P.view b)
    ∃ a, P.Plain a ∧
      flash φ t Ju r a ≤
        (hm φ t Ju + hm φ (t-r) Ju + r * rk z -
          2 * V.bid _ w (T.play q) t ((r,z)::K)) +
        (hm ψ t Ju + hm ψ (t-r) Ju + r * rk z -
          2 * V.bid _ u (T.play p) t ((r,z)::K)) := by
  intro K Ju
  have hp := hb.trans (T.open_subset p)
  obtain ⟨c,hc,hs,k⟩ := T.reserve p hp
  have hq := reserve_opp hc k (hb.trans (T.open_subset q)) ne
  have gn := s.here.green
  have cost (t) : V.bid _ u (T.play p) t K = hm ψ t Ju := by
    have e := T.report p v.toAudible.rules hp u t J hj
    rw [cu, ← g.price b t J hj] at e
    exact e
  let g₀ (U : Rule m E) := U.extend (.plus m A)
  obtain ⟨F,R,lenF,hR,raw⟩ := v.emit (J.refMap g₀)
    ((CutTilt.uses_refMap ..).mpr (hj.mono fun _ h => h.extend _)) u live (sndA ..)
    (t + D.cost s.scene (V.col u) (T.play p)) r
  let cut := R _ hs.showing
  have ee : (J.refMap g₀).refMap (fun U => U _ hs.showing) = K := by
    rw [← CutTilt.refMap_comp]
    simp only [Function.comp_def,g₀,Rule.extend,hs.showing_mono hc,K]
  have raw' := raw hs.showing gn
  dsimp only at raw'
  rw [reserve_play hs k, ee, add_sub_cancel_right, cost, cost, s.total, mul_one] at raw'
  have len' : 0 < len N F := lenF.symm ▸ NNReal.coe_pos.mpr hr
  obtain ⟨d⟩ := P.drain v.toAudible c len'
  obtain ⟨_,a,_,plain,rview,_⟩ := d.germ hR
  refine ⟨d.view R, ⟨_,a,_,plain,rview⟩, ?_⟩
  have rank : rk cut = rk (d.view R) * r := by
    rw [← lenF,d.rank hR,hs.here.weight c.legal hR,Rule.weight,s.total,div_one]
  let g₁ (U : Rule m E) := (g₀ U).amplify (⊤ : Sb F)
  have h₁ : CutTilt.Uses ((r,R)::J.refMap g₁) D.Formula := by
    rw [CutTilt.uses_cons, CutTilt.uses_refMap]
    exact ⟨hR,hj.mono fun _ h => (h.extend _).amplify _⟩
  let cy (z : Sb (s.scene.amb ⊗ₒ E)) := wing z (⊤ : Sb F)
  have price := T.report q v.toAudible.rules hq w t _ h₁
  have key₁ : (J.refMap g₁).refMap d.view = Ju := by
    rw [← CutTilt.refMap_comp]
    exact List.map_congr_left fun j hj' => congrArg _
      ((d.amp ((hj j hj').extend _)).trans (P.extend hc _))
  have key₂ : (J.refMap g₁).refMap (fun U => U _ hs.showing) = K.refMap cy := by
    rw [← CutTilt.refMap_comp]
    dsimp [K]
    rw [← CutTilt.refMap_comp]
    simp only [Function.comp_def,g₁,g₀,Rule.amplify,Rule.extend,hs.showing_mono hc]
    rfl
  rw [cw, ← d.price f t _ h₁, Voice.report, CutTilt.refMap_cons, key₂,
    CutTilt.refMap_cons, key₁, lenF] at price
  have top : D.Scope s.scene (cy z) := by
    unfold Arc.Scope cy wing
    refine ((tAssoc ..).hom.push_mono (Sb.tensor_mono hz le_rfl)).trans ?_
    rw [Sb.assoc_push_tensor]; simp
  have hk : CutTilt.Uses ((r,z)::K) (D.Scope s.scene) := by
    rw [CutTilt.uses_cons, CutTilt.uses_refMap]
    exact ⟨hz,hj.mono fun _ h => h.le ..⟩
  have amp := v.amp gn w (T.play q) F t _ hk
  rw [CutTilt.refMap_cons,lenF] at amp
  have sw := v.switch gn w (T.play q) t (K.refMap cy) r top (y := cut)
  rw [price, amp, s.total, mul_one, ← sub_mul, mul_comm (r:ℝ),
    mul_le_mul_iff_of_pos_right (NNReal.coe_pos.mpr hr)] at sw
  have rankcy : rk (cy z) = rk z * r := by
    unfold cy
    rw [wing,rk_iso,Sb.rk_tensor,Sb.rk_top,lenF]
  have gap' := raw'.2 z hz
  change gap cut (cy z) = _ at gap'
  rw [gap, inf_comm] at gap'
  rw [gap] at sw
  unfold flash
  linarith only [sw, gap', rank, rankcy, raw'.1]

end Session.Twin
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
