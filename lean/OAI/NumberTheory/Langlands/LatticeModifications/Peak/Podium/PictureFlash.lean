module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureFocus
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.Transmission.PictureDiagonal
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumFare
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.FareUtil

/-! Fixed slot flashes from a focused picture. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Langlands

open Langlands.DG _root_.CategoryTheory _root_.Filter Topology

variable {V : Podium} {K : Key} {q : V.Slot} {η : ℝ}

/-- Identify evaluation at price z with a vertical boundary
reading at fixed horizontal position w. -/
public lemma Slot.Sound.boundary (s : q.Sound K) (v : V.Valid K η) {z : ℂ}
    (hz : 0 < z.im) :
    Price.ReadsBoundary
      (fun r => V.P.price (Podium.pos (K.source q.a q.b z) r))
      q.a (q.price z) q.eval.h := by
  have t (X) := v.edge_limit (show 0 < (K.source q.a q.b z).im by simpa)
    q.a X
  have e (X) : V.fare (K.source q.a q.b z) (-↑(q.a : ℝ)) X =
      (q.price z).fare (q.eval.ob X) := (s.fare X z hz).symm
  simp only [e] at t
  exact ⟨q.eval.exact, fun x => (t x).fare_Z, fun x => (t x).fare_m,
    fun p x => (t x).fare_r p⟩

variable {I : Type} {U : UFrame I} [BUP.Law] [U.CI]
  {δ : I → ℚ} {B : BUP U (fun _ => V.C)}

lemma transmit_fixed {p : Price.Zoom B} (v : p.Valid) (sp : p.Spec K.γ K.bound)
    (ok : K.OK) {z : ℂ}
    (a : (0:ℝ) < q.a)
    (r : Price.ReadsBoundary p.P q.a (q.price z) q.eval.h)
    {L : BUP U (fun _ => q.D)} (n : L.MatchesNow (fun _ => q.price z)) :
    ∃ F, Transmission B L (fun _ => q.eval) F := by
  obtain ⟨d,m⟩ := sp.fixed_bounded a le_rfl r
  refine Transmission.transmit v.base n (d := 2*p.D + p.D)
    (k := K.bound (q.a / p.Y) * (K.bound 1 * p.Y ^ p.d)) ?_
  filter_upwards [sp.carry] with i h
  refine ⟨?_,fun X => (m X).trans ?_⟩
  · exact h.1.sends.trans d
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 X) (zero_le_one.trans (ok.one_le _))

variable {C : DGCat.{0}} [Stable C] {G : Enh C V.C}
  {P : Picture V C I} {π : Enh P.R B.cat}

public lemma Focus.flash (h : Focus P K G δ B π) (v : V.Valid K η)
    (s : q.Sound K) (z : ℂ) (hz : 0 < z.im) :
    P.Flash U.f K G q z := by
  obtain ⟨p,vp,sp,src,d,y,-,eq⟩ := h.lens (K.source q.a q.b z) (by simpa)
  rw [Key.im_source] at y
  have a : (0:ℝ) < q.a := by exact_mod_cast s.pos
  have r : Price.ReadsBoundary p.P q.a (q.price z) q.eval.h :=
    eq.symm ▸ s.boundary v hz
  let L := BUP.now U (fun _ => q.D) (fun _ => q.price z)
  have n : L.MatchesNow (fun _ => q.price z) := BUP.matches_now ..
  obtain ⟨F,t⟩ := transmit_fixed vp sp v.ok a r n
  obtain ⟨D,showD,e,rD⟩ := t.diagonal n (s.complete z hz) h.exec
  refine ⟨L.cat,inferInstance,L.nowPrice (fun _ => q.price z) n.priced,F.comp π,D,
    n.complete,showD,?_,?_,?_⟩
  · simpa only [DMap.mk_comp, Category.assoc] using e
  · intro u hu
    rw [← d, ← y]
    rw [← y] at hu
    exact sp.fixed a hu (.of_forall fun _ => r) src (t.evaluator n π)
  · intro X x i
    obtain ⟨b,⟨j⟩⟩ := h.rep X
    obtain ⟨rf,rb⟩ := rD ⟨P.rep X,b⟩ x (F.h.mapIso j ≪≫ i)
    refine ⟨rf, fun eqz => ?_⟩
    obtain ⟨k,c⟩ := s.capped
    exact rb _ k (by rw [eqz]; exact c)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
