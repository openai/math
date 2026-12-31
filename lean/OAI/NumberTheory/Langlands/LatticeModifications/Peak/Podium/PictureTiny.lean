module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureFocus
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureFlash
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureRaw
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumFare
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.FareUtil

/-! Read raw fares using evaluations at the zoom scale itself. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open DG Lab _root_.Filter Topology _root_.CategoryTheory

variable {V : Podium} {K : Key} {η : ℝ}

lemma on_line (v : V.Valid K η) (o : V.Open K) (z : ℂ) (hz : 0 < z.im)
    (a : ℚ) (ha : 0 < a) :
    ∃ q : V.Slot,
      Price.ReadsBoundary (fun w => V.P.price (pos z w)) a (q.price z) q.eval.h ∧
      ∀ X, (q.price z).fare (q.eval.ob X) = V.fare z (-a) X := by
  obtain ⟨b,r⟩ := v.rat
  obtain ⟨_,t⟩ := o .X
  obtain ⟨q,-,qa,qb,s,-⟩ := t a (b*a) ha
  have e : K.source q.a q.b z = z := by
    rw [qa,qb,Key.source,Rat.cast_mul,r, sub_add_cancel]
  refine ⟨q, ?_, fun X => ?_⟩
  · have h := s.boundary v hz
    rw [e,qa] at h
    exact h
  · rw [s.fare X z hz,due,e,qa,Complex.ofReal_ratCast]

variable {I : Type} {U : UFrame I} [BUP.Law] [U.CI]
  {δ : I → ℚ} {B : BUP U (fun _ => V.C)}
  {C : DGCat.{0}} {G : Enh C V.C}
  {P : Picture V C I} {π : Enh P.R B.cat}

lemma tiny_value (h : Focus P K G δ B π) (v : V.Valid K η) (o : V.Open K)
    (hd : ∀ i, 0 < δ i) (z : ℂ) (hz : 0 < z.im) (x : B.pre.Obj)
    (Y : P.R.Obj) (e : B.ob x ≅ π.ob Y) :
    Tendsto (fun i => ((δ i : ℝ)^K.d)⁻¹ • V.fare z (-δ i) (x.1 i)) U.f
      (𝓝 ((P.price z).fare Y)) := by
  obtain ⟨p,vp,sp,src,d,-,dlt,eq⟩ := h.lens z hz
  choose q r val using fun i => on_line v o z hz (δ i) (hd i)
  let D i := (q i).D
  let Q i := (q i).price z
  have r' : ∀ᶠ i in U.f, Price.ReadsBoundary p.P (p.δ i) (Q i) (q i).eval.h :=
    .of_forall fun i => by rw [eq,dlt]; exact r i
  let T : ∀ i, Price (D i).triCat := p.tinyScale Q
  let L := BUP.now U D T
  have n : L.MatchesNow T := BUP.matches_now ..
  obtain ⟨F,t⟩ := Transmission.transmit (f := fun i => (q i).eval)
    vp.base n (sp.tiny_bounded r')
  have disp := sp.tiny r' src (t.evaluator n π)
  have j : (P.price z).fare Y = (L.nowPrice T n.priced).fare (F.ob (π.ob Y)) :=
    (fare_eq_of_r (fun p => disp.r p Y)).symm
  rw [j]
  refine (t.limit n (F.h.mapIso e)).congr fun i => ?_
  have k : 0 < ((δ i : ℝ)^K.d)⁻¹ := by have := hd i; positivity
  unfold T Q Price.Zoom.tinyScale
  rw [d,dlt, fare_scale _ k, val]

public lemma Focus.reads (h : Focus P K G δ B π) (v : V.Valid K η) (o : V.Open K)
    {vol : ℝ} {f : Hear C} (g : V.Tiny K vol G f) (hv : 0 < vol)
    (hd : ∀ i, 0 < δ i) (td : Tendsto δ U.f (𝓝[>] 0))
    (z : ℂ) (hz : 0 < z.im) (X : C.Obj) :
    (P.price z).fare (P.seed.ob X) = vol • f z X := by
  obtain ⟨b,e⟩ := h.seed X
  exact tendsto_nhds_unique
    (tiny_value h v o hd z hz ⟨_,b⟩ _ (eqToIso e))
    ((g.on_axis v hv hz X).comp td)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
