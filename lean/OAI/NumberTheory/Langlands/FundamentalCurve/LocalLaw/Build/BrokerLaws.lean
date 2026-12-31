module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Compare
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.StrictQuote

/-!
# Covariance, contact, and reduction of ordinary laws to glue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

variable {F : Family D} {x z : Vec I} {X Z : Edges D I}

namespace Market

theorem test_call (m : Market F x X) {J : Type} [Fintype J] (p : J → Probe D x) (c) :
    X.mean.expect (fun ω => max (c - ∑ j, X.read (p j) ω) 0) =
      F.quote x (Finset.univ.toList.map (tag ∘ p)) c := by
  rw [m.call]
  · apply Mean.congr
    intro ω
    simp [Function.comp_def,read_tag]
  · intro _ h
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp h
    exact fit_tag (p j)

theorem pad {J : Type} [Fintype J] {Y : Edges D J} {y : Vec J}
    (m : Market F x X) (n : Market F y Y)
    (e : I ↪ J) (he : ∀ i, y (e i) = x i) :
    SameCalls X.mean Y.mean X.read
      (fun p : Probe D x => Y.score (e p.i) (e p.j) p.f) := by
  intro _ _ p c
  let q j : Probe D y :=
    ⟨_,_,_, e.injective.ne (p j).distinct, by rw [he,he]; exact (p j).test⟩
  change _ = Y.mean.expect (fun ω => max (c - ∑ j, Y.read (q j) ω) 0)
  rw [m.test_call,n.test_call,← F.quote_pad _ _ _ y e he,List.map_map]
  rfl

theorem transform (m : Market F x X) (n : Market F z Z)
    (c) (hc : 0 < c) (a : I → D) (ha : ∀ i, z i * scale (a i) = c * x i) :
    SameCalls X.mean Z.mean (fun p : Probe D x => fun ω => c * X.read p ω)
      (fun p => Z.score p.i p.j (liftTest (a p.i) (a p.j) p.f)) := by
  intro _ _ p t
  obtain ⟨t,rfl⟩ : ∃ s, t = c*s := ⟨_,(mul_div_cancel₀ _ hc.ne').symm⟩
  let q j : Probe D z :=
    ⟨_,_,_, (p j).distinct, (p j).test.liftTest _ _ hc.ne' (ha _) (ha _)⟩
  change _ = Z.mean.expect (fun ω => max (c*t - ∑ j, Z.read (q j) ω) 0)
  rw [n.test_call]
  have e := F.quote_lift x (Finset.univ.toList.map (tag ∘ p)) t z a c hc ha
  rw [List.map_map,← m.test_call] at e
  refine Eq.trans ?_ e.symm
  rw [← Mean.expect_const_mul]
  apply Mean.congr
  intro
  rw [mul_max_of_nonneg _ _ hc.le,mul_zero,mul_sub,Finset.mul_sum]

end Market
namespace Broker

variable {E : Experiments D} (h : Broker F E)
include h

theorem ordinary
    (g : ∀ {I : Type} [Fintype I] (z : Vec I), (E.atPrice z).Glue z) :
    E.Ordinary where
  good {I} _ z hz :=
    letI := Fintype.ofFinite I; (h ⟨z,hz⟩).good
  avg {I} _ z hz :=
    letI := Fintype.ofFinite I; (h ⟨z,hz⟩).probe_avg
  glue {I} _ z hz :=
    letI := Fintype.ofFinite I; g ⟨z,hz⟩
  pad {I J} _ _ x z hz e k :=
    letI := Fintype.ofFinite I; letI := Fintype.ofFinite J
    (h ⟨x,fun i => (hz _).trans_eq (k i)⟩).pad (h ⟨z,hz⟩) e k
  transform {I} _ x z hx c hc a ha :=
    letI := Fintype.ofFinite I
    have hz (i) : 0 < z i :=
      pos_of_mul_pos_left ((ha i).symm ▸ mul_pos hc (hx i)) (scale_pos _).le
    (h ⟨x,hx⟩).transform (h ⟨z,hz⟩) c hc a ha
  comparison {I} _ x y z hx hy hz t ht k :=
    letI := Fintype.ofFinite I
    Market.comparison ⟨t,ht⟩ (h ⟨x,hx⟩) (h ⟨y,hy⟩) (h ⟨z,hz⟩) k

theorem contact : E.Contact := by
  intro f hf
  let X := E.atPrice (1 : Vec Two)
  have m : Market F (1 : Vec Two) X := h 1
  have d : (0:Two) ≠ 1 := by decide
  let p := Label.edge 0 1 d f (hf.mono (subset_univ _))
  have i (u) (e : u ∈ tsupport p.f) : (1 : Vec Two) p.i < scale u * (1 : Vec Two) p.j := by
    simpa [scale] using Real.one_lt_exp_iff.mpr (hf.support e)
  have k : Fits 1 p := by
    unfold Fits zone
    rw [ite_eq_right (show p.i ≠ p.j from d)]
    exact fun u e => Or.inr (i u e).ne
  obtain ⟨ω,-,great⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (m.continuous _ k).continuousOn
  refine ⟨ω,?_⟩
  let c := value 1 X p ω
  suffices (∫ u, f u ∂lam) ≤ c by
    rwa [show c = X.score 0 1 f ω from congrFun (value_edge 1 X (p := p) d) ω] at this
  by_contra! lt
  have pos : 0 ≤ c := integral_nonneg p.test.nonneg
  have v (x) : max (c-value 1 X p x) 0 = c-value 1 X p x :=
    max_eq_left (sub_nonneg.mpr (great (mem_univ x)))
  have quote := m.call [p] (by simpa) c
  simp only [List.map_singleton,List.sum_singleton,v] at quote
  rw [Mean.expect_sub,Mean.expect_const,m.mean k d,
    avg_left (fun x e => (i x e).le),Vec.one_apply,one_mul] at quote
  exact (strictQuote F _ _ d _ hf.support pos lt).ne quote.symm

end Broker
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
