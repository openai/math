module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Node
public import OAI.NumberTheory.RankCircuits.XL.Reef.Cusp
public import OAI.NumberTheory.RankCircuits.XL.Reef.GoodTrace
public import OAI.NumberTheory.RankCircuits.XL.Reef.Based
public import OAI.NumberTheory.RankCircuits.XL.Reef.GeometryProof

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

namespace Buoy
variable (b : Buoy W V)
include b

lemma good [(shoal W).IsElliptic] : V.Ur q ∧ V.trFr q = echo (shoal W) := by
  have := (sea W).elliptic
  constructor
  · exact all_fixed_iff.mp (fun v => b.fixed (fun k => (sea W).exists_spec _))
  exact b.probe.good_trace b.toMesh (sea W).reduce
    (fun k v h => (sea W).reduce_inj (b.ink k) (b.kill ..) (smul_zero _) (by rw [h,map_zero]))
    (fun k v => by
      rw [fro,← b.action]
      exact ((sea W).spec_reduce _).unique (spec_frob ((sea W).spec_reduce _)))

lemma matches_here [(gulf W).IsElliptic] (ht : Tight W)
    (A : Classic.Atlas) (hs : Shape W (A.good q) (A.trace q)) : A.Here q V := by
  rcases hs with ⟨he,hg,ha⟩ | ⟨hh,hc,hg,ha⟩ | ⟨hf,hg,ha⟩
  · obtain ⟨hu,h⟩ := b.good
    exact ⟨iff_of_true hg hu,fun _ => by rw [ha,h], iff_of_true hu.hasInv (.inl hg),
      fun hn => (hn hg).elim⟩
  · obtain ⟨hu,hv,h⟩ := b.multiplicative hh hc
    have hn : A.trace q ≠ 0 := by rw [ha,pitch]; split <;> decide
    exact ⟨iff_of_false hg hu, fun e => (hg e).elim, iff_of_true hv (.inr hn),
      fun _ _ => by rw [ha,h]⟩
  · have hv := b.additive hf ht
    exact ⟨iff_of_false hg (fun hu => hv hu.hasInv), fun e => (hg e).elim,
      iff_of_false hv (not_or.mpr ⟨hg, fun h => h ha⟩), fun _ h => (h ha).elim⟩

end Buoy

/-- Proof of Tate realization and local matches. -/
theorem ledge : Ledge := by
  let := geometry
  refine ⟨tate,based,?_⟩
  intro E hE
  obtain ⟨A,hA,hpoly⟩ := Pier.exists_atlas E
  refine ⟨A,?_,hpoly⟩
  intro p hp V hv q hq
  obtain ⟨W,hh,ht,hs⟩ := hA q
  have := hh.gulf_elliptic
  obtain ⟨b⟩ := hv.buoy hh hp hq
  exact b.matches_here ht A hs

end OAI.NumberTheory.RankCircuits.XL.Reef
