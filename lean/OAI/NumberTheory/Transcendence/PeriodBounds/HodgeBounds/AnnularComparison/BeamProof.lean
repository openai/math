module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Beam
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SlipProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.BalancedCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Beam

open Compression OAI.NumberTheory.Transcendence.Schanuel.Circuit Bins Filter _root_.Topology TemperatureCalibration
open scoped Alphabet

universe u

variable [Digit] {X : Type} [Alphabet X] {ι : Type} {m : ValuedScale ι}
  {W : Safe m → Type u} [Wires W] [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
  (E : TemperatureCalibration W) {B : Sites m}
  {P Q : Cuts B.scale X} {x y d l t s : ℝ}

private lemma across (hP : Rate P x) (hQ : Rate Q y)
    (hl : d ≤ l) (ht : l ≤ t) (hs : l ≤ s)
    (h : ∀ i, Fair (fun z => ((P i).key z, (Q i).key z))) :
    dist (E.sample P d l t) (E.sample Q d l s) ^ 2 =
      B.v / 2 * ((t - l)^2 * x + (s - l)^2 * y) := by
  let L := Key P
  let R := Key Q
  choose D c alpha hc using fun i => (h i).split
  let M := post m D
  -- Shared chart L | R | tail.
  let a (i) : L i × (R i × M i) ≃ B.row X i :=
    (Equiv.prodAssoc ..).symm.trans (c i).symm
  let b (i) : R i × (L i × M i) ≃ B.row X i :=
    (Equiv.prodAssoc ..).symm.trans
      (((Equiv.prodComm ..).prodCongr (.refl _)).trans ((Equiv.prodAssoc ..).trans (a i)))
  have u i x' y' z :
      ((P i).key (a i (x',y',z)), (Q i).key (a i (x',y',z))) = (x',y') :=
    (hc i _).symm.trans (congrArg Prod.fst ((c i).apply_symm_apply ((x',y'),z)))
  have p := key_cal hP
  have q := key_cal hQ
  have n : M.Neat :=
    ((B.neat_row X).equiv (Y := L ◇ (R ◇ M)) (fun i => (a i).symm)).snd.snd
  have ha i z : (P i).key (a i z) = z.1 :=
    congrArg Prod.fst (u i ..)
  have hb i z : (Q i).key (b i z) = z.1 :=
    congrArg Prod.snd (u i ..)
  let gate : L ◇ (R ◇ M) ⇝ B.row X := AdmissibleGate.perm a
  have left : E.sample P d l t = run gate
      (E.heat L d t ⊠ (E.heat R d l ⊠ E.heat M d l)) := by
    rw [E.pack_heat q.neat n hl]
    exact E.sample_via hP (q.neat.pair n) a ha hl ht
  have right : E.sample Q d l s = run gate
      (E.heat L d l ⊠ (E.heat R d s ⊠ E.heat M d l)) := by
    rw [E.sample_via hQ (p.neat.pair n) b hb hl hs, ← E.pack_heat p.neat n hl]
    unfold gate
    state_circuit
    hatch!
    intros
    rfl
  rw [left, right, dist_run, sq_pack, sq_pack,
    E.dist_heat_sq p (hl.trans ht) hl, E.dist_heat_sq q hl (hl.trans hs), dist_self]
  ring

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

private lemma mask (hQ : Rate Q y) (hl : d ≤ l) (hs : l ≤ s)
    {g : ι → Prop} (hg : ∀ᶠ i in m.U, g i) :
    ∃ R : Cuts B.scale X, Rate R y ∧
      E.sample Q d l s = E.sample R d l s ∧
      ∀ i, (g i ∧ R i = Q i) ∨ R i = Cut.none _ := by
  classical
  let R : Cuts B.scale X := fun i => if g i then Q i else Cut.none _
  have hR : Rate R y := by
    refine Tendsto.congr' ?_ hQ
    filter_upwards [hg] with i hi
    rw [show R i = Q i from ite_eq_left hi]
  have k (i) : Refines (Q i).key (R i).key := by
    by_cases j : g i
    · rw [show R i = Q i from ite_eq_left j]
    · rw [show R i = Cut.none _ from ite_eq_right j]
      exact fun _ _ _ => rfl
  refine ⟨R,hR,?_,?_⟩
  · simpa using E.dist_sample_exact hQ hR k hl hs hl hs
  · intro i
    by_cases h : g i
    · exact .inl ⟨h,ite_eq_left h⟩
    · exact .inr (ite_eq_right h)

private lemma apart (hP : Rate P x) (hQ : Rate Q y)
    (hl : d ≤ l) (ht : l ≤ t) (hs : l ≤ s)
    (h : Tendsto (fun i => error (fun z => ((P i).key z, (Q i).key z))) m.U (𝓝 0)) :
    dist (E.sample P d l t) (E.sample Q d l s) ^ 2 =
      B.v / 2 * ((t - l)^2 * x + (s - l)^2 * y) := by
  choose! σ joint small using fun i hi =>
    Slip.rebalancings.pair (Repertoire.classes (P i)) (Repertoire.classes (Q i))
      (Repertoire.card_dvd_of_tv (fun z => ((P i).key z, (Q i).key z)) hi)
  have g := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  let S : Cuts B.scale X := fun i => (P i).pre (σ i)
  have hS : Rate S x := hP
  have k : Nested S P := ⟨σ, fun _ _ _ => id,
    squeeze_zero' (.of_forall fun _ => Law.prob_nonneg ..) (g.mono small) h⟩
  obtain ⟨R,hR,e,w⟩ := mask E hQ hl hs g
  rw [← E.sample_eq hS hP k hl ht, e]
  refine across E hS hR hl ht hs fun i => ?_
  rcases w i with ⟨hi, eq⟩|eq
  · rw [eq]
    exact joint i hi
  · rw [eq]
    exact (fair_equiv (Equiv.prodPUnit _).symm).comp (Repertoire.classes (S i))

private lemma hence (hP : Rate P x) (hQ : Rate Q y)
    (hl : d ≤ l) (ht : l ≤ t) (hs : l ≤ s) :
    Rule E B P Q x y d l t s where
  length := by
    rw [← E.sample_diag hP hl, E.dist_sample_exact hP hP (fun _ => .refl _) hl le_rfl hl ht]
    ring
  nested h := by
    obtain ⟨R,hR,e,w⟩ := mask E hQ hl ht h
    have k (i) : Refines (P i).key (R i).key := by
      rcases w i with ⟨hi, eq⟩|eq
      · rw [eq]; exact hi
      · rw [eq]; exact fun _ _ _ => rfl
    rw [e, E.dist_sample_exact hP hR k hl ht hl ht]
    ring
  independent := apart E hP hQ hl ht hs

omit [Digit] in
public theorem claim : Claim.{u} where
  rule E _ _ _ _ _ _ _ _ _ _ _ := hence E
  for_patch f g := Repertoire.card_dvd_of_tv (fun z => (f z,g z))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Beam
