module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Packet
public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.SatakeEq.FiniteOrbit

import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketOrbit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ClockAngle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Packet equations on actual Frobenius, and finite span. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Langlands Langlands.Extensions

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] {n : ℕ}
  {R : FRep ℂ (Fin n → KF K ι)} {h : Times n → R}

open Langlands.SatakeEq _root_.Filter

/-- Packet version of the equations, on actual Frobenius
(rather than some lift agreeing to a prescribed level). -/
@[expose] def PacketEq (R : FRep ℂ (Fin n → KF K ι))
    (l : Filter (FinPlace F)) (powers : Set ℤ) (S : FinPlace F → Multiset ℂ)
    (h : Times n → R) : Prop :=
  ∀ᶠ v in l, ∀ f ∈ frobs K ι v, ∀ a ∈ powers,
    ∑ i, act R (Pi.mulSingle i (f ^ a)) h = (S v).zpowerSum a • h

variable {l : Filter (FinPlace F)} {powers : Set ℤ} {S : FinPlace F → Multiset ℂ}

omit [Stabilizers K] in
private lemma kernel (hr : R.IsContinuous) (i : Fin n) :
    ∀ᶠ q in atTop, ∀ z ∈ (levelMap K ι q).toMonoidHom.ker,
      act R (Pi.mulSingle i z) = 1 := by
  have : SmallKernels K := ⟨LieQuotient.exists_kernel_subset⟩
  let f : ZF K ι →* (Fin n → KF K ι) :=
    (MonoidHom.mulSingle _ i).comp (MonoidHom.snd _ _)
  filter_upwards [levels_frep (hr.comp f ((continuous_mulSingle i).comp continuous_snd))]
    with q hq z hz
  have e : R.ρ (Pi.mulSingle i z.2) = 1 := hq hz
  have t : z.1 = 1 := congrArg Prod.fst (show levelMap K ι q z = 1 from hz)
  ext h s
  rw [act_apply, kPart_mulSingle, tPart_mulSingle, e, t, Pi.mulSingle_one, mul_one]
  rfl

theorem packetEq {m : (Fin n → ZF K ι) → ℂ}
    (hm : IsSolution { motionPlacements K ι with places := l } powers S m)
    (hr : R.IsContinuous) (w : R) : PacketEq R l powers S (packet hm.1 hr w) := by
  have hl := hm.2
  simp only [HasLifts, motionPlacements, eventually_map] at hl
  obtain ⟨q,hq,hk⟩ := (hl.and (eventually_all.mpr (kernel hr))).exists
  filter_upwards [hq] with v hv f hf a ha
  obtain ⟨g,eg,hg⟩ := hv f hf
  have e : levelMap K ι q f = levelMap K ι q g := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact eg
  rw [← packet_eq hm.1 hr w (fun i ↦ Pi.mulSingle i (g ^ a)) _ (hg _ ha)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let z := (g ^ a)⁻¹ * f ^ a
  have hz : levelMap K ι q z = 1 := by simp [z,e]
  rw [show f ^ a = g ^ a * z from (mul_inv_cancel_left ..).symm, Pi.mulSingle_mul,
    map_mul, hk i z hz, mul_one]

private lemma irr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  rw [← dense_addSubgroupClosure_pair_iff, dense_iff_exists_between]
  intro a b hab
  obtain ⟨k,-,l,h⟩ := (_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.frequently_angle hp hq hne zero_lt_one 0 hab).exists
  exact ⟨_,AddSubgroup.mem_closure_pair.mpr
    ⟨k,-l,by simp [zsmul_eq_mul, sub_eq_add_neg]⟩, h⟩

theorem PacketEq.finiteOrbit [PrimeDistribution K]
    (he : PacketEq R cofinite (firstPowers n) S h)
    (hS : ∀ᶠ v in cofinite, (S v).card = n ∧ 0 ∉ S v)
    (hc : Regular R h) (hr : R.IsContinuous) :
    FiniteOrbit (act R) h Set.univ := by
  have late (N : ℕ) : ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ f : ZF K ι,
      f.1.toAdd = Real.log p ∧ PacketStep (act R) h f := by
    have hN : ∀ᶠ v : FinPlace F in cofinite, N < v.q :=
      FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop N)
    obtain ⟨_,v,⟨hd,hN,hs,hv⟩,f,hf,-⟩ := (PrimeDistribution.hits ι
      (isOpen_univ (X := ZF K ι)) Set.univ_nonempty
      (eventually_degreeOne.and ((hN.and (hS.and he)).degreeOne))).exists
    exact ⟨v.q, hN, hd.symm ▸ v.p.property, f, hf.1, S v, hs.1, hs.2, hv f hf⟩
  obtain ⟨p,-,hp,f,ef,hf⟩ := late 0
  obtain ⟨q,lt,hq,g,eg,hg⟩ := late p
  exact hc.finiteOrbit hr hf hg (by rw [ef,eg]; exact irr hp hq lt.ne)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
