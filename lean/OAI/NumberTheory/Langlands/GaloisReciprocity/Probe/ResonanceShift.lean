module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Resonance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.SignalBasic
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.AbsGal.AbsIndex
import Mathlib.MeasureTheory.Group.Integral

/-!
# Transmitting resonance to the compact signal

Given continuous inertia lifts to K for each q: at a sufficiently high
resonant ordinary toll c,

* `H` has zero mean.
* `theta` satisfies a nontrivial cosine relation at some element of the
  last upper group (later used against spectral costs).

Threshold chosen after spectral blocks, before modulation.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open MeasureTheory.Langlands
open Set Filter _root_.MeasureTheory
open scoped Topology ComplexConjugate

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma Cosine.mean_zero {f : G → ℝ} {h : G} {z : ℝ} (he : Cosine f h z)
    (hc : Continuous f) (hz : z ≠ 2) :
    (∫ g, f g ∂haarProb G) = 0 := by
  have hi k : Integrable (fun g => f (k*g)) (haarProb G) :=
    (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := integral_add (hi h) (hi h⁻¹)
  simp_rw [he _, integral_smul, integral_mul_left_eq_self, smul_eq_mul, ← two_mul] at e
  by_contra hn
  exact hz (mul_right_cancel₀ hn e)

end

lemma Cosine.comp {G H E : Type} [Group G] [Group H] [Add E] [SMul ℝ E]
    {f : H → E} (φ : G →* H) {g : G} {z : ℝ} (h : Cosine f (φ g) z) :
    Cosine (fun x => f (φ x)) g z := by
  intro x; dsimp only; rw [map_mul, map_mul, map_inv, h _]

private lemma inv_shift {G X : Type} [Group G] {f : G → X} {h : G}
    (e : ∀ g, f (h*g) = f g) (g) : f (h⁻¹*g) = f g := by
  rw [← e (h⁻¹*g), mul_inv_cancel_left]

namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
  {d : ProbeData ι S} {m : Modulation S} {z : ℝ}

lemma joint_cosine {h : S} (hi : d.Invar h) (hb : Cosine m.b h z)
    (i j) : Cosine (d.joint m i j) h z := by
  intro g
  unfold joint
  rw [hi.1, hi.2, inv_shift hi.1, inv_shift hi.2, ← add_mul, ← add_mul,
    ← Complex.ofReal_add, hb, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  simp only [mul_assoc]

lemma Basic.r_cosine (hd : d.Basic) (hm : m.Basic) {h : S}
    (hi : d.Invar h) (hb : Cosine m.b h z) (i j) :
    Cosine (d.r m i j) h z := by
  intro g
  have hc := (hd.lc_joint hm i j).continuous
  have hx k : Integrable (fun a => conj (d.joint m i j a) * d.joint m i j (k*a))
      (haarProb S) :=
    ((Complex.continuous_conj.comp hc).mul
      (hc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [r, r, r, ← integral_add (hx _) (hx _), ← integral_smul]
  congr 1
  ext a : 1
  rw [← mul_add, mul_assoc, mul_assoc, joint_cosine hi hb i j, mul_smul_comm]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {P : d.I ⊕ d.J → Param (galMask K S)}

lemma Basic.H_cosine (hd : d.Basic) (hm : m.Basic) (h : galMask K S)
    (hi : d.Invar (galMask.gal K S h)) (hb : Cosine m.b (galMask.gal K S h) z)
    (hP : ∀ i k, d.block P i (h*k) = d.block P i k) :
    Cosine (d.H P m) (h : K) z := by
  have in_mask : Cosine (d.HMask P m) h z := by
    intro k
    unfold HMask
    rw [← add_div, ← Complex.add_re, smul_eq_mul, ← mul_div_assoc,
      ← smul_eq_mul z, ← Complex.smul_re]
    simp only [← Finset.sum_add_distrib, map_mul, map_inv, hP, inv_shift (hP _),
      ← add_mul, hd.r_cosine hm hi hb _ _ _, Finset.smul_sum, smul_mul_assoc]
  intro k
  by_cases hk : k ∈ galMask K S
  · have e := in_mask ⟨k, hk⟩
    simp only [← d.H_coe] at e
    exact e
  · have hx (g : galMask K S) : (g : K)*k ∉ galMask K S :=
      mt (((galMask K S).toSubgroup.mul_mem_cancel_left g.property).mp) hk
    rw [d.H_notMem P m hk, d.H_notMem P m (hx h)]
    change 0 + d.H P m ((↑(h⁻¹) : K)*k) = _
    rw [d.H_notMem P m (hx _), smul_zero, add_zero]

lemma Basic.theta_cosine [MeasurableSpace K] [BorelSpace K] (hd : d.Basic) (hm : m.Basic)
    {g : K} (h : ∀ u, Cosine (d.H P m) (u*g*u⁻¹) z) :
    Cosine (d.theta P m) g z := by
  intro k
  have hi (v : K) : Integrable (fun u => d.H P m (u*v*u⁻¹)) (haarProb K) :=
    ((hd.continuous_H hm P).comp
      ((continuous_id.mul continuous_const).mul continuous_id.inv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [theta, theta, theta, ← integral_add (hi _) (hi _), ← integral_smul]
  congr 1; ext u
  exact (h u).comp (MulAut.conj u).toMonoidHom k

private lemma small_shift {G I : Type} [Group G] [TopologicalSpace G] [Finite I]
    (S : OpenSubgroup G) (P : I → Param S) :
    ∃ V ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ V →
      ∀ x : S, (x : G) ∈ H → ∀ i y, (P i).char (x*y) = (P i).char y := by
  choose U hU h using fun i => (P i).isContinuous_rep.exists_small
  have : (⋂ i, U i) ∈ 𝓝 (1 : S) := iInter_mem.mpr hU
  rw [nhds_subtype_eq_comap] at this
  obtain ⟨V, hV, hVU⟩ := this
  refine ⟨V, hV, fun H hH x hx i y => ?_⟩
  have he : (P i).rep.ρ x = 1 :=
    h i (H.subgroupOf S.toSubgroup) (fun _ ht => mem_iInter.mp (hVU (hH ht)) i) hx
  rw [← (P i).char_rep, FRep.char, FRep.char, map_mul, he, one_mul]

private lemma small_conjugates {V : Set K} (hV : V ∈ 𝓝 1) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ u, u*k*u⁻¹ ∈ V := by
  obtain ⟨W, hwv, ho, hone⟩ := mem_nhds_iff.mp hV
  have hopen : IsOpen {p : K × K | p.2*p.1*p.2⁻¹ ∈ W} :=
    ho.preimage ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  have hsub : {(1:K)} ×ˢ (univ : Set K) ⊆ {p : K × K | p.2*p.1*p.2⁻¹ ∈ W} := by
    rintro ⟨k,u⟩ ⟨(rfl : k = 1), -⟩; simpa
  obtain ⟨A, B, ho, -, ha, hb, he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  filter_upwards [ho.mem_nhds (ha rfl)] with k hk u
  exact hwv (he (mk_mem_prod hk (hb (mem_univ u))))

variable [MeasurableSpace K] [BorelSpace K]

lemma Basic.resonance_shift (hd : d.Basic) (P : d.I ⊕ d.J → Param (galMask K S))
    (q : Nat.Primes) (α : ClosureHom ℚ ℚ_[q.val])
    (e : AbsGal.inertia ℚ_[q.val] →ₜ* K)
    (he : ∀ g, GalCompact.gal K (e g) = α.galMap g) :
    ∃ N : ℕ, ∀ c ≥ N, ∀ m : Modulation S, m.Basic → d.Resonant m q c →
      d.Centered P m ∧
      ∃ w : AbsGal.inertia ℚ_[q.val], (w : Gp q.val) ∈ last q c ∧
        ∃ z ≠ 2, Cosine (d.theta P m) (e w) z := by
  obtain ⟨V, hV, hshift⟩ := small_shift _ P
  have he' : Tendsto e (𝓝 1) (𝓝 (e 1)) := e.continuous.tendsto 1
  rw [map_one] at he'
  have h := he'.eventually (small_conjugates hV)
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨U, hU, hu⟩ := h
  rw [← eventually_atTop]
  have ht : Tendsto (fun c : ℕ => (c : ℝ) - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (AbsGal.eventually_upper_subset _ hU)]
    with c hc m hm hr
  obtain ⟨v, hv, z, hz, ha⟩ := hr
  let w : AbsGal.inertia ℚ_[q.val] := ⟨v, AbsGal.upper_le_inertia _ _ hv⟩
  suffices hcos : ∀ u, Cosine (d.H P m) (u*e w*u⁻¹) z from
    ⟨(hcos 1).mean_zero (hd.continuous_H hm P) hz, w, hv, z, hz,
      hd.theta_cosine hm hcos⟩
  intro u
  let β := α.comp (ClosureHom.auto (GalCompact.gal K u)⁻¹)
  obtain ⟨g, hg, hi, hb⟩ := ha β
  have hg' : GalCompact.gal K (u*e w*u⁻¹) = g := by
    rw [map_mul, map_mul, map_inv, he, ← hg]
    simp only [β, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]
    rfl
  let k : galMask K S := ⟨u*e w*u⁻¹, (mem_galMask ..).mpr (hg'.symm ▸ g.property)⟩
  have hkg : galMask.gal K S k = g := Subtype.ext hg'
  refine hd.H_cosine hm k (hkg.symm ▸ hi) (hkg.symm ▸ hb) ?_
  intro i y
  let H := ((last q c).subgroupOf (AbsGal.inertia ℚ_[q.val])).map
    ((MulAut.conj u).toMonoidHom.comp e.toMonoidHom)
  unfold block
  rw [hshift H _ k ⟨w, hv, rfl⟩]
  rintro _ ⟨a, ha, rfl⟩
  exact hu (a := a) (hc ha) u

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
