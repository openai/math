module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Claim
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Arch
import OAI.NumberTheory.Transcendence.MumfordTate.D.Core
import OAI.NumberTheory.Transcendence.MumfordTate.D.Grid
import OAI.NumberTheory.Transcendence.MumfordTate.D.Protocol
import OAI.NumberTheory.Transcendence.Torsion.WTor
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Proof of paper 1 thm:D on realization systems

From the §L archimedean bounds and §E measured motion, we deduce tightness on
every measurement, via the contradiction of `D.Protocol`. We then pass through
subquotients and twist. Finally we extract the theorem and interfaces.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Matrix Groups Filter ExpScale

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {K : IntermediateField ℚ ℂ} [NumberField K]

section Measured

variable (s : ExpScale ℕ) (f : ℕ → n → ℂ)

omit [Fintype n] in
lemma light_graph (hf : ∀ a, s.OfLight K (fun i => f i a)) (p a b : n) :
    s.OfLight K fun i => graph p (f i) a b := by
  simp only [graph_apply]
  refine (s.ofLight_const ?_).sub (OfLight.mul ?_ (hf b))
  · split
    · exact K.one_mem
    · exact K.zero_mem
  · by_cases h : a = p
    · simpa only [ite_eq_left h] using (hf p).inv
    · simp only [ite_eq_right h]
      exact s.ofLight_const K.zero_mem

lemma measured_stable [L.ComplexityTheorem] [E.MeasuredMotion] (hc : L.Arch.Claim)
    (hf : ∀ a, s.OfLight K (fun i => f i a))
    (C : L.Core n m) (ρ : GQ →* GL n ZHat)
    (hρ : Continuous ρ) (hl : L.AllLevels C ρ) :
    ∀ ℓ σ, σ ∈ GK K → MatStable (realize ρ ℓ σ).val (core s C.P f) := by
  by_cases h : flat s f = ⊤
  · rw [core_top _ _ _ h]
    exact fun _ _ _ _ _ => trivial
  obtain ⟨p, hp⟩ := exists_pivot s h
  have : Nonempty n := ⟨p⟩
  obtain ⟨W, hW, hC⟩ := core_summand s C.P f
  rw [hC]
  by_contra hn
  have hm := E.MeasuredMotion.moves C ρ hρ hl _ (isOpen_GK K) W hn
  obtain ⟨B, hB⟩ := L.ComplexityTheorem.finite C
  obtain ⟨e, t, _, hb⟩ := hc
  have bound (a : ℝ) (ha : 1 ≤ a) : ∃ cost ≥ 0, L.Arch.Bound C.P ρ e a cost :=
    ⟨_, le_max_left .., hb n m C ρ hl _ hB a _ ha (le_max_right ..)⟩
  have light := light_graph s f hf p
  have mild : s.Mild f := mild_pi.mpr fun a => (hf a).mild
  let Λ (i) : Matrix n n qbar :=
    of fun a b => ⟨_, nf_le_qbar K ((light a b).mem i)⟩
  obtain ⟨Λ', hfix, hkill, ht⟩ := perturb s hp
  refine compression_obstruction s hρ bound _ (isOpen_GK K) W.tor.toAddSubgroup
    (hm.mono fun _ h _ => h) _ ?_ p Λ ?_ Λ' hfix hkill ?_
    (fun x y => (light x y).mild) ht
    (good_graph s C.P _ f mild ?_ p hp)
  · refine ⟨W.cost, fun x hx k hk => ?_⟩
    obtain ⟨v, hv, bv, hk⟩ := W.net hx hk
    rw [← hW] at hv
    exact ⟨v, hv, bv, by rw [← neg_sub, smul_neg, hk, neg_zero]⟩
  · intro i g hg
    exact Matrix.ext fun a b => (mem_GK K).mp hg _ ((light a b).mem i)
  · exact affineHeightO fun ⟨a, b⟩ => (s.heightO_map qbar.val _).mp (light a b).height
  · intro v hv
    change v ∈ zoneRat s C.P f at hv
    rw [hW, W.mem_over] at hv
    exact hv.map QZ.mk

lemma measured_tight [L.ComplexityTheorem] [E.MeasuredMotion] (hc : L.Arch.Claim)
    (X : Sys ⊥ n) (C : L.Core n m) (ρ : GQ →* GL n ZHat)
    (h : M.Realizes X C ρ) :
    Tight (X.base (bot_le : ⊥ ≤ K)) := by
  intro s f hf ℓ σ
  rw [RSys.base_P, h.period, RSys.base_rho, h.rho]
  exact measured_stable s f hc hf C ρ h.continuous h.levels ℓ σ σ.2

end Measured

section Transport

variable {X : Sys K n} {Y : Sys K m}

variable {A : Matrix m n ℂ}

omit [DecidableEq n] [Fintype n] [DecidableEq m] in
lemma light_vecMul (s : ExpScale ℕ) (g : ℕ → m → ℂ)
    (hg : ∀ a, s.OfLight K (fun i => g i a)) (hA : IsRationalPoint K A) (b) :
    s.OfLight K (fun i => (g i ᵥ* A) b) :=
  ofLight_sum fun a _ => (hg a).mul (s.ofLight_const (isRationalPoint_iff_mem.mp
    (isRationalPoint_matrix_iff.mp hA a b)))

omit [NumberField K] in
lemma core_hom (hA : X.IsHom Y A) (s : ExpScale ℕ) (g : ℕ → m → ℂ) :
    ∀ v, v ∈ core s X.P (fun i => g i ᵥ* X.dR Y A) ↔
      A *ᵥ v ∈ core s Y.P g := by
  apply core_pull _ _ _ _ _ _ hA.rat
  intro v
  have h : X.dR Y A * X.P.val = Y.P.val * A := by
    rw [RSys.dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  simp only [mem_zone, ← dotProduct_mulVec, mulVec_mulVec, h]

lemma tight_quotient (hX : Tight X) (hA : X.IsHom Y A)
    (he : Function.Surjective A.mulVec) : Tight Y := by
  intro s g hg ℓ σ v hv
  obtain ⟨v, rfl⟩ := he v
  rw [mulVec_mulVec, ← hA.rho_comm, ← mulVec_mulVec]
  rw [← core_hom hA] at hv ⊢
  exact hX s _ (light_vecMul s g hg hA.rat_dR) _ _ v hv

lemma tight_sub (hY : Tight Y) (hA : X.IsHom Y A)
    (hi : Function.Injective A.mulVec) : Tight X := by
  have hi' : Function.Injective (X.dR Y A).mulVec := by
    intro v w h
    simp only [RSys.dR, ← mulVec_mulVec] at h
    exact (glLinear X.P⁻¹).injective (hi ((glLinear Y.P).injective h))
  obtain ⟨B, hB, hBA⟩ := hA.rat_dR.exists_leftInverse hi'
  intro s f hf ℓ σ v hv
  have e := core_hom hA s (fun i => f i ᵥ* B)
  simp only [vecMul_vecMul, hBA, vecMul_one] at e
  rw [e] at hv ⊢
  rw [mulVec_mulVec, hA.rho_comm, ← mulVec_mulVec]
  exact hY s _ (light_vecMul s f hf hB) _ _ _ hv

lemma tight_subquotient (hY : Tight Y) (h : X.Subquotient Y) : Tight X := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := h
  exact tight_quotient (tight_sub hY h1 h2) h3 h4

lemma core_smul (s : ExpScale ℕ) (f : ℕ → n → ℂ) (a : ℂˣ) (P : GL n ℂ) :
    core s (a • P) f = core s P f := by
  ext
  simp only [core_end, mem_zone, Units.val_smul, Units.smul_def, smul_mulVec,
    dotProduct_smul, smul_eq_mul, tiny_const_mul_iff s _ a.ne_zero]

omit [NumberField K] in
lemma tight_untwist (t : Sys K Unit) (d : ℤ) (h : Tight (X.tateTwist t d)) : Tight X := by
  intro s f hf ℓ σ v hv
  specialize h s f hf ℓ σ v
  rw [RSys.tateTwist_P, core_smul, RSys.tateTwist_rho, Units.val_smul, Units.smul_def,
    smul_mulVec, Submodule.smul_mem_iff _ (Units.ne_zero _)] at h
  exact h hv

end Transport

lemma geo_tight [L.ComplexityTheorem] [E.MeasuredMotion] (hc : L.Arch.Claim)
    (geo : GeoPred) (t : Sys ⊥ Unit) (hg : GeoClosed geo)
    (hm : M.Measures geo t M.trivialAppend)
    (X : Sys K n) (hX : geo K X) : Tight X := by
  have hb : ⊥ ≤ K := bot_le
  obtain ⟨_, Y, hY, hq⟩ := hg.descend hX
  obtain ⟨d, T, F, i1, i2, i3, i4, Z, C, ρ, _, hr, _, hs⟩ := (hm ⟨2, Nat.prime_two⟩ Y hY).exists
  apply tight_subquotient _ hq
  apply tight_untwist (t.base hb) d
  exact tight_subquotient (measured_tight hc Z C ρ hr) (hs.restrict hb (RI.res hb))

section Consequences

open Asymptotics Topology

variable {X : Sys K n}
omit [NumberField K]

lemma stable_zoneRat (h : Tight X) (s : ExpScale ℕ) (f : ℕ → n → ℂ)
    (hf : ∀ a, s.OfLight K (fun i => f i a)) :
    IsStable X (zoneRat s X.P f) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro ℓ g hg v hv
  change g.val *ᵥ v ∈ core s X.P f
  apply zClosure_minimal (t := {g : GL n ℂ | g.val *ᵥ v ∈ core s X.P f})
    (Set.range_subset_iff.mpr fun σ => h s f hf ℓ σ v hv) _ hg
  obtain ⟨W, _, hW⟩ := core_summand s X.P f
  have hr : Regular fun g : GL n ℂ => g.val *ᵥ v :=
    regular_units_val.matrix_mulVec regular_const
  simp only [hW, W.mem_over_proj]
  exact (regular_const.matrix_mulVec hr).zClosed_eq hr

def fixedScale : ExpScale ℕ :=
  ⟨Ultrafilter.of atTop, (↑), tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)⟩

lemma stable_fixed (h : Tight X) (f : n → ℂ) (hf : ∀ a, f a ∈ K) :
    IsStable X {v | f ⬝ᵥ (X.P.val *ᵥ ofRat v) = 0} := by
  convert stable_zoneRat h fixedScale (fun _ => f) (fun a => fixedScale.ofLight_const (hf a))
  ext
  simp [mem_zoneRat, mem_zone, tiny_const]

lemma kernel_fixed (h : Tight X) : X.KernelLemma := by
  intro f v hf hv he ℓ σ
  have hv' : v ∈ core fixedScale X.P (fun _ => f) := by
    rwa [core_point _ _ _ _ hv, mem_zone, tiny_const]
  have h' := core_le fixedScale X.P (fun _ => f)
    (h fixedScale (fun _ => f) (fun a => fixedScale.ofLight_const
      (isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp hf a))) ℓ σ v hv')
  rwa [mem_zone, tiny_const] at h'

lemma lt_rate (B : ℝ) (hB : 0 < B) (z : ℂ) (c : ℝ) :
    (c : EReal) < rate B z ↔ ‖z‖ < Real.exp (-c * B) := by
  by_cases h : z = 0
  · simp [rate, h, Real.exp_pos]
  · rw [rate, ite_eq_right h, EReal.coe_lt_coe_iff, neg_mul, neg_mul, lt_neg,
      inv_mul_lt_iff₀ hB, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
    ring_nf

lemma tiny_rate (s : ExpScale ℕ) (z : ℕ → ℂ) :
    s.Tiny z ↔ Tendsto (fun i => rate (s.B i) (z i)) s.U (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  constructor
  · intro h c
    filter_upwards [s.tendsto.eventually (eventually_gt_atTop 0),
      s.eventually_lt_exp (h (-c - 1)) (sub_lt_self _ zero_lt_one)] with i h1 h2
    rwa [lt_rate _ h1]
  · intro h
    refine s.tiny_iff_pos.mpr fun c _ => ?_
    filter_upwards [s.tendsto.eventually (eventually_gt_atTop 0), h c] with i h1 h2
    rwa [lt_rate _ h1] at h2

lemma thmD (h : Tight X) : ThmD X := by
  refine ⟨stable_fixed h, ?_⟩
  intro B hB f hf hh a ha
  let s : ExpScale ℕ := ⟨Ultrafilter.of atTop, B, hB.mono_left (Ultrafilter.of_le _)⟩
  have hs : (s.U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have he : {v | a v = ⊤} = (zoneRat s X.P f : Set (n → ℚ)) := by
    ext v
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_zoneRat, mem_zone, tiny_rate]
    have hv := (ha v).mono_left hs
    exact ⟨fun e => e ▸ hv, tendsto_nhds_unique hv⟩
  rw [he]
  exact stable_zoneRat h s f fun i => ⟨fun j => hf j i, (hh i).mono hs⟩

end Consequences

public theorem Claim.assemblyStep [L.ComplexityTheorem] [E.MeasuredMotion] (hc : L.Arch.Claim) :
    Claim := by
  intro geo t hg hm
  exact ⟨fun _ _ _ _ _ X hX => kernel_fixed (geo_tight hc _ t hg hm X hX),
    fun _ _ _ _ _ X hX => (geo_tight hc _ t hg hm X hX).rigid,
    fun _ _ _ _ _ X hX => thmD (geo_tight hc _ t hg hm X hX)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.D
