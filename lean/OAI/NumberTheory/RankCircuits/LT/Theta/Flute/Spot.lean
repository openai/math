module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Reed
public import OAI.NumberTheory.RankCircuits.LT.Base.Degree

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


namespace B

/-- Standard additive character of one block. -/
def ψ : AddChar (B K r) ℂ :=
  (Ground.ψ r).compAddMonoidHom (trace r).toAddMonoidHom

lemma ψ_def (x : B K r) : ψ x = Ground.ψ r (trace r x) := rfl

@[fun_prop] lemma continuous_ψ : Continuous (ψ (K:=K) (r:=r)) :=
  (Ground.continuous_ψ r).comp continuous_trace

lemma norm_ψ (x : B K r) : ‖ψ x‖ = 1 := Ground.norm_ψ _ _

lemma ψ_iso (f : K ≃+* L) (x : B K r) :
    ψ (map r f.toRingHom x) = ψ x := by
  rw [ψ_def, ψ_def]
  congr 1
  apply (algebraMap (Ground r) (Air r)).injective
  rw [trace_eq, trace_eq]
  simp_rw [map_apply]
  refine Fintype.sum_equiv
    ⟨(·.comp f.toRingHom), (·.comp f.symm.toRingHom), ?_, ?_⟩ _ _ (fun _ => rfl)
  · intro b
    exact Emb.ext fun a => congrArg b (f.apply_symm_apply a)
  · intro b
    exact Emb.ext fun a => congrArg b (f.symm_apply_apply a)

lemma ψ_diag (x : K) :
    ψ (diag r x) = Ground.ψ r ↑(Algebra.trace ℚ K x) := by
  rw [ψ_def, trace_diag]



lemma trace_norm_le (x : B K (some p)) :
    ‖trace (some p) x‖ ≤ ‖x‖ := by
  rw [← norm_algebraMap' (Air (some p)), trace_eq]
  obtain ⟨a, _, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ x
  exact h.trans (x.norm_apply_le _)

lemma ψ_of_norm_le_one {x : B K (some p)} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  rw [ψ_def]
  exact Ground.ψ_some_one.mpr ((trace_norm_le x).trans h)

lemma isLocallyConstant_ψ :
    IsLocallyConstant (ψ (K:=K) (r:=some p)) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_⟩
  intro y hy
  rw [← div_eq_one_iff_eq (ψ.val_isUnit _).ne_zero, ← ψ.map_sub_eq_div]
  exact ψ_of_norm_le_one (by rw [← dist_eq_norm]; exact hy.le)

lemma zero_of_ψ (x : B K r) (h : ∀ y, ψ (x*y)=1) : x=0 := by
  refine trace_separates fun a => ?_
  by_contra hn
  obtain ⟨z,hz⟩ := Ground.ψ_nontrivial r
  have := h ((z / trace r (x * diag r a)) • diag r a)
  rw [mul_smul_comm, ψ_def, map_smul, smul_eq_mul, div_mul_cancel₀ z hn] at this
  exact hz this

end B


namespace Spot
variable (v : Spot K r)

def ψ : AddChar v.F ℂ :=
  B.ψ.compAddMonoidHom v.send.toAddMonoidHom

lemma ψ_send (x : v.F) : B.ψ (v.send x) = v.ψ x := rfl

lemma norm_ψ (x : v.F) : ‖v.ψ x‖ = 1 := B.norm_ψ _

@[fun_prop] lemma continuous_ψ : Continuous v.ψ :=
  B.continuous_ψ.comp v.continuous_send

lemma ψ_of_norm_le_one (v : Spot K (some p)) {x : v.F} (h : ‖x‖ ≤ 1) :
    v.ψ x = 1 :=
  B.ψ_of_norm_le_one (by simpa)

lemma isLocallyConstant_ψ (v : Spot K (some p)) : IsLocallyConstant v.ψ :=
  B.isLocallyConstant_ψ.comp_continuous v.continuous_send

lemma ψ_scalar (x : Ground r) :
    v.ψ (algebraMap _ _ x) = Ground.ψ r (v.deg * x) := by
  rw [← ψ_send, B.ψ_def]
  congr 1
  apply (algebraMap (Ground r) (Air r)).injective
  let c := algebraMap (Ground r) (Air r) x
  have key (a : Emb K) :
      (v.send (algebraMap _ _ x)) a = if a ∈ v.fiber then c else 0 := by
    simp only [mem_fiber]
    split
    next h => rw [← lift_read h, read_send, AlgHom.commutes]
    next h => rw [← lift_read (a:=a) rfl, read_send_of_ne h, map_zero]
  rw [B.trace_eq, map_mul, map_natCast]
  simp_rw [key]
  rw [← Finset.sum_filter]
  simp [c, deg, -mem_fiber]

lemma ψ_nontrivial : ∃ x, v.ψ x ≠ 1 := by
  obtain ⟨x,hx⟩ := Ground.ψ_nontrivial r
  use algebraMap _ _ (x / v.deg)
  rw [ψ_scalar, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr v.deg_pos.ne')]
  exact hx


lemma ψ_real (v : Spot K none) (h : v.deg = 1) (x : v.F) :
    v.ψ x = Complex.exp ((v.real h x : ℂ) * (2 * Real.pi * Complex.I)) := by
  obtain ⟨y, rfl⟩ := (v.ground h).symm.surjective x
  rw [v.real_def, RingEquiv.apply_symm_apply, ground_symm, ψ_scalar]
  simp only [h, Nat.cast_one, one_mul]
  rfl

lemma ψ_cplx (v : Spot K none) (h : v.deg = 2) (x : v.F) :
    v.ψ x = Complex.exp ((v.cplx h x).re * (4 * Real.pi * Complex.I)) := by
  rw [← ψ_send, B.ψ_def, Ground.ψ_none]
  let y := v.send x
  let z := v.cplx h x
  have key (a : Emb K) :
      Complex.re (y a) = if a ∈ v.fiber then z.re else 0 := by
    simp only [mem_fiber]; split
    next e =>
      obtain ⟨g,rfl⟩ := of_eq.mp (v.of_rep.trans e.symm)
      rw [B.equiv, ← embed_read]
      dsimp [y,z]
      rw [read_send,cplx_apply]
      rcases galAir_arch g with rfl|rfl <;> rfl
    next e =>
      rw [← lift_read (a:=a) rfl]
      dsimp [y]
      rw [read_send_of_ne e, map_zero]
      rfl
  have tr : (B.trace none y : ℝ) = 2 * z.re := by
    change Complex.re (algebraMap (Ground none) (Air none) (B.trace none y)) = _
    rw [B.trace_eq]
    change Complex.re (∑ a : Emb K, (y a : ℂ)) = _
    rw [Complex.re_sum]
    simp_rw [key]
    rw [← Finset.sum_filter]
    have : v.fiber.card = 2 := h
    simp [this, -mem_fiber]
  rw [tr]
  push_cast
  congr 1
  unfold z
  ring


lemma bounded_dual {s : Set v.F} (h : s ∈ 𝓝 0) :
    ∃ C, ∀ x, (∀ y ∈ s, v.ψ (x*y) = 1) → ‖x‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨z,hz⟩ := v.ψ_nontrivial
  use ‖z‖ / r
  intro x hx
  by_contra! e
  have x0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) e)
  rw [div_lt_iff₀ hr, mul_comm] at e
  apply hz
  rw [← mul_div_cancel₀ z x0]
  apply hx
  apply hs
  simpa [Metric.mem_ball, div_lt_iff₀ (norm_pos_iff.mpr x0)]

end Spot

lemma B.ψ_spots (x : B K r) : B.ψ x = ∏ v : Spot K r, v.ψ (v.read x) := by
  have e : ∑ v : Spot K r, v.send (v.read x) = x := by
    refine B.ext_spot fun w => ?_
    rw [map_sum]
    rw [Fintype.sum_eq_single w]
    · simp
    · intro v h; exact Spot.read_send_of_ne h.symm _
  conv_lhs => rw [← e]
  generalize (Finset.univ : Finset (Spot K r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih, a.ψ_send]
