module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockAt
public import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Thin lock-invariant profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]
variable {X : B.R.N} {L : T.Lock}

/-- Right invariance at lock level. -/
def FixedDate (L : T.Lock) (f : Profile T.K) : Prop :=
  ∀ g ∈ L.H, f.right (1,g) = f

structure Dot (y : J) (x : (L.prod J).pred X) (c : ℝ) where
  f : Profile T.K
  pos : 0 < f.mass
  fixed : FixedDate L f
  low (u) : f u ≤ c
  local_time (u) : f u ≠ 0 → |u.1.toAdd| < 1
  near (u) : f u ≠ 0 → dist (T.actAt y u ((L.prodSub J).incl x)) ((L.prodSub J).incl x) ≤ c

omit [B.R.NeutralTensor] in
lemma FixedDate.right {f : Profile T.K} (hf : FixedDate L f) (z : T.Z) :
    FixedDate L (f.right z) := by
  intro g hg
  have : z * (1,g) = (1,z.2*g*z.2⁻¹)*z := Prod.ext (by simp) (by simp)
  rw [← Profile.right_mul, this, Profile.right_mul, hf _ (L.normal.conj_mem g hg z.2)]

omit [B.R.NeutralTensor] in
lemma FixedDate.nsmul {f : Profile T.K} (hf : FixedDate L f) (n : ℕ) :
    FixedDate L (n • f) := by
  intro g hg
  ext u
  simp only [Profile.right_apply, Profile.nsmul_apply]
  exact congrArg (fun a : Profile T.K => n • a u) (hf _ hg)

open Set _root_.MeasureTheory TimeGroup

set_option backward.isDefEq.respectTransparency.types false in
theorem dot_nonempty [T.ProductLaws] (y : J) (x : (L.prod J).pred X)
    {c : ℝ} (hc : 0 < c) : Nonempty (Dot y x c) := by
  let a := (L.prodSub J).incl x
  let U := {u : T.Z | |u.1.toAdd| < 1} ∩ {u : T.Z | dist (T.actAt y u a) a < c}
  have ho : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt ((T.continuous_actAt y a).dist continuous_const) continuous_const)
  have ne : U.Nonempty := ⟨1, by simp [U,hc]⟩
  have cp : IsCompact (closure U) := by
    apply isCompact_closure_rect.of_isClosed_subset isClosed_closure
    refine closure_mono (show U ⊆ rect (-1) 1 univ from fun u hu => ?_)
    obtain ⟨h,h'⟩ := abs_lt.mp (show |u.1.toAdd| < 1 from hu.1)
    exact ⟨⟨h,h'.le⟩, trivial⟩
  have pos : 0 < (kappa T.K).real U :=
    ENNReal.toReal_pos (ho.measure_pos _ ne).ne'
      ((measure_mono subset_closure).trans_lt cp.measure_lt_top).ne
  let f := Profile.strip ho.measurableSet cp ⟨c,hc.le⟩
  have mem {u} (h : f u ≠ 0) : u ∈ U := by
    by_contra nh
    exact h (indicator_of_notMem nh (fun _ => c))
  refine ⟨⟨f, ?_, ?_, ?_, fun _ h => (mem h).1, fun _ h => (mem h).2.le⟩⟩
  · unfold f
    rw [Profile.mass_strip]
    exact mul_pos pos hc
  · intro g hg
    have eq : T.actAt y (1,g)⁻¹ a = a := by
      simpa using L.actAt_incl y x (g⁻¹) (L.H.inv_mem hg)
    ext u
    have d : dist (T.actAt y (u * (1,g)⁻¹) a) a = dist (T.actAt y u a) a := by
      rw [T.actAt_mul]
      exact (congrArg (dist _) eq.symm).trans (WireSys.Emb.dist_app ..)
    have mu : u * (1,g)⁻¹ ∈ U ↔ u ∈ U := by
      simp only [U, mem_inter_iff, mem_ofPred_eq, d]
      simp
    simp only [f, Profile.right_apply, Profile.coe_strip]
    by_cases h : u ∈ U
    · rw [indicator_of_mem (mu.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt mu.mp h), indicator_of_notMem h]
  · intro u
    rw [Profile.coe_strip]
    exact indicator_apply_le' (fun _ => le_rfl) (fun _ => hc.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
