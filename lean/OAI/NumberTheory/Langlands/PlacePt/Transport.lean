module

public import OAI.NumberTheory.Langlands.MotionPoint

/-!
# Transport of points

It can be useful to allow *limiting* transport: a compact component
is the limit of compact components of exact movers, even if the time
components escape. This still suffices for transporting stabilizers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Transport in the compact group, allowing limits. -/
def transport (x y : PlacePt K) : Set K :=
  closure {k | ∃ z : TimeGroup K, z • x = y ∧ z.2 = k}

variable {x y u : PlacePt K} {k l : K}

lemma isClosed_transport (x y : PlacePt K) : IsClosed (transport x y) :=
  isClosed_closure

lemma mem_transport (z : TimeGroup K) (h : z • x = y) :
    z.2 ∈ transport x y :=
  subset_closure ⟨z, h, rfl⟩

lemma one_mem_transport (x : PlacePt K) : 1 ∈ transport x x :=
  mem_transport 1 (one_smul _ x)

lemma transport_induction (hk : k ∈ transport x y) (p : K → Prop)
    (hc : IsClosed {k | p k}) (h : ∀ z : TimeGroup K, z • x = y → p z.2) : p k :=
  closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hc hk

lemma inv_mem_transport (hk : k ∈ transport x y) : k⁻¹ ∈ transport y x :=
  transport_induction hk (fun k => k⁻¹ ∈ transport y x)
    ((isClosed_transport ..).preimage continuous_inv)
    (fun z hz => mem_transport z⁻¹ (by rw [← hz, inv_smul_smul]))

lemma mul_mem_transport (hk : k ∈ transport y u) (hl : l ∈ transport x y) :
    k * l ∈ transport x u := by
  refine transport_induction hk (fun k => k * l ∈ transport x u)
    ((isClosed_transport ..).preimage (continuous_mul_const _)) ?_
  intro z hz
  refine transport_induction hl (fun l => z.2 * l ∈ transport x u)
    ((isClosed_transport ..).preimage (continuous_const_mul _)) ?_
  intro w hw
  exact mem_transport (z * w) (by rw [mul_smul, hw, hz])

lemma conj_mem_D {w : TimeGroup K} (hk : k ∈ transport x y) (hw : w ∈ x.D) :
    (1, k) * w * (1, k)⁻¹ ∈ y.D := by
  have hc : Continuous (fun k : K => (1, k) * w * (1, k)⁻¹) := by fun_prop
  refine transport_induction hk (fun k => (1, k) * w * (1, k)⁻¹ ∈ y.D)
    (y.D.isClosed'.preimage hc) ?_
  intro z hz
  have : (1, z.2) * w * (1, z.2)⁻¹ = z * w * z⁻¹ :=
    Prod.ext (by simp [mul_comm]) rfl
  rw [this, mem_D, ← hz, mul_smul, inv_smul_smul, mul_smul, (x.mem_D _).mp hw]

theorem conj_mem_D_iff (hk : k ∈ transport x y) (w : TimeGroup K) :
    (1, k) * w * (1, k)⁻¹ ∈ y.D ↔ w ∈ x.D := by
  refine ⟨fun h => ?_, conj_mem_D hk⟩
  have e : ((1, k⁻¹) : TimeGroup K) = (1, k)⁻¹ := by simp
  have h' := conj_mem_D (inv_mem_transport hk) h
  rwa [e, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    inv_mul_cancel_left] at h'

end OAI.NumberTheory.Langlands.PlacePt
