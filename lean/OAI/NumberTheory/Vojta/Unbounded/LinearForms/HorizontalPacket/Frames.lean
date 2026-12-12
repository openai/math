module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame
import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular

/-!
# Constructing frames

At a mask `g`, a coefficient functional takes a test polynomial, translates
it by `g`, and reads off a particular coefficient. The packet spans these
functionals over the aperture. The coefficient functionals on the (larger)
ambient index set form a basis by unitriangularity in the Carnot weight.
On restricting both functionals and tests to the aperture, unitriangularity
still holds; hence a frame exists, with each column belonging to the packet.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit

open MvPolynomial

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)

/-- A coefficient functional after translating by a mask. -/
def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m

/-- Packet of coefficient functionals, at a given aperture. -/
def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)

theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p B q a) :=
  finrank_range_le_card (R := ZMod p) _

theorem gen_mem (m : Slot B →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩

theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))

theorem frame_col_mem (fr : FrameData o q a) (b : Aperture p B q a) :
    (fr.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := fr.liftAmbient g (fr.frame g)
  have : (fr.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _

private theorem triangular :
    Matrix.BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl

open Matrix

private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p B q a * o.pointMat q g * (testProj p B q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv

theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p B q a
  let C (g : Reduct d s p) := S * M g * Sᵀ
  let L (g : Reduct d s p) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p B q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, ite_eq_right this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
