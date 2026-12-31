module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Echo

/-!
# Bath reflection

Record bath identities in a fixture. It yields the mirror property:
if a pure auxiliary line is orthogonal to a graph's auxiliary columns
in standard part, its opposite pairs nonnegatively with the graph. We
can correct the representative of that opposite infinitesimally to
make the orthogonality exact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open Probability.Langlands

open EN Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


open scoped InnerProductSpace
open Response

variable {κ ι m n : Type} [Fintype ι] [DecidableEq ι]
  (l : ι → ℕ)

open _root_.Matrix

theorem pull_coast (F : Sail c.all ι) (v : c.StemVec ι) :
    coast (F.val *ᵥ v) = ev (shore F) (coast v) := by
  ext i
  change std (∑ j, _) = _
  simp only [map_sum, map_mul]
  rfl

theorem correct_perp [Fintype m] {x : m → c.StemVec ι} (hx : c.Free x)
    {u : Vec ι} (h : ∀ j, ⟪coast (x j), u⟫_ℂ = 0) :
    ∃ y : c.StemVec ι, coast y = u ∧ ∀ j, star (x j) ⬝ᵥ y = 0 := by
  obtain ⟨e,F,hF⟩ := c.rig .low hx
  refine ⟨F⁻¹.val *ᵥ c.constant (ev (shore F) u), ?_, fun j ↦ ?_⟩
  · rw [c.pull_coast, coast_constant, map_inv]
    exact inv_ev _ _
  · have hv := h j
    rw [← hF j, coast_col, shore_face, inner_ev, sight, star_star, axis] at hv
    have hv' : ev (shore F) u (e j) = 0 := by simpa [EuclideanSpace.inner_single_left] using hv
    have xr : star (x j) = F.val (e j) := by
      rw [← hF j]
      funext i
      exact star_star _

    rw [xr]
    change (F.val *ᵥ F⁻¹.val *ᵥ _) (e j) = _
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    change algebraMap ℂ c.J _ = _
    rw [hv', map_zero]

omit [DecidableEq ι] in
theorem free_one {y : c.StemVec ι} (h : ‖coast y‖ = 1) :
    c.Free (fun (_ : Fin 1) ↦ y) := by
  unfold Free
  simpa [linearIndependent_unique_iff, Function.comp_def] using
    (norm_ne_zero_iff.mp (by rw [h]; simp) : coast y ≠ 0)

variable [Fact c.Valid] [Thermal]

structure Fixture where
  bath (b : Ori) : Bath ι (0 : c.Space l)
  seat (b P) : UltraLimit.Represents (fun i ↦ (c.d i).seat l (temper b P)) ((bath b).pt P)
  opp : (bath .low).Opp (bath .high)
  line (b H) : ConeOpposite ((bath b).plus H) ((bath b).plus (-H))
  pure {κ : Type} [Fintype κ] (R : c.Keys κ) (b) {y : c.StemVec ι} (hy : ‖coast y‖ = 1) :
    c.echo l R b (fun _ : Fin 1 ↦ 0) (fun _ ↦ y) = (bath b).plus (Herm.square (coast y))
  frame {κ m : Type} [Fintype κ] [Fintype m] (R : c.Keys κ) (b)
    (v : m → c.Mark κ) {x : m → Vec ι} (hx : LinearIndependent ℂ x) (F : Frame ι) (P Q) :
    (c.echo l R b v (c.constant ∘ x)).busemann ((bath b).pt (F • P)) ((bath b).pt (F • Q)) =
      (c.echo l R b v (c.constant ∘ ev (star F) ∘ x)).busemann ((bath b).pt P) ((bath b).pt Q)

namespace Fixture

variable {c l} (D : c.Fixture l) [Fuzz] [Fintype κ] [Fintype m]

theorem mirror (R : c.Keys κ) (b : Ori)
    (v : m → c.Mark κ) {x : m → c.StemVec ι} (hx : c.Free x)
    {u : Vec ι} (hu : ‖u‖ = 1) (h : ∀ j, ⟪coast (x j), u⟫_ℂ = 0) :
    0 ≤ pairing (c.echo l R b v x) ((D.bath b).plus (-Herm.square u)) := by
  obtain ⟨y,rfl,hy⟩ := c.correct_perp hx h
  cases b
  · rw [← D.opp.plus, ← D.pure R .high hu]
    apply c.echo_cross _ _ _ _ _ hx (c.free_one hu)
    intro i _ t
    simp [listen_speak_pin, hy]
  · rw [D.opp.plus, neg_neg, ← D.pure R .low hu, pairing_comm]
    apply c.echo_cross _ _ _ _ _ (c.free_one hu) hx
    intro _ j t
    have h₁ : star y ⬝ᵥ x j = 0 := by
      simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using congrArg star (hy j)
    simp [listen_speak_pin, h₁]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def graph (R : c.Keys κ) (b : Ori) (u : V →ₗ[ℂ] c.Mark κ) :
    Graph (D.bath b) V where
  ep v x := c.echo l R b (u ∘ v) (c.constant ∘ x)
  sq v x hx := (c.echo_speed l R b _ (x := c.constant ∘ x) hx).trans (by simp)
  nest v x hx w y hy h := by
    refine le_trans ?_ (c.echo_sub l R b _ _ ?_ ?_ ?_)
    · simp
    · exact hx
    · exact hy
    intro i
    obtain ⟨a,ha,hx⟩ := h i
    refine ⟨algebraMap ℂ c.J ∘ a, ?_⟩
    apply Prod.ext
    · simp [← ha, Prod.fst_sum]
    · simp [← hx, Prod.snd_sum]
  aux {e} he := by
    simpa [Function.comp_def] using D.pure R b (y := c.constant e) he
  aux_opp v x hx _ he h := D.mirror R b _ (x := c.constant ∘ x) hx he h
  frame v x hx F P Q := D.frame R b _ hx F P Q


omit [DecidableEq ι] [Fact c.Valid] [Thermal] [Fuzz] in
theorem constant_dot (x y : Vec ι) :
    star (c.constant x) ⬝ᵥ c.constant y = algebraMap ℂ c.J ⟪x, y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i, star (algebraMap ℂ c.J (x i)) * algebraMap ℂ c.J (y i) = _
  simp only [star_algebraMap, dotProduct, map_sum, Pi.star_apply, map_mul]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)

theorem dual {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (R : Ori → c.Keys κ) (u : Ori → V →ₗ[ℂ] c.Mark κ)
    (h : ∀ v w t,
      c.listen (R .low) (u .low v) (c.speak (R .high) (u .high w) t) =
        (algebraMap ℂ c.J ⟪v, w⟫_ℂ) • t) :
    (D.graph (R .low) .low (u .low)).Dual (D.graph (R .high) .high (u .high)) where
  opp := D.opp
  pair v x hx w y hy hv := by
    apply c.echo_cross
    · exact hx
    · exact hy
    · intro i j t
      simp only [listen_speak_pin, Function.comp_apply, h, constant_dot,
        ← add_smul, ← map_add, hv, map_zero, zero_smul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Fixture
