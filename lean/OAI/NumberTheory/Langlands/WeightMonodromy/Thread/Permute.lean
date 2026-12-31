module

public import OAI.NumberTheory.Langlands.EN.Adapted
public import OAI.NumberTheory.Langlands.LMS.Beam.Beam
public import OAI.NumberTheory.Langlands.JensenTest.AC
public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture

/-!
# Analytically permuted pictures are good Jensen families

An analytic system as in `JensenTest.AC`, for a thermal with matching
coefficient norm. Assuming a thermal input to the entropy geometry,
with beam preserving Jensen tests on its way to a lifted model, this
produces a Jensen action. It applies to static fresh readings permuted
by gates varying in the sample. Only condition: the resulting data
values admit analytic lifts, at the given energy precision, on the part
where the picture needs to be nontrivial.

This replaces the tag-auxiliary argument of P7 analytic-measurements.
Use with a sample large enough for the needed Witt data on the positive
amplitude locus of a three-part test.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open EN MT

variable {K : Type} [NormedField K] {T : Thermal K} {G : Geo finiteKit}
  {Ω : Type}

/-- Fresh for the given thermal, even after same-residue replacements. -/
@[expose]
def Thermal.Robust (T : Thermal K) (q : ℕ) {ι L : Type} (y : ι → L → K) : Prop :=
  ∀ z : ι → L → K, (∀ i a, ‖z i a - y i a‖ < 1) → T.Fresh q (fun _ => z)

/-- Gate permutations analytic at the picture energy, where active,
give good families for this action. -/
structure Input.Permute (C : Input T G) (J : JensenTest Ω)
    (R : Subalgebra K (Ω → K)) (j : JAction G J.h) : Prop where
  good {ι : Type} [Fintype ι] {τ : Ω → ℝ} (hτ : J.Scale τ)
      {A B : Lab finiteKit} (e : Ω → A.Gate B)
      {y : ι → B → K} {q : ℕ} (hy : T.Robust q y)
      {g : ι → Image}
      (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I)
      {d : ℝ} (hd : 0 < d) (he : ∀ i, EnergyLE (g i) d)
      (hl : ∀ i a, ∃ f ∈ R, (∀ s, ‖f s‖ ≤ 1) ∧
        ∀ s, 0 < τ s → ‖f s - y i (e s a)‖ ≤ Real.exp (-d)) :
    j.good (fun s => push (e s).symm (C.picture B 0 (τ s • g) (fun _ => y)))

class PermuteAPI : Prop where
  action {K : Type} [NormedField K] {T : Thermal K} {G : Geo finiteKit}
      (ab : ∀ i w x, (T.τ i w).abs x = ‖x‖)
      (sc : ∀ i w, (T.τ i w).scale = i.b⁻¹)
      (C : Input T G)
      {D : Ac.{0}} [Tensor D] [Rows D] {S : LMS D} {F} (L : LiftGeo G S F)
      (hL : L.Isometric) (hB : C.beam.Jensen L)
      {Ω : Type} [TopologicalSpace Ω] {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
      (hJ : J.AC R) :
    ∃ j, L.Adapted J j ∧ j.Patch J ∧ C.Permute J R j

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
