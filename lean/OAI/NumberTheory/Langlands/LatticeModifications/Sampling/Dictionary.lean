module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.FogCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
import OAI.NumberTheory.Langlands.LatticeModifications.JetStitch
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-! # Sampling statement checks: basic meaning and native balls -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
    {X : Special O}

public theorem fully_basic (l : S.Altitude O.level)
    (y : X.space (CommAlgCat.of R.k K)) :
    let A := CommAlgCat.of R.k K
    let full (x : S.atlas ⊤ A) := (S.forget le_top).app x = X.base.app y
    (∃ x, full x) ∧ ∀ x, full x →
      (point y ⊥ ∈ (fullyBasic X).set ↔ ∃ b : Badge S A, b.data = x) := by
  intro A full
  constructor
  · let z : S.atlas ⊤ A := fun _ => (1,1)
    exact ⟨_, Shape.forget_stitch (by exact_mod_cast l.pos) z _⟩
  intro x hx
  constructor
  · intro hy
    let : CharP K R.p := charP_of_injective_algebraMap (algebraMap R.k K).injective _
    let : PerfectRing A R.p := inferInstanceAs (PerfectRing K R.p)
    refine fullyBasic_compact l le_rfl (A := A) (VClosed.field K) y (fun p => ?_) x hx
    exact Subsingleton.elim (⊥ : PrimeSpectrum A) p ▸ hy
  · rintro ⟨b,rfl⟩
    change point (X.base.app y) ⊥ ∈ S.fog _
    rw [← hx]
    exact S.mem_fog _ b ⊥


variable {F : FieldOver R.toGround} {C : Scene S F}

public theorem ball_check (x y : C.Strings) (t : ℝ) (ht : 0 < t) :
    y ∈ C.ball x t ↔ ∀ i,
      (∀ j, j ≠ 0 ∨ j = Fin.last _ → Coset.Close (F.depth t) ((x i).lat j) ((y i).lat j)) ∧
      (∀ j, Coset.Close (F.depth t) ((x i).aux j) ((y i).aux j)) := by
  change C.Near (.const t) x y ↔ _
  refine ⟨fun h i => ⟨fun j _ => (h i).lat j, (h i).aux⟩, fun h i => ⟨fun j => ?_, (h i).2⟩⟩
  by_cases hj : j = 0
  · subst j
    rw [(x i).start, (y i).start]
    have d : (C.tags i).DepthOK F.depth R.p := Tags.witt_depthOK ..
    refine .mono ?_ (d.anti (show t ≤ R.p * t from le_mul_of_one_le_left ht.le d.one_lt.le))
    exact ((h i).1 _ (.inr rfl)).shiftMap _ _ _ _ (d.fw ht)
  · exact (h i).1 _ (.inl hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
