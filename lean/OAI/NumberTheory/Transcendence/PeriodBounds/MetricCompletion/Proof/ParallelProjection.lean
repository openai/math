module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection

/-!
# Projection to a parallel set

Compatibility with packing. For the closure property in D2 (L8675 in *Arithmetic estimates*).
Also for saturation on the healthy part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Split

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

section
variable {X : Type*} [MetricSpace X]

abbrev heal (r : Line X) : X → X := project r.parallel

lemma heal_of {r : Line X} {x : X} (h : x ∈ r.parallel) :
    heal r x = x := project_self h

variable [Space X] [CompleteSpace X] (r : Line X)

lemma heals (x : X) : Projects r.parallel x (heal r x) :=
  r.geoconvex_parallel.projects r.isClosed_parallel.isComplete ⟨_, r.mem_parallel 0⟩ x

lemma heal_mem (x : X) : heal r x ∈ r.parallel := (heals r x).mem

lemma heal_contract (x y : X) : dist (heal r x) (heal r y) ≤ dist x y :=
  (heals r x).contract (heals r y)

end

variable {R : Type*} [GateSystem R]
variable {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
variable [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)]
variable {A B : R}

lemma heal_pack (r : Line (X A)) (s : Line (X B)) (x : X A) (y : X B) :
    heal (r.pack s) (x ⊠ y) = heal r x ⊠ heal s y := by
  let z := heal (r.pack s) (x ⊠ y)
  obtain ⟨u, hu, v, hv, h⟩ := (Split.projects_parallel r s (heal_mem _ (x ⊠ y))).mem
  have : Nonempty (X A) := ⟨x⟩
  have : Nonempty (X B) := ⟨y⟩
  symm
  apply (heals _ _).unique ((r.mem_parallel_pack s _ _).mpr ⟨heal_mem r _, heal_mem s _⟩)
  have h2 : dist (x ⊠ y) (Split.part z) ≤ dist (x ⊠ y) z := by
    simpa only [Split.part_pack] using Split.contraction (x ⊠ y) z
  refine le_trans ?_ h2
  rw [show Split.part z = _ from h, ← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack, sq_pack]
  exact add_le_add (pow_le_pow_left₀ dist_nonneg ((heals r x).dist_le hu) 2)
    (pow_le_pow_left₀ dist_nonneg ((heals s y).dist_le hv) 2)

/-- Uniform estimate; there's no dependence even on the width of s. -/
lemma heal_estimate (r : Line (X A)) (s : Line (X B))
    (x : X A) (y : X B) {w : X (A ◇ B)} (hw : w ∈ (r.pack s).parallel) :
    dist x (heal r x) ≤ dist (x ⊠ y) w := by
  refine le_trans ?_ ((heals _ _).dist_le hw)
  rw [heal_pack]
  exact Split.left_le ..

lemma parallel_of_arbitrarily_close (r : Line (X A)) (x : X A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (B : R) (s : Line (X B)) (y : X B) (w : X (A ◇ B)),
      w ∈ (r.pack s).parallel ∧ dist (x ⊠ y) w < ε) :
    x ∈ r.parallel := by
  have hx : x = heal r x := by
    by_contra hn
    obtain ⟨B,s,y,w,hw,lt⟩ := h _ (dist_pos.mpr hn)
    exact lt.not_ge (heal_estimate r s x y hw)
  rw [hx]
  exact heal_mem r x

end OAI.NumberTheory.Transcendence.PeriodBounds.Split
