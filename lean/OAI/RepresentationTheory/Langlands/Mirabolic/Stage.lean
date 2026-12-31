module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Trilinear
public import OAI.RepresentationTheory.Langlands.Mirabolic.Tail

/-!
# Mirabolic descent for pairings

Iterate through stages. The step from stage a+1 to a is by cutting,
then taking the germ. The alternative, a terminal form, is invariant
under the radicals at a separately.

In absence of a terminal possibility we thus get a linear map from
stage forms to final forms (Whittaker on both sides) which sends
nonzero to nonzero.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Matrix

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL


variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {a b n m : ℕ} {ψ : AddCharacter K}

class SimpleRad (K : Type) [NontriviallyNormedField K] : Prop where
  simple {a b n : ℕ} (h : a+b=n) (ha : 0 < a) (hb : 0 < b) (X : Matrix (Fin a) (Fin b) K) :
    simpleSum (rad₂ a b h X) = eLast a K ⬝ᵥ fun i => X i ⟨0,hb⟩

variable (π : SmRep (mirab n K)) (τ : SmRep (mirab m K))

/-- Functional transforms on the unipotent tail. -/
def TailWh (ψ : AddCharacter K) (h : a ≤ n) (L : π →ₗ[ℂ] ℂ) : Prop :=
  ∀ ⦃u⦄, Tail h u → ∀ v, L (π.ρ (up u) v) = ψ (simpleSum u.val) * L v

/-- Functional invariant under the radical. -/
def Rad (a : ℕ) (L : π →ₗ[ℂ] ℂ) : Prop :=
  ∀ {b} (e : a+b=n) X v, L (π.ρ (up (radUnip e X)) v) = L v

structure Stage (ψ : AddCharacter K) (h : a ≤ n) (k : a ≤ m)
    (s : ℂ) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) : Prop where
  equiv (p : mirab a K) (v w) :
    B (π.ρ (mirP h p) v) (τ.ρ (mirP k p) w) = nu s p.val * B v w
  left (w) : TailWh π ψ h (B.flip w)
  right (v) : TailWh τ ψ⁻¹ k (B v)

structure Terminal (h : a < n) (k : a < m)
    (s : ℂ) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) : Prop where
  equiv (g : MGL a K) (v w) :
    B (π.ρ (glP h g) v) (τ.ρ (glP k g) w) = nu s g * B v w
  left (w) : Rad π a (B.flip w)
  right (v) : Rad τ a (B v)

variable {π τ}

structure Next (ψ : AddCharacter K) (h : a < n) (r : Row a K) (L : π →ₗ[ℂ] ℂ) : Prop where
  tail : TailWh π ψ h L
  col (x : Col a K) (v) : L (π.ρ (colP h x) v) = wave ψ x r * L v

section

variable {h : a < n} {k : a < m}

namespace Next

omit [LocalFld K]

variable {L : π →ₗ[ℂ] ℂ}

lemma extend (hn : Next ψ h (eLast a K) L) : TailWh π ψ h.le L := by
  intro u hu v
  obtain ⟨t, ht, e⟩ := hu.peel _ rfl
  rw [e, map_mul, π.ρ_mul]
  change L (π.ρ (colP h (Multiplicative.ofAdd _)) _) = _
  rw [hn.col, hn.tail ht, wave, Subgroup.coe_mul, simpleSum_mul (colUnip h _).2 t.2,
    simple_col, ψ.map_add, Circle.coe_mul, mul_assoc]
  rfl

lemma radical [SimpleRad K] (ha : 0 < a) (hn : Next ψ h 0 L) : Rad π a L := by
  intro b e X v
  have hb : 0 < b := by omega
  obtain ⟨t,ht,he⟩ := Tail.peel (h := h) (tail_rad e X) _ (last_rad e X hb)
  have hs : simpleSum (radUnip e X).val = eLast a K ⬝ᵥ fun i => X i ⟨0,hb⟩ :=
    SimpleRad.simple e ha hb X
  rw [he, Subgroup.coe_mul, simpleSum_mul (colUnip h _).2 t.2,
    simple_col, add_eq_left] at hs
  rw [he, map_mul, π.ρ_mul]
  change L (π.ρ (colP h (Multiplicative.ofAdd _)) _) = _
  rw [hn.col, hn.tail ht]
  simp [wave, hs]

end Next

variable [IsUltrametricDist K]

def step (π : SmRep (mirab n K)) (hψ : ψ ≠ 1) (h : a < n) :
    (π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) →ₗ[ℂ] π →ₗ[ℂ] τ →ₗ[ℂ] Distn a K :=
  tri (π.pull (colP h)) hψ

namespace Stage

variable {s : ℂ} {B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ} (hB : Stage π τ ψ h k s B) (hψ : ψ ≠ 1)

include hB

lemma cov : TriEquivariant (π.pull (glP h)) (τ.pull (glP k)) s (step π hψ h B) := by
  intro g v w φ
  let A := π.ρ (glP h g)
  change B (cut (π.pull (colP h)) hψ (move g φ) (A v)) (τ.ρ (glP k g) w) =
    nu s g * B (cut (π.pull (colP h)) hψ φ v) w
  have ha : ∀ x u, A (π.ρ (colP h x) u) =
      π.ρ (colP h (Multiplicative.ofAdd (g.val *ᵥ x.toAdd))) (A u) := by
    intro x u
    unfold A
    rw [← π.ρ_mul, glP_colP, π.ρ_mul]
  rw [cut_move (π.pull (colP h)) hψ g A ha φ v]
  have he := hB.equiv (mirabLift g)
  rw [mirP_lift, mirP_lift, coe_mirabLift] at he
  simp only [nu, det_embedUL] at he
  exact he ..

lemma adjoint (v : π) (w : τ) (φ : tests a K) :
    step π hψ h B v w φ =
      B v (cut (τ.pull (colP k)) (inv_ne_one.mpr hψ) φ w) := by
  refine cut_adjoint (π.pull (colP h)) hψ (τ.pull (colP k)) B ?_ φ v w
  intro x v w
  have e := hB.equiv (mirabColumn x) v w
  rw [nu, coe_mirabColumn, det_column, map_one, Units.val_one, one_mul] at e
  exact e

variable {hψ}

lemma next {r} {b : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ}
    (hb : AtRow r (step π hψ h B) b) :
    (∀ w, Next ψ h r (b.flip w)) ∧ (∀ v, Next ψ⁻¹ k r (b v)) := by
  refine ⟨fun w => ⟨?_,?_⟩, fun v => ⟨?_,?_⟩⟩
  · intro u hu v
    change b _ _ = _ * b _ _
    refine hb.const fun φ => ?_
    rw [hB.adjoint, hB.adjoint]
    exact hB.left _ hu _
  · intro x v
    change b _ _ = _ * b _ _
    refine hb (wave_lc ψ x) fun φ => ?_
    exact congrArg (fun u => B u w) (cut_wave (π.pull (colP h)) hψ φ x v)
  · intro u hu w
    exact hb.const fun _ => hB.right _ hu _
  · intro x w
    refine hb (wave_lc ψ⁻¹ x) fun φ => ?_
    rw [hB.adjoint,hB.adjoint]
    exact congrArg (B v) (cut_wave (τ.pull (colP k)) (inv_ne_one.mpr hψ) φ x w)

variable (hψ) [Geometry K]

lemma lower :
    Stage π τ ψ h.le k.le (s+1) (descend (step π hψ h B)) := by
  obtain ⟨l,r⟩ := hB.next (descend_at (step π hψ h B))
  exact {
    left := fun w => (l w).extend
    right := fun v => (r v).extend
    equiv := fun p v w => (hB.cov hψ).equiv p.2 v w
  }

lemma lower_kernel [SimpleRad K] (ha : 0 < a) (hne : B ≠ 0)
    (hz : descend (step π hψ h B) = 0) :
    ∃ b, Terminal π τ h k s b ∧ b ≠ 0 := by
  have ne : step π hψ h B ≠ 0 := by
    rw [← map_zero (step (τ := τ) π hψ h)]
    exact (tri_injective _ _).ne hne
  obtain ⟨b,hb,e,he⟩ := (hB.cov hψ).terminal hz ne
  obtain ⟨l,r⟩ := hB.next e
  exact ⟨b, ⟨he, fun w => (l w).radical ha, fun v => (r v).radical ha⟩,hb⟩

end Stage
end
variable [IsUltrametricDist K]

variable [Geometry K] [SimpleRad K]

lemma stage_reduction (hψ : ψ ≠ 1) (z : ℂ) (ha : 0 < a) (h : a ≤ n) (k : a ≤ m)
    (ht : ∀ j, 0 < j → j < a → ∀ (h : j < n) (k : j < m) B,
      Terminal π τ h k (z-(j+1)) B → B = 0) :
    ∃ P : (π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) →ₗ[ℂ] (π →ₗ[ℂ] τ →ₗ[ℂ] ℂ),
      ∀ B, Stage π τ ψ h k (z-a) B →
        Stage π τ ψ (by omega : 1 ≤ n) (by omega : 1 ≤ m) (z-1) (P B) ∧
          (B ≠ 0 → P B ≠ 0) := by
  induction a, ha using Nat.le_induction with
  | base => exact ⟨.id, fun _ h => ⟨by simpa using h, id⟩⟩
  | @succ a ha ih =>
    obtain ⟨P,hP⟩ := ih (by omega) (by omega) (fun j hj e => ht j hj (by omega))
    refine ⟨P.comp (descend.comp (step π hψ h)), fun B hB => ?_⟩
    push_cast at hB
    have hl := hB.lower hψ
    rw [show z - ((a:ℂ)+1) + 1 = z - a by ring] at hl
    refine ⟨(hP _ hl).1, fun ne => (hP _ hl).2 fun hz => ?_⟩
    obtain ⟨b,hb,e⟩ := hB.lower_kernel hψ ha ne hz
    exact e (ht _ ha (lt_add_one _) h k _ hb)

end OAI.RepresentationTheory.Langlands.Mirabolic
