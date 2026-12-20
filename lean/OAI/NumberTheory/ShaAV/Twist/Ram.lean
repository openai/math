module

public import OAI.NumberTheory.ShaAV.Twist.Descent
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Fields of division points

The property isolated as `InertiaGood` is a standard consequence of good reduction.
We prefer not to hypothesize unramifiedness of the base, so always formulate it for
those automorphisms in inertia also fixing the base; upon adjoining division points
we can then preserve local different even for ramified fields.

Adapted from `ShaFiniteness.Twist.Inertia`, `ShaFiniteness.Twist.Zero`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

attribute [local instance] pads

variable {F K : Amb} {X : Type*} [AddCommGroup X]
variable {A : GAction F X} {x : X} {m : ℕ} {p : Nat.Primes} {e : Pad p}

/-- Inertia fixes prime-to-`p` division points when it fixes their multiple. -/
def GAction.InertiaGood (A : GAction F X) (p : Nat.Primes) : Prop :=
  ∀ ⦃m : ℕ⦄, ¬ p.val ∣ m →
    ∀ {e : Pad p} {x : X}, A.Defined (padAlg e) x →
    ∀ (g : fixer F), g.val ∈ inertia e → m • (A.act g x - x) = 0 → A.act g x = x

namespace Twist

variable (T : Twist A)

lemma ctr_padAlg (e : Pad p) : A.Defined (padAlg e) (T.ctr e) :=
  (T.defined_iff (T.smooth_zero.alg.mono (alg_le_padAlg _))).mp
    ((T.defined_ctr e).mono (padQ_le _))

/-- For the twisted action, by recentering at the chosen local point. -/
lemma inertia_fixed (good : A.InertiaGood p) (prime : ¬ p.val ∣ m)
    (hx : T.Defined (padAlg e) x)
    (g : fixer F) (hg : g.val ∈ inertia e) (hm : m • (T.act g x - x) = 0) : T.act g x = x := by
  have ctr := T.defined_ctr e
  have hd := hx.sub_twist (ctr.mono (padQ_le _))
  have h : A.act g (x - T.ctr e) = T.act g x - T.ctr e := by
    rw [← T.sub_act, ctr g (fixes_padQ_of_inertia hg)]
  have hfix := good prime hd g hg (by rw [h, sub_sub_sub_cancel_right]; exact hm)
  exact sub_left_inj.mp (h.symm.trans hfix)

variable [NumberField F] [NumberField K]

/-- Adjoin a division point under the twisted action. The orbit is assumed
contained in a translate of the torsion; equivalently, the image under multiplication
is defined for the multiplied twist. -/
theorem exists_division_field (r : A.Regular) (h : F ≤ K) (pos : 0 < m) (x : X)
    (hx : ∀ g : fixer F, Fixes g.val K → m • (T.act g x - x) = 0) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard * finrank ℚ K ∧
      T.Defined L x ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  have sub : T.orbit K x ⊆ (· + x) '' {t : X | m • t = 0} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, hx g hg, sub_add_cancel _ _⟩
  have fin := r.finite m pos
  have hs := (T.modest r.modest).smooth ((fin.image _).subset sub)
  have := hs.numberField_field K
  refine ⟨_, this, T.le_field .., ?_, hs.defined_field K, fun p good prime e => ?_⟩
  · rw [hs.finrank_field h]
    exact Nat.mul_le_mul_right _
      ((Set.ncard_le_ncard sub (fin.image _)).trans (Set.ncard_image_le fin))
  · refine le_antisymm (Pads.localDiff_le ?_) (Pads.localDiff_mono (T.le_field ..) e)
    intro g hg hgK
    let i : fixer F := ⟨g, hgK.mono h⟩
    exact (hs.fixes_field_iff i).mpr ⟨hgK, T.inertia_fixed good prime
      (hs.alg.mono (alg_le_padAlg e)) i hg (hx i hgK)⟩

end Twist

namespace GAction

variable [NumberField F] [NumberField K]

lemma exists_division_field (r : A.Regular) (h : F ≤ K) (pos : 0 < m)
    (hx : A.Defined K (m • x)) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard * finrank ℚ K ∧
      A.Defined L x ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e :=
  (Twist.trivial A).exists_division_field r h pos x (fun g hg => by
    change m • (A.act g x - x) = _
    rw [smul_sub, ← A.act_nsmul, hx g hg, sub_self])

lemma exists_division_field_many (r : A.Regular) (h : F ≤ K) (pos : 0 < m)
    {ι : Type*} (x : ι → X) (hx : ∀ i, A.Defined K (m • x i)) (s : Finset ι) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard ^ s.card * finrank ℚ K ∧
      (∀ i ∈ s, A.Defined L (x i)) ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, inferInstance, le_rfl, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, _, hL, dL, xL, pL⟩ := ih
    obtain ⟨M, _, hM, dM, xi, pM⟩ := exists_division_field r (h.trans hL) pos ((hx i).mono hL)
    refine ⟨M, inferInstance, hL.trans hM, ?_, ?_,
      fun p good prime e => (pM p good prime e).trans (pL p good prime e)⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact dM.trans (Nat.mul_le_mul_left _ dL)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact (xL j hj).mono hM

end GAction
end SAV
