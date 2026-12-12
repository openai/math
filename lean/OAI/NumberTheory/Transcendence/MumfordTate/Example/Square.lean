module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.SquareDefs
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArtinSystem
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField

/-!
# Two comparison points: argument given Artin comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

namespace Square

open AlgebraicGeometry Cell Groups Module Matrix

variable {k : Type} [Field k] [NumberField k] [DecidableEq (k →+* ℂ)]

/-- Auxiliary hypothesis: comparison for Spec k. -/
def ArtinFrames : Prop :=
  ∃ (r : PointFrame (k := k)) (d : Basis (k →+* ℂ) ℚ k),
    r.b = artinBBasis k (Sp.pt (algebraMap ℚ ℂ)) ℚ ∧
    (∀ j, (artinPt k).pullD 0 (r.d j) = unitD k (d j)) ∧
    (∀ s j, r.period⁻¹ s j = s (d j)) ∧
    (∀ (p : Nat.Primes) (σ : GalC) s j,
      monodromy r p (resBot σ) (σ.toRingHom.comp s) j = if s = j then 1 else 0)

omit [NumberField k] [DecidableEq (k →+* ℂ)] in
private lemma moved {a b : k →+* ℂ} (hab : a ≠ b) :
    ∃ σ : GalC, σ.toRingHom.comp a ≠ a := by
  by_contra! h
  apply hab
  ext x
  have ha : IsRationalPoint ℚ (a x) :=
    fun σ _ => DFunLike.congr_fun (h σ) x
  obtain ⟨r,e⟩ := isRationalPoint_iff.mp ha
  have hx : x = r := a.injective (by rw [map_ratCast, ← e]; simp)
  rw [hx, map_ratCast, map_ratCast]

section

private def Exchange (u : GL (k →+* ℂ) ℂ) : Prop :=
  ∀ s j, u s j = if s = j then 0 else 1

variable {a b : k →+* ℂ} (hab : a ≠ b) (cover : ∀ s, s = a ∨ s = b)

include hab cover

private lemma square {u} (ex : Exchange (k := k) u) : u * u = 1 := by
  have enum : Finset.univ = {a,b} := by ext; simpa using cover _
  ext i j
  rw [Units.val_mul, Matrix.mul_apply, enum, Finset.sum_insert (by simpa)]
  unfold Exchange at ex
  rcases cover i with rfl|rfl <;> rcases cover j with rfl|rfl <;>
    simp [ex, hab, Ne.symm hab]

private lemma classify (σ : GalC) (g : GL (k →+* ℂ) ℂ)
    (hg : ∀ s j, g (σ.toRingHom.comp s) j = if s = j then 1 else 0) :
    (σ.toRingHom.comp a = a ∧ g = 1) ∨ Exchange g := by
  have ha := hg a
  have hb := hg b
  have ne : σ.toRingHom.comp a ≠ σ.toRingHom.comp b :=
    fun h => hab (RingHom.ext fun x => σ.injective (DFunLike.congr_fun h x))
  rcases cover (σ.toRingHom.comp a) with e|e
  · left
    refine ⟨e, ?_⟩
    rw [e] at ne ha
    rw [(cover _).resolve_left ne.symm] at hb
    ext s j
    rw [Units.val_one, Matrix.one_apply]
    rcases cover s with h|h <;> simp [h, ha, hb]
  · right
    rw [e] at ne ha
    rw [(cover _).resolve_right ne.symm] at hb
    intro s j
    rcases cover s with h|h <;> rcases cover j with e'|e' <;>
      simp [h, e', ha, hb, hab, hab.symm]

end

private def pairGroup {M : Type} [Group M] {u : M} (hu : u * u = 1) : Subgroup M where
  carrier := {1,u}
  one_mem' := .inl rfl
  mul_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [hu]
  inv_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl|rfl)
    · simp
    · exact .inr (inv_eq_of_mul_eq_one_right hu)

theorem result (h : ArtinFrames (k := k))
    {a b : k →+* ℂ} (hab : a ≠ b) (cover : ∀ s, s = a ∨ s = b) :
    Result k := by
  obtain ⟨r,d,hb,hd,hP,hρ⟩ := h
  obtain ⟨σ,hσ⟩ := moved hab
  let P := r.period
  let X : Sys ⊥ (k →+* ℂ) := {
    P := P
    T
    | .et p g => monodromy r p g
    | _ => 1
  }
  have hX : X.ArtinSystem d := ⟨hP, fun _ => rfl, hρ, fun _ _ => rfl⟩
  let p₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have twist_P (τ : GalC) : twist τ P = P * X.jump τ :=
    (mul_inv_cancel_left P _).symm
  let u := X.jump σ
  have ex : Exchange u :=
    (classify hab cover σ u (by unfold u; rw [hX.jump p₀ σ]; exact hρ _ _)).resolve_left
      (hσ <| ·.1)
  have sq : u*u=1 := square hab cover ex
  let G := pairGroup sq
  have pair : (G : Set _) = {1, u} := rfl
  have finite : (G : Set (GL (k →+* ℂ) ℂ)).Finite := by simp [pair]
  have jump (τ : GalC) : X.jump τ = 1 ∨ X.jump τ = u := by
    rcases classify hab cover τ (X.jump τ) (by rw [hX.jump p₀ τ]; exact hρ _ _) with h|h
    · left; exact h.2
    · right
      ext i j
      rw [h i j, ex i j]

  refine ⟨r,d,u,G, ⟨a,b,hab,cover⟩, hb, hd, hP, ex, sq, ?_, ⟨σ, twist_P σ⟩,
    ?_, ?_, ?_, pair, ?_⟩
  · intro e
    have hu : u = 1 := mul_left_cancel (e.symm.trans (mul_one r.period).symm)
    have := ex a a
    simp [hu] at this
  · apply le_antisymm
    · apply zClosure_minimal _ (zClosed_of_finite (by simp))
      intro y hy
      simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hy
      obtain ⟨τ, _, rfl⟩ := hy
      rw [twist_P]
      rcases jump τ with h|h <;> simp [h,P]
    · refine Set.insert_subset (subset_zClosureOver rfl)
        (Set.singleton_subset_iff.mpr ?_)
      rw [← twist_P]
      exact twist_mem_zClosureOver (Fixes.bot σ) rfl
  · apply le_antisymm _ subset_zClosureOver
    apply zClosure_minimal _ zClosed_singleton
    intro y hy
    simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hy
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [twist_P, hX.jump p₀ τ, (hX.rho_resBot_eq_one_iff p₀ τ).mpr (fun s => ?_), mul_one]
    · exact rfl
    · exact RingHom.ext (fun x => hτ ⟨_, LandsIn.qbar_of_alg (s := s) x⟩)
  · apply bot_unique
    apply ZClosed.zIdentityComponent_le
    · rw [Subgroup.coe_bot]
      exact zClosed_singleton
    · rw [Subgroup.relIndex_bot_left]
      have : Finite G := finite
      exact Nat.card_pos.ne'
  · intro p
    change zClosure (Set.range (X.rho p)) = _
    apply le_antisymm
    · apply zClosure_minimal _ (zClosed_of_finite finite)
      rintro _ ⟨g, rfl⟩
      obtain ⟨τ,rfl⟩ := resBot_surjective g
      rw [← hX.jump, pair, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact jump τ
    · rw [pair]
      apply le_trans _ subset_zClosure
      refine Set.insert_subset ⟨resBot 1, (hX.rho_resBot_eq_one_iff p 1).mpr (fun s => rfl)⟩
        (Set.singleton_subset_iff.mpr ⟨resBot σ, (hX.jump p σ).symm⟩)

open Polynomial in
lemma degree_field : finrank ℚ field = 2 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - C 2
  have m : p.Monic := monic_X_pow_sub_C _ (by decide)
  have r : aeval (Real.sqrt 2) p = 0 := by simp [p]
  have i : Irreducible p := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun x h => ?_)
    have : IsSquare (2 : ℚ) := ⟨x, by rw [← sq, h]⟩
    exact (Nat.prime_iff.mp Nat.prime_two).not_isSquare (Rat.isSquare_natCast_iff.mp this)
  rw [field, IntermediateField.adjoin.finrank ⟨p,m,r⟩,
    ← minpoly.eq_of_irreducible_of_monic i r m]
  exact natDegree_X_pow_sub_C

theorem statement_of_artin
    (h : ∀ (k : Type) [Field k] [NumberField k] [DecidableEq (k →+* ℂ)], ArtinFrames (k := k)) :
    Statement := by
  classical
  have : FiniteDimensional ℚ field := finite_of_finrank_pos (by rw [degree_field]; decide)
  let : NumberField field := {}
  have card : Fintype.card (field →+* ℂ) = 2 :=
    (NumberField.Embeddings.card field ℂ).trans degree_field
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp card
  exact ⟨_, result (h field) ne (fun s => by simpa [e] using Finset.mem_univ s)⟩

end Square

end OAI.NumberTheory.Transcendence.MumfordTate.Example
