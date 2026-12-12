module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Common affine neighborhoods -/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-! ## A set-theoretic form of prime avoidance -/

lemma finite_avoidance {X : Type*} (p : Set X → Prop) (exists_set : ∃ u, p u)
    (inter : ∀ u v, p u → p v → p (u ∩ v))
    (add : ∀ u v, p u → p v → ∃ w, p w ∧ u \ v ⊆ w ∧ v \ u ⊆ w)
    (s : Finset X) (h : ∀ x ∈ s, ∃ u, p u ∧ x ∈ u) :
    ∃ w, p w ∧ ↑s ⊆ w := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using exists_set
    by_contra! hno
    have omit_one (y) (hy : y ∈ s) : ∃ u, p u ∧ ↑(s.erase y) ⊆ u ∧ y ∉ u := by
      obtain ⟨u, hu, hu'⟩ := ih _ (Finset.erase_ssubset hy)
        (fun z hz => h z (Finset.mem_of_mem_erase hz))
      refine ⟨u, hu, hu', fun hmem => hno u hu ?_⟩
      rw [← Finset.insert_erase hy, Finset.coe_insert]
      exact Set.insert_subset hmem hu'
    obtain ⟨u, hu, hu', hxu⟩ := omit_one x hx
    have aux (a : Finset X) (ha : a ⊆ s.erase x) :
        ∃ v, p v ∧ x ∈ v ∧ ∀ y ∈ a, y ∉ v := by
      induction a using Finset.induction_on with
      | empty => simpa using h x hx
      | insert y a _ ind =>
        obtain ⟨hy, ha'⟩ := Finset.insert_subset_iff.mp ha
        obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
        obtain ⟨b, hb, hb', hyb⟩ := omit_one y hys
        obtain ⟨v, hv, hxv, hv'⟩ := ind ha'
        refine ⟨_, inter _ _ hb hv, ⟨hb' (Finset.mem_erase.mpr ⟨hne.symm, hx⟩), hxv⟩, ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨fun h => hyb h.1, fun z hz h => hv' z hz h.2⟩
    obtain ⟨v, hv, hxv, hv'⟩ := aux _ (subset_rfl : s.erase x ⊆ _)
    obtain ⟨w, hw, h1, h2⟩ := add _ _ hu hv
    apply hno w hw
    rw [← Finset.insert_erase hx, Finset.coe_insert]
    exact Set.insert_subset (h2 ⟨hxv, hxu⟩) (fun y hy => h1 ⟨hu' hy, hv' y hy⟩)

universe u

/-- The AF property: every finite set of (not necessarily closed) points
admits a common affine neighborhood. -/
@[expose] def Scheme.CommonAffine (X : Scheme.{u}) : Prop :=
  ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ↑s ⊆ (U : Set X)

variable {X Y : Scheme.{u}}

private lemma basicOpen_sdiff_subset {U : X.Opens} (a b : Γ(X, U)) :
    (X.basicOpen a : Set X) \ X.basicOpen b ⊆ X.basicOpen (a + b) := by
  have h := X.basicOpen_add_le (a + b) (-1 * b)
  rw [show a + b + -1 * b = a by simp, X.basicOpen_mul] at h
  intro x hx
  exact (h hx.1).resolve_right (fun h => hx.2 h.2)

theorem IsAffineOpen.exists_basicOpen_common {U : X.Opens} (h : IsAffineOpen U)
    (V : X.Opens) (s : Finset X)
    (hu : ↑s ⊆ (U : Set X)) (hv : ↑s ⊆ (V : Set X)) :
    ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧ ↑s ⊆ (X.basicOpen f : Set X) := by
  refine (finite_avoidance
    (fun w => ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧ w = X.basicOpen f)
    ⟨_, 0, by rw [X.basicOpen_zero]; exact bot_le, rfl⟩ ?_ ?_ s ?_).elim ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, -, rfl⟩
    refine ⟨a * b, ?_⟩
    rw [X.basicOpen_mul]
    exact ⟨inf_le_of_left_le ha, rfl⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨_, ⟨a + b, (X.basicOpen_add_le ..).trans (sup_le ha hb), rfl⟩, basicOpen_sdiff_subset .., ?_⟩
    rw [add_comm]
    exact basicOpen_sdiff_subset ..
  · intro x hx
    obtain ⟨f, hf, hfx⟩ := h.exists_basicOpen_le ⟨_, hv hx⟩ (hu hx)
    exact ⟨_, ⟨f, hf, rfl⟩, hfx⟩
  · rintro _ ⟨⟨f, hf, rfl⟩, hfs⟩
    exact ⟨f, hf, hfs⟩

namespace Scheme.CommonAffine

theorem of_affineHom (f : X ⟶ Y) [IsAffineHom f] (h : Y.CommonAffine) :
    X.CommonAffine := by
  classical
  intro s
  obtain ⟨U, hu, hs⟩ := h (s.image f)
  exact ⟨_, hu.preimage f, fun _ hx => hs (Finset.mem_image_of_mem _ hx)⟩

theorem of_openImmersion (f : X ⟶ Y) [IsOpenImmersion f] (h : Y.CommonAffine) :
    X.CommonAffine := by
  classical
  intro s
  obtain ⟨U, hu, hs⟩ := h (s.image f)
  obtain ⟨a, ha, has⟩ := hu.exists_basicOpen_common f.opensRange _ hs (by
    rw [Finset.coe_image]
    exact Set.image_subset_range ..)
  exact ⟨_, (hu.basicOpen a).preimage_of_isOpenImmersion f ha,
    fun _ hx => has (Finset.mem_image_of_mem _ hx)⟩

theorem of_immersion (f : X ⟶ Y) [hf : IsImmersion f] (h : Y.CommonAffine) :
    X.CommonAffine := by
  obtain ⟨_, g, g', _, _, -⟩ := IsImmersion.isImmersion_iff_exists.mp hf
  exact (h.of_openImmersion g').of_affineHom g

end Scheme.CommonAffine

namespace Proj

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

private lemma sub (a b : A) :
    (basicOpen 𝒜 a : Set (Proj 𝒜)) \ basicOpen 𝒜 b ⊆ basicOpen 𝒜 (a + b) := by
  rintro x ⟨ha, hb⟩ hab
  have : b ∈ x.asHomogeneousIdeal := not_not.mp hb
  exact ha (add_sub_cancel_right a b ▸ x.asHomogeneousIdeal.toIdeal.sub_mem hab this)

theorem exists_basicOpen_common (s : Finset (Proj 𝒜)) :
    ∃ i > 0, ∃ a ∈ 𝒜 i, ↑s ⊆ (basicOpen 𝒜 a : Set (Proj 𝒜)) := by
  refine (finite_avoidance
    (fun w => ∃ i > 0, ∃ a ∈ 𝒜 i, w = basicOpen 𝒜 a)
    ⟨_, 1, Nat.one_pos, 0, zero_mem _, rfl⟩ ?_ ?_ s ?_).elim ?_
  · rintro _ _ ⟨i, hi, a, ha, rfl⟩ ⟨j, hj, b, hb, rfl⟩
    refine ⟨_, add_pos hi hj, _, SetLike.mul_mem_graded ha hb, ?_⟩
    rw [basicOpen_mul]
    rfl
  · rintro _ _ ⟨i, hi, a, ha, rfl⟩ ⟨j, hj, b, hb, rfl⟩
    rw [← basicOpen_pow _ a _ hj, ← basicOpen_pow _ b _ hi]
    refine ⟨_, ⟨_, mul_pos hj hi, a^j + b^i, add_mem ?_ ?_, rfl⟩, sub .., ?_⟩
    · exact SetLike.pow_mem_graded j ha
    · rw [mul_comm]
      exact SetLike.pow_mem_graded i hb
    · rw [add_comm]
      exact sub ..
  · intro x _
    by_contra! hn
    exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr
      (fun i hi a ha => not_not.mp (hn _ ⟨i, hi, a, ha, rfl⟩)))
  · rintro _ ⟨⟨i, hi, a, ha, rfl⟩, h⟩
    exact ⟨i, hi, a, ha, h⟩

theorem commonAffine : (Proj 𝒜).CommonAffine := by
  intro s
  obtain ⟨_, hi, _, ha, h⟩ := exists_basicOpen_common 𝒜 s
  exact ⟨_, isAffineOpen_basicOpen _ _ ha hi, h⟩

end Proj

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem PSpace.commonAffine (ι : Type) : (PSpace ι).CommonAffine := by
  rw [PSpace.eq_proj]
  exact Proj.commonAffine _

theorem IsQuasiProjective.commonAffine {X S : Scheme.{0}} [IsAffine S]
    (f : X ⟶ S) [IsQuasiProjective f] : X.CommonAffine := by
  obtain ⟨ι, _, g, _⟩ := IsQuasiProjective.embedding (f := f)
  have : IsAffineHom (prod.snd : S ⨯ PSpace ι ⟶ PSpace ι) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  exact ((PSpace.commonAffine ι).of_affineHom prod.snd).of_immersion (prod.lift f g)

end AlgebraicGeometry
