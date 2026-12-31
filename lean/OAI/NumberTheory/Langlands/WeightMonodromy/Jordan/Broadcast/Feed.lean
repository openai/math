module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast.Rate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label

/-!
# Labeling from Galois quotients

Inputs at coarse and fine levels. Low and high labels range only over
the image of the coarse homomorphism to the finite quotient (in
general the base is *not* ℚ); lifts attain all fine labels above
these. A full coarse selector is needed only for the two-scale
synchronization, where base in fact is ℚ.

Tiny inertia supplies the orbit names. It's fixed independently of
the coarse depth; it suffices its image contain inertia intersected
with kernel over coarse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast

open Label _root_.NumberField Filter

set_option autoImplicit false

variable {G E : Type} [Group G] [Field E] [NumberField E]
variable {S : Script G E} {a : ℤ} {r : ℝ} {k : ℕ} {b : Base}

/-- One coarse datum at a required depth, to fix constants across scales. -/
structure Net (S : Script G E) (a : ℤ) (r : ℝ) (k : ℕ) (b : Base) where
  c : G →* b.K.G
  H : ℝ
  valid : b.Valid
  speed : S.speed = r^a
  rate : 1 ≤ r
  nn : 0 ≤ H
  close {x y} : c x = c y → S.near k x y
  local_w : c S.w ∈ b.v.decomp ℚ
  stable (z : ℤ) {i} : i ∈ S.I → S.w^z * i * (S.w^z)⁻¹ ∈ S.I

/-- Fine datum at one scale and one requested depth. -/
structure Feed (K : Net S a r k b) (s : FieldAt b) (t fine : ℕ) where
  f : G →* s.K.G
  valid : s.Valid t
  res (x) : s.res (f x) = K.c x
  lift (y) : s.res y ∈ Set.range K.c → y ∈ Set.range f
  close {x y} : f x = f y → S.near fine x y
  tiny {i} : i ∈ S.I → f i ∈ s.v.inertia ℚ
  down {σ} : σ ∈ s.v.inertia ℚ → s.res σ ∈ b.v.decomp ℚ
  contains {σ} : σ ∈ s.v.inertia ℚ → s.res σ = 1 → σ ∈ S.I.map f
  shifts (z : ℤ) : f (S.w^z) * ((s.v.arFrob ℚ)^(a*z))⁻¹ ∈ s.v.inertia ℚ
  charge (j : ℕ) (w : FinPlace s.K) : w.p ∉ b.excl →
    w.p.val ≤ b.factor * b.p.val ^ j → w.arFrob ℚ ∈ Set.range f →
    ∃ x, f x = w.arFrob ℚ ∧ ∃ y, S.tick x y ∧ house (y : E) ≤ K.H * r^j

/-- The requirement. -/
def Feedstock (S : Script G E) (a : ℤ) (r : ℝ) (full : Prop) : Prop :=
  ∀ k C : ℕ, ∃ b, ∃ K : Net S a r k b, (full → Function.Surjective K.c) ∧
    ∀ᶠ n : ℕ in atTop, ∃ s u : FieldAt b,
      ∃ (f : Feed K s n (C*n)) (g : Feed K u (2^n) (C*2^n)) (le : s.K ≤ u.K),
        u.v.restrict (GField.incl le) = s.v ∧ ∀ x, GField.res le (g.f x) = f.f x

structure Slice (K : Net S a r k b) where
  keys : Finset b.K.G
  good : b.Section keys
  lift {g} : g ∈ keys → g ∈ Set.range K.c

namespace Slice

omit [NumberField E]

variable {K : Net S a r k b} (p : Slice K)

instance : Finite (Slice K) := Finite.of_injective keys (by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl)

def one (K : Net S a r k b) (x : G) : Slice K where
  keys := {K.c x}
  good := ⟨Finset.singleton_nonempty _, by
    simp only [Finset.mem_singleton,forall_eq]
    exact fun _ ↦ trivial⟩
  lift h := ⟨x,(Finset.mem_singleton.mp h).symm⟩

def spin (z : ℤ) : Slice K where
  keys := p.keys.map (Equiv.mulLeft (K.c (S.w^z))).toEmbedding
  good := by
    refine ⟨p.good.1.map, ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    have hu : K.c (S.w^z) ∈ b.v.decomp ℚ := by
      rw [map_zpow]; exact (b.v.decomp ℚ).zpow_mem K.local_w z
    apply congrArg (_ * ·)
    apply p.good.2 x hx y hy
    simpa [mul_assoc] using (b.v.decomp ℚ).mul_mem
      ((b.v.decomp ℚ).inv_mem hu) ((b.v.decomp ℚ).mul_mem h hu)
  lift h := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨g,rfl⟩ := p.lift hx
    exact ⟨_, map_mul K.c _ g⟩

theorem mem_spin (z : ℤ) (x) : K.c (S.w^z) * x ∈ (p.spin z).keys ↔ x ∈ p.keys := by
  simp [spin]

theorem spin_zero : (p.spin 0).keys = p.keys :=
  Finset.ext fun x ↦ by simpa using mem_spin p 0 x

theorem full_spin (h : b.Full p.keys) (z : ℤ) : b.Full (p.spin z).keys := by
  have hu : K.c (S.w^z) ∈ b.v.decomp ℚ := by
    rw [map_zpow]; exact (b.v.decomp ℚ).zpow_mem K.local_w z
  intro x
  obtain ⟨g,hg,hx⟩ := h x
  exact ⟨_,(mem_spin p z g).mpr hg, by rw [mul_assoc]; exact (b.v.decomp ℚ).mul_mem hu hx⟩

theorem full (h : Function.Surjective K.c) : ∃ p : Slice K, b.Full p.keys := by
  let rel := QuotientGroup.rightRel (b.v.decomp ℚ)
  let keys := (Set.finite_range (Quotient.out (s := rel))).toFinset
  refine ⟨⟨keys,?_,fun _ ↦ h _⟩, ?_⟩
  · let q := Quotient.mk rel 1
    refine ⟨⟨q.out, (Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩⟩, ?_⟩
    simp only [keys, Set.Finite.mem_toFinset]
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
    have : Quotient.mk rel x.out = Quotient.mk rel y.out :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr hxy)
    rw [Quotient.out_eq,Quotient.out_eq] at this
    rw [this]
  · intro g
    let x := Quotient.mk rel g
    exact ⟨x.out, (Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩,
      QuotientGroup.rightRel_apply.mp (Quotient.exact x.out_eq.symm)⟩

end Slice
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast
