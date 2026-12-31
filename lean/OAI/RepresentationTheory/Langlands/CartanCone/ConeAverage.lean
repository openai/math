module

public import OAI.RepresentationTheory.Langlands.CartanCone.Cone
public import OAI.NumberTheory.Langlands.SmRep.AvgBasic

/-!
# Upper bound on simultaneous orbits

For smooth representations in the Cartan-cone setting.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.CartanCone

open NumberTheory.Langlands

open LinearAlgebra.Langlands.MonomialBound Module Submodule

variable {G : Type} [Group G] [TopologicalSpace G] {J : Subgroup G} {ι : Type} [Fintype ι]
  (c : CartanCone J ι) (π : SmRep G)

/-- Compressed action (normalized double coset operator). -/
def A (_c : CartanCone J ι) (π : SmRep G) (g : G) : End ℂ π :=
  π.avg J ∘ₗ π.ρ g ∘ₗ π.avg J

lemma A_apply (g : G) (x : π) :
    c.A π g x = π.avg J (π.ρ g (π.avg J x)) := rfl

variable [IsTopologicalGroup G]

lemma A_double (g : G) {l r : G} (hl : l ∈ J) (hr : r ∈ J) :
    c.A π (l * g * r) = c.A π g := by
  ext
  rw [A_apply, A_apply, π.ρ_mul, π.ρ_mul, π.avg_ρ c.compact hl, π.ρ_avg c.compact hr]

lemma A_mul (g h t : G)
    (H : ∀ j ∈ J, ∃ l ∈ J, ∃ r ∈ J, g * j * h = l * t * r) :
    c.A π t = c.A π g * c.A π h := by
  ext x
  rw [End.mul_apply, A_apply c π g, A_apply c π h,
    π.avg_fixed c.compact (π.avg_mem c.compact _)]
  let y := π.ρ h (π.avg J x)
  let f := π.avg J ∘ₗ π.ρ g
  have htest (j : G) (hj : j ∈ J) : f (π.ρ j y) = c.A π t x := by
    obtain ⟨l, hl, r, hr, e⟩ := H j hj
    rw [← c.A_double π t hl hr, ← e, A_apply, π.ρ_mul, π.ρ_mul]
    rfl
  have h1 : f y = c.A π t x := by simpa using htest 1 J.one_mem
  show _ = f (π.avg J y)
  rw [π.test_avg c.compact f y (fun j hj => (htest j hj).trans h1.symm), h1]

lemma A_left {k : G} (hk : k ∈ c.K) (g : G) :
    c.A π (k * g) = c.A π k * c.A π g :=
  c.A_mul _ _ _ _ fun _ hj =>
    ⟨_, c.normal _ hk _ hj, 1, J.one_mem, by simp [mul_assoc]⟩

lemma A_right (g : G) {k : G} (hk : k ∈ c.K) :
    c.A π (g * k) = c.A π g * c.A π k :=
  c.A_mul _ _ _ _ fun _ hj =>
    ⟨1, J.one_mem, _, c.normal _ (c.K.inv_mem hk) _ hj, by simp [mul_assoc]⟩

lemma A_rep {s} (hs : c.IsCover s) {k : G} (hk : k ∈ c.K) :
    ∃ u ∈ s, c.A π k = c.A π u := by
  obtain ⟨u, hu, he⟩ := hs.2 _ hk
  exact ⟨u, hu, by simpa using c.A_double π u J.one_mem he⟩

lemma A_ball {s} (hs : c.IsCover s) {g n} (hg : g ∈ c.ball n) :
    ∃ u ∈ s, ∃ v ∈ s, ∃ d ∈ degLE ι n,
      c.A π g = c.A π u * c.A π (c.diag d) * c.A π v := by
  obtain ⟨d, hd, k, hk, l, hl, rfl⟩ := hg
  obtain ⟨u, hu, he⟩ := c.A_rep π hs hk
  obtain ⟨v, hv, hf⟩ := c.A_rep π hs hl
  exact ⟨u, hu, v, hv, d, hd, by rw [c.A_right _ _ hl, c.A_left _ hk, he, hf]⟩

lemma finite_ops (n : ℕ) : (c.A π '' c.ball n).Finite := by
  obtain ⟨s, hs⟩ := c.exists_cover
  refine (Set.finite_range (fun p : s × s × degLE ι n =>
    c.A π p.1 * c.A π (c.diag p.2.2) * c.A π p.2.1)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu, v, hv, d, hd, e⟩ := c.A_ball π hs hg
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩, ⟨d, hd⟩), e.symm⟩

private lemma span_bound {α V : Type} [Fintype α] [AddCommGroup V] [Module ℂ V]
    (W : α → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (W i)]
    (f : ∀ i, W i →ₗ[ℂ] V) (s : Set V)
    (hc : ∀ x ∈ s, ∃ i, x ∈ (f i).range)
    (m : ℕ) (hm : ∀ i, finrank ℂ (W i) ≤ m) :
    finrank ℂ (span ℂ s) ≤ Fintype.card α * m := by
  classical
  let F : (∀ i, W i) →ₗ[ℂ] V := ∑ i, f i ∘ₗ LinearMap.proj i
  have hle : span ℂ s ≤ F.range := by
    refine span_le.mpr (fun x hx => ?_)
    obtain ⟨i, y, rfl⟩ := hc x hx
    refine ⟨Pi.single i y, ?_⟩
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  refine (Submodule.finrank_mono hle).trans (F.finrank_range_le.trans ?_)
  rw [finrank_pi_fintype]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i))

variable {α : Type} {π} (x : α → π)

/-- Span of simultaneous compressed translates by the ball. -/
def tuples (n : ℕ) : Submodule ℂ (α → π) :=
  span ℂ ((fun g i => c.A π g (x i)) '' c.ball n)

/-- Span of all entries of the tuples. -/
def entries (n : ℕ) : Submodule ℂ π :=
  span ℂ {v | ∃ g ∈ c.ball n, ∃ i, c.A π g (x i) = v}

instance (n : ℕ) : FiniteDimensional ℂ (c.tuples x n) := by
  have h := (c.finite_ops π n).image (fun f i => f (x i))
  rw [← Set.image_comp] at h
  exact FiniteDimensional.span_of_finite _ h

variable [Finite α]

instance (n : ℕ) : FiniteDimensional ℂ (c.entries x n) := by
  refine FiniteDimensional.span_of_finite _ (((c.finite_ops π n).prod
    (Set.finite_range x)).image (fun p => p.1 p.2) |>.subset ?_)
  rintro _ ⟨g, hg, i, rfl⟩
  exact ⟨(_, _), ⟨⟨_, hg, rfl⟩, ⟨i, rfl⟩⟩, rfl⟩

/-- Tangent and leading monomial upper bound. -/
lemma upper {s} (hs : c.IsCover s) (n : ℕ) :
    finrank ℂ (c.tuples x (2*n)) ≤
      (s.card * s.card * 2 ^ Fintype.card ι) * finrank ℂ (c.entries x n) := by
  let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  let B (d) := c.A π (c.diag d)
  have hB (a b) : B (a+b) = B a * B b := c.A_mul _ _ _ _ (c.positive a b)
  let y (p : s × s) (i) := c.A π p.2 (x i)
  let W (p) := span ℂ ((fun d i => B d (y p i)) '' degLE ι (2*n))
  have hfd (p) : FiniteDimensional ℂ (W p) :=
    FiniteDimensional.span_of_finite _ ((finite_degLE _).image _)
  let f (p : s × s) :=
    (LinearMap.compLeft (c.A π p.1) α).comp (W p).subtype
  have hcard : s.card * s.card = Fintype.card (s × s) := by simp
  rw [hcard, mul_assoc]
  refine span_bound W f _ ?_ _ (fun p => finrank_tuple_le B hB (y p) n (c.entries x n) ?_)
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, v, hv, d, hd, e⟩ := c.A_ball π hs hg
    beta_reduce
    rw [e]
    exact ⟨(⟨_, hu⟩, ⟨_, hv⟩), ⟨_, subset_span ⟨_, hd, rfl⟩⟩, rfl⟩
  · intro a ha i
    have hk := hs.1 _ p.2.property
    have hm : c.diag a * (p.2 : G) ∈ c.ball n :=
      ⟨a, ha, 1, c.K.one_mem, _, hk, by rw [one_mul]⟩
    exact subset_span ⟨_, hm, i, by rw [c.A_right _ _ hk]; rfl⟩

end OAI.RepresentationTheory.Langlands.CartanCone
