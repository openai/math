module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Replicas

/-!
# Tensorizing metric projection onto products

For arbitrary complete CAT(0) wire systems. Given flip sequences detecting
products (asymptotically fixed points), the metric projection preserves
each invariant closed convex set. Therefore it tensorizes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Split

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

variable {W : Type*} [GateSystem W] {A : W → Type*} [Wires A]
variable {Q K R L : W}

variable [∀ X, MetricSpace (A X)]

structure Flips (A : W → Type*) [Wires A] [∀ X, MetricSpace (A X)] (Q K : W) where
  flip : ℕ → A (Q ◇ K) → A (Q ◇ K)
  isometry (n : ℕ) : Isometry (flip n)
  detects (x : A (Q ◇ K)) :
    Tendsto (fun n => flip n x) atTop (𝓝 x) ↔ x ∈ products

-- Ancient.Fold's pair_embed, via the same estimate used in closed_products
lemma pack_embedding [IsometricGates A] [Nice A] (X Y : W) :
    Topology.IsEmbedding (fun p : A X × A Y => p.1 ⊠ p.2) :=
  pack_anti.isEmbedding continuous_pack

variable [Nice A]
variable [∀ X, Space (A X)]
variable [IsometricGates A] [∀ X, CompleteSpace (A X)]

section
variable [Nonempty (A Q)] [Nonempty (A K)]

lemma part_choose (x : A (Q ◇ K)) (p : A Q × A K)
    (hp : ∀ h : ∃ z : A Q × A K, ∀ (r : A Q) (l : A K), dist x (z.1 ⊠ z.2) ≤ dist x (r ⊠ l),
        p = h.choose) :
    p.1 ⊠ p.2 = part x := by
  have h := projection x
  obtain ⟨q,k,he⟩ := h.mem
  have hex : ∃ z : A Q × A K, ∀ (r : A Q) (l : A K),
      dist x (z.1 ⊠ z.2) ≤ dist x (r ⊠ l) := by
    refine ⟨(q,k), fun r l => ?_⟩
    simpa [he] using h.dist_le (product r l)
  apply h.unique (product ..)
  rw [hp hex, he]
  exact hex.choose_spec q k

lemma part_par (g : Q ⇝ R) (h : K ⇝ L) (x : A (Q ◇ K)) :
    part (run (g ⨷ h) x) = run (g ⨷ h) (part x) := by
  apply part_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [run_par]
    exact product ..
  · rintro _ ⟨r,l,rfl⟩
    exact ⟨_, product (run (invG g) r) (run (invG h) l), by simp⟩

lemma part_swap (x : A (Q ◇ K)) :
    part (run swapG x) = run swapG (part x) := by
  apply part_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [run_swap]
    exact product ..
  · rintro _ ⟨k,q,rfl⟩
    exact ⟨_, product q k, run_swap ..⟩

lemma part_preserves (f : Flips A Q K)
    {s : Set (A (Q ◇ K))} (hc : IsClosed s) (hg : Geoconvex s)
    (hf : ∀ᶠ n in atTop, Set.MapsTo (f.flip n) s s) :
    Set.MapsTo part s s := by
  intro x hx
  let p := part x
  let q := project s p
  have hq : Projects s p q := hg.projects hc.isComplete ⟨_, hx⟩ p
  have plim := (f.detects p).mpr (projection x).mem
  have qprod : q ∈ products := by
    apply (f.detects q).mp
    have bd : ∀ᶠ n in atTop,
        dist (f.flip n q) q ≤
        √((dist (f.flip n p) p + dist p q)^2 - dist p q ^ 2) := by
      filter_upwards [hf] with n hn
      apply Real.le_sqrt_of_sq_le
      have h := hq.sq_le (hn hq.mem)
      rw [dist_comm _ q]
      refine (le_sub_iff_add_le'.mpr (h.trans (pow_le_pow_left₀ dist_nonneg ?_ 2)))
      rw [dist_comm (f.flip n p), ← (f.isometry n).dist_eq p q]
      exact dist_triangle ..
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) bd
    have last := ((((plim.dist (tendsto_const_nhds (x := p))).add_const (dist p q)).pow 2).sub_const
      (dist p q ^ 2)).sqrt
    rw [dist_self, zero_add, sub_self, Real.sqrt_zero] at last
    exact last
  have h₁ : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
    (projection x).sq_le qprod
  have h₂ := hq.sq_le hx
  rw [dist_comm _ x, dist_comm _ x] at h₂
  have he : p = q := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg (dist p q)]
  change p ∈ s
  exact he.symm ▸ hq.mem

end

/-! ## Projection of products -/

lemma tensor
    [Nonempty (A Q)] [Nonempty (A K)] [Nonempty (A R)] [Nonempty (A L)]
    (f : Flips A Q K) (g : Flips A R L) (h : Flips A (Q ◇ R) (K ◇ L))
    (d : (Q ◇ K) ◇ (R ◇ L) ⇝ (Q ◇ R) ◇ (K ◇ L))
    (compat : ∀ᶠ n in atTop, ∀ x y,
        h.flip n (run d (x ⊠ y)) = run d (f.flip n x ⊠ g.flip n y))
    (x : A (Q ◇ K)) (y : A (R ◇ L)) :
    part (run d (x ⊠ y)) = run d (part x ⊠ part y) := by
  have : Nonempty (A (Q ◇ R)) := ⟨Classical.ofNonempty ⊠ Classical.ofNonempty⟩
  have : Nonempty (A (K ◇ L)) := ⟨Classical.ofNonempty ⊠ Classical.ofNonempty⟩
  have cross (p : A (Q ◇ K)) (q : A (R ◇ L)) :
      run d (p ⊠ q) ∈ products ↔ p ∈ products ∧ q ∈ products := by
    rw [← h.detects, ← f.detects, ← g.detects]
    rw [← OAI.NumberTheory.Transcendence.Schanuel.Broadcast.ReplicaSwap.pair_tendsto,
      (isometry_run d).tendsto_nhds_iff (b := p ⊠ q)]
    exact tendsto_congr' (compat.mono fun n hn => hn p q)

  let s : Set (A _) := (run (invG d)) ⁻¹' products
  have inc (p : A (Q ◇ K)) (q : A (R ◇ L)) : run d (p ⊠ q) ∈ s := by
    change run (invG d) _ ∈ products
    rw [run_inv]
    exact product ..
  have out (z : A _) (hz : z ∈ s) : ∃ p q, z = run d (p ⊠ q) := by
    obtain ⟨p,q,h⟩ := hz
    exact ⟨p,q,by rw [← h, run_inv']⟩
  have closed : IsClosed s := closed_products.preimage (continuous_run _)
  have convex : Geoconvex s := by
    intro z hz w hw t
    change run (invG d) (chord z w t) ∈ products
    rw [run_chord]
    exact convex_products hz hw t
  have flips : ∀ᶠ n in atTop, Set.MapsTo (h.flip n) s s := by
    filter_upwards [compat] with n hn
    intro z hz
    obtain ⟨p,q,rfl⟩ := out z hz
    rw [hn]
    exact inc ..
  symm
  apply (projection _).unique
  · exact (cross ..).mpr ⟨(projection x).mem, (projection y).mem⟩
  · obtain ⟨x',y',e⟩ := out _ (part_preserves h closed convex flips (inc x y))
    have hp := (projection (run d (x ⊠ y))).mem
    rw [e, cross] at hp
    rw [e, dist_run, dist_run, ← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack, sq_pack]
    exact add_le_add
      (pow_le_pow_left₀ dist_nonneg ((projection x).dist_le hp.1) 2)
      (pow_le_pow_left₀ dist_nonneg ((projection y).dist_le hp.2) 2)

section

variable (r : Line (A Q)) (s : Line (A K))
variable {x : A (Q ◇ K)}

lemma part_shift (hx : x ∈ (r.pack s).parallel) (t : ℝ) :
    part ((r.pack s).shift t x) = (r.pack s).shift t (part x) := by
  have : Nonempty (A Q) := ⟨r 0⟩
  have : Nonempty (A K) := ⟨s 0⟩
  obtain ⟨h₁,e₁⟩ := part_parallel r s hx
  obtain ⟨h₂,e₂⟩ := part_parallel r s ((r.pack s).shift_mem hx t)
  have h := pow_le_pow_left₀ dist_nonneg (contraction x ((r.pack s).shift t x)) 2
  rw [(r.pack s).dist_shift, mul_pow, sq_abs] at h
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ?_ le_rfl
  rw [(r.pack s).dist_shift_sq h₁ h₂, e₁, e₂, (r.pack s).bus_shift hx]
  linear_combination h

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Split
