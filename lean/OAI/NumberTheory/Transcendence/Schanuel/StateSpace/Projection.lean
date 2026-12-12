module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Bounds

/-!
# Tensoring metric projection (§D6)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

section

variable {A : StateSpace} {Q K : Type}

lemma left_le (x x' : A Q) (y y' : A K) : dist x x' ≤ dist (x ⊠ y) (x' ⊠ y') := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma right_le (x x' : A Q) (y y' : A K) : dist y y' ≤ dist (x ⊠ y) (x' ⊠ y') := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

def products : Set (A (Q × K)) := {x | ∃ (q : A Q) (k : A K), x = q ⊠ k}

lemma product (q : A Q) (k : A K) : q ⊠ k ∈ products := ⟨q,k,rfl⟩

lemma split_product (x : A (Q × K)) : splitState x ∈ products :=
  product ..

lemma closed_products : IsClosed (products : Set (A (Q × K))) := by
  let f (p : A Q × A K) := p.1 ⊠ p.2
  have eq : products = Set.range f := by
    ext x
    constructor
    · rintro ⟨q,k,rfl⟩; exact ⟨(q,k), rfl⟩
    · rintro ⟨p,rfl⟩; exact product ..
  have anti : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    rw [Prod.dist_eq, NNReal.coe_one, one_mul]
    exact max_le (left_le ..) (right_le ..)
  have lip : LipschitzWith 2 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => (dist_pack_le ..).trans ?_
    rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  rw [eq]
  exact anti.isClosed_range lip.uniformContinuous

lemma convex_products : Geoconvex (products : Set (A (Q × K))) := by
  rintro _ ⟨q,k,rfl⟩ _ ⟨r,l,rfl⟩ t
  rw [chord_pack q r k l]
  exact product ..

lemma projection (x : A (Q × K)) : Projects products x (splitState x) := by
  have ne : (products : Set (A (Q × K))).Nonempty :=
    ⟨_, split_product x⟩
  have h := convex_products.projects closed_products.isComplete ne x
  obtain ⟨q,k,he⟩ := h.mem
  have hex : ∃ p : A Q × A K, ∀ (r : A Q) (l : A K),
      dist x (p.1 ⊠ p.2) ≤ dist x (r ⊠ l) := by
    refine ⟨(q,k), fun r l => ?_⟩
    simpa [he] using h.dist_le (product r l)
  have eq : splitState x = project products x := by
    apply h.unique (split_product x)
    unfold splitState splitQ splitK
    have hC : splitPair x = hex.choose := by
      unfold splitPair
      exact dite_eq_left hex
    rw [hC, he]
    exact hex.choose_spec q k
  rwa [eq]

lemma split_map {R L : Type} (f : A (Q × K) → A (R × L)) (hf : Isometry f)
    (ff : Set.MapsTo f products products) (fb : Set.SurjOn f products products)
    (x : A (Q × K)) :
    splitState (f x) = f (splitState x) := by
  symm
  apply (projection (f x)).unique (ff (split_product x))
  obtain ⟨y,hy,he⟩ := fb (split_product (f x))
  rw [← he, hf.dist_eq, hf.dist_eq]
  exact (projection x).dist_le hy

lemma tendsto_flip (x : A (Q × K)) :
    Tendsto (fun n => A.flipPair n x) atTop (𝓝 x) ↔ x ∈ products :=
  A.tendsto_flipPair_iff x

end

lemma ok_split_proj {A : StateSpace} {Q K : Type} (x : A (Q × K)) (q : A Q) (k : A K) :
    dist x (splitState x) ^ 2 + dist (splitState x) (q ⊠ k) ^ 2 ≤ dist x (q ⊠ k) ^ 2 :=
  (projection x).sq_le (product q k)

lemma ok_dist_split {A : StateSpace} {Q K : Type} (x y : A (Q × K)) :
    dist (splitState x) (splitState y) ≤ dist x y :=
  (projection x).contract (projection y)

lemma ok_split_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) :
    splitState (q ⊠ k) = q ⊠ k :=
  ((projection _).unique (product q k) (by simp)).symm

lemma ok_split_run {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    splitState (run (e.prodCongr d) x) = run (e.prodCongr d) (splitState x) := by
  apply split_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [run_prod]
    exact product ..
  · rintro _ ⟨r,l,rfl⟩
    exact ⟨_, product (run e.symm r) (run d.symm l), by rw [run_prod, undo', undo']⟩

lemma swap_run {A : StateSpace} {X Y : Type} (x : A X) (y : A Y) :
    run (prodComm ..) (x ⊠ y) = y ⊠ x := run_swap x y

lemma ok_split_swap {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    splitState (run (Equiv.prodComm ..) x) = run (Equiv.prodComm ..) (splitState x) := by
  apply split_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [swap_run]
    exact product ..
  · rintro _ ⟨k,q,rfl⟩
    exact ⟨_, product q k, swap_run ..⟩

lemma shift_products {A : StateSpace} {Q K : Type} (s : ℝ) :
    Set.MapsTo (fun x : A (Q × K) => A.shift x s) products products := by
  rintro _ ⟨q,k,rfl⟩
  dsimp only
  rw [A.shift_pack q k]
  exact product ..

lemma ok_split_shift {A : StateSpace} {Q K : Type} (x : A (Q × K)) (t : ℝ) :
    splitState (A.shift x t) = A.shift (splitState x) t := by
  refine split_map _ (A.isometry_shift t) (shift_products t) ?_ x
  intro y hy
  exact ⟨_, shift_products (-t) hy, by simp⟩

lemma ok_split_length {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    A.length (splitState x) = A.length x := by
  have ht (t : ℝ) := (projection x).sq_le (shift_products t (split_product x))
  simp only [dist_comm _ (A.shift _ _), dist_shift_sq, dist_self] at ht
  rw [dist_comm x (splitState x)] at ht
  linarith [ht 1, ht (-1)]

lemma ok_split_preserves {A : StateSpace} {Q K : Type}
    {s : Set (A (Q × K))} (hc : IsClosed s) (hg : Geoconvex s)
    (hf : ∀ n, Set.MapsTo (A.flipPair n) s s) :
    Set.MapsTo splitState s s := by
  intro x hx
  let p := splitState x
  let q := project s p
  have hq : Projects s p q := hg.projects hc.isComplete ⟨_, hx⟩ p
  have plim := (tendsto_flip p).mpr (split_product x)
  have qprod : q ∈ products := by
    apply (tendsto_flip q).mp
    have bd (n : ℕ) :
        dist (A.flipPair n q) q ≤
        √((dist (A.flipPair n p) p + dist p q)^2 - dist p q ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have h := hq.sq_le (hf n hq.mem)
      rw [dist_comm _ q]
      refine (le_sub_iff_add_le'.mpr (h.trans (pow_le_pow_left₀ dist_nonneg ?_ 2)))
      rw [dist_comm (A.flipPair n p), ← (A.isometry_flipPair n).dist_eq p q]
      exact dist_triangle ..
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) bd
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

/-! ## Projection of products -/

section

variable {A : StateSpace} {Q K R L : Type}

lemma cross_products (x : A (Q × K)) (y : A (R × L)) :
    run (prodProdProdComm ..) (x ⊠ y) ∈ products ↔ x ∈ products ∧ y ∈ products := by
  constructor
  · rw [← tendsto_flip, ← tendsto_flip, ← tendsto_flip]
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [A.flipPair_pack, dist_run]
    intro h
    constructor
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) ?_ h
      exact fun _ => left_le ..
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) ?_ h
      exact fun _ => right_le ..
  · rintro ⟨⟨q,k,rfl⟩,⟨r,l,rfl⟩⟩
    rw [shuffle]
    exact product ..

lemma split_is_cross (x : A (Q × K)) (y : A (R × L)) :
    let d := prodProdProdComm Q K R L
    ∃ x' y', splitState (run d (x ⊠ y)) = run d (x' ⊠ y') := by
  intro d
  let s : Set (A _) := (run d.symm) ⁻¹' products
  have inc (p : A (Q × K)) (q : A (R × L)) : run d (p ⊠ q) ∈ s := by
    change run d.symm _ ∈ products
    rw [undo]
    exact product ..
  have out (z : A _) (hz : z ∈ s) : ∃ p q, z = run d (p ⊠ q) := by
    obtain ⟨p,q,h⟩ := hz
    exact ⟨p,q,by rw [← h, undo']⟩
  have closed : IsClosed s := closed_products.preimage (continuous_run _)
  have convex : Geoconvex s := by
    intro z hz w hw t
    change run d.symm (chord z w t) ∈ products
    rw [run_chord]
    exact convex_products hz hw t
  have flips n : Set.MapsTo (A.flipPair n) s s := by
    intro z hz
    obtain ⟨p,q,rfl⟩ := out z hz
    rw [A.flipPair_pack]
    exact inc ..
  exact out _ (ok_split_preserves closed convex flips (inc x y))

end

lemma ok_split_tensor {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (y : A (R × L)) :
    splitState (run (Equiv.prodProdProdComm ..) (x ⊠ y)) =
    run (Equiv.prodProdProdComm ..) (splitState x ⊠ splitState y) := by
  symm
  apply (projection _).unique
  · rw [cross_products]
    exact ⟨split_product x, split_product y⟩
  · obtain ⟨x',y',h⟩ := split_is_cross x y
    have hp := split_product (run (prodProdProdComm ..) (x ⊠ y))
    rw [h, cross_products] at hp
    rw [h, dist_run, dist_run, ← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack, sq_pack]
    exact add_le_add
      (pow_le_pow_left₀ dist_nonneg ((projection x).dist_le hp.1) 2)
      (pow_le_pow_left₀ dist_nonneg ((projection y).dist_le hp.2) 2)

theorem proveSplitLaw : SplitLaw where
  split_proj := @ok_split_proj
  dist_split := @ok_dist_split
  split_pack := @ok_split_pack
  split_length := @ok_split_length
  split_shift := @ok_split_shift
  split_run := @ok_split_run
  split_tensor := @ok_split_tensor
  split_swap := @ok_split_swap
  split_preserves := @ok_split_preserves

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
