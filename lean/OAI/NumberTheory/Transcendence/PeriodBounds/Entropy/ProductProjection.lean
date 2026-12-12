module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductStates

/-!
# Metric projection onto products

For its tensorization via flip detection,
see PartMotion.
See also Schanuel.Broadcast.Replicas
(`pair_embed`) for the packing embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Split

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

variable {W : Type*} [GateSystem W] {A : W → Type*} [Wires A]
variable {Q K R L : W}

lemma product (q : A Q) (k : A K) : q ⊠ k ∈ products := ⟨q,k,rfl⟩

variable [∀ X, MetricSpace (A X)]

lemma part_pack (x : A Q) (y : A K) : part (x ⊠ y) = x ⊠ y :=
  project_self (product ..)

variable [Nice A]

lemma left_le (x x' : A Q) (y y' : A K) : dist x x' ≤ dist (x ⊠ y) (x' ⊠ y') := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma right_le (x x' : A Q) (y y' : A K) : dist y y' ≤ dist (x ⊠ y) (x' ⊠ y') := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma pack_anti : AntilipschitzWith 1 (fun p : A Q × A K => p.1 ⊠ p.2) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  exact max_le (left_le ..) (right_le ..)

lemma closed_products [IsometricGates A] [∀ X, CompleteSpace (A X)] : IsClosed (products : Set (A (Q ◇ K))) := by
  let f (p : A Q × A K) := p.1 ⊠ p.2
  have eq : products = Set.range f := by
    ext x
    constructor
    · rintro ⟨q,k,rfl⟩; exact ⟨(q,k), rfl⟩
    · rintro ⟨p,rfl⟩; exact product ..
  -- cf. also Circuit.IsometricGates, proof of continuous_pack
  have lip : LipschitzWith 2 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => (dist_pack_le ..).trans ?_
    rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  rw [eq]
  exact pack_anti.isClosed_range lip.uniformContinuous

variable [∀ X, Space (A X)]

lemma convex_products : Geoconvex (products : Set (A (Q ◇ K))) := by
  rintro _ ⟨q,k,rfl⟩ _ ⟨r,l,rfl⟩ t
  rw [chord_pack q r k l]
  exact product ..

variable [IsometricGates A] [∀ X, CompleteSpace (A X)]

section
variable [Nonempty (A Q)] [Nonempty (A K)]

lemma projection (x : A (Q ◇ K)) : Projects products x (part x) :=
  convex_products.projects closed_products.isComplete
    ⟨_, product Classical.ofNonempty Classical.ofNonempty⟩ x

lemma contraction (x y : A (Q ◇ K)) : dist (part x) (part y) ≤ dist x y :=
  (projection x).contract (projection y)

lemma part_map (f : A (Q ◇ K) → A (R ◇ L)) (hf : Isometry f)
    (ff : Set.MapsTo f products products) (fb : Set.SurjOn f products products)
    (x : A (Q ◇ K)) :
    part (f x) = f (part x) := by
  have mem := ff (projection x).mem
  obtain ⟨r,l,_⟩ := mem
  have : Nonempty (A R) := ⟨r⟩
  have : Nonempty (A L) := ⟨l⟩
  symm
  apply (projection (f x)).unique (ff (projection x).mem)
  obtain ⟨y,hy,he⟩ := fb (projection (f x)).mem
  rw [← he, hf.dist_eq, hf.dist_eq]
  exact (projection x).dist_le hy

end

/-! ## Compatibility with parallel sets

Split projection preserves health and longitude, since both Busemann
functions can only decrease. It restricts to projection onto healthy
products, and commutes with shifts by contraction (PartMotion).
-/

section

variable (r : Line (A Q)) (s : Line (A K))
variable {x : A (Q ◇ K)}

lemma part_parallel (hx : x ∈ (r.pack s).parallel) :
    part x ∈ (r.pack s).parallel ∧
      (r.pack s).pos.bus (part x) = (r.pack s).pos.bus x := by
  have : Nonempty (A Q) := ⟨r 0⟩
  have : Nonempty (A K) := ⟨s 0⟩
  have le (u : Ray (A Q)) (v : Ray (A K)) :
      (u.pack v).bus (part x) ≤ (u.pack v).bus x := by
    apply le_of_tendsto_of_tendsto' ((u.pack v).tendsto_bus _) ((u.pack v).tendsto_bus _)
    intro t
    gcongr
    · exact (u.pack v).speed_nonneg
    · simpa only [Ray.pack_apply, part_pack] using contraction x ((u.pack v) t)
  have l₁ : (r.pack s).pos.bus (part x) ≤ (r.pack s).pos.bus x := le r.pos s.pos
  have l₂ : (r.pack s).neg.bus (part x) ≤ (r.pack s).neg.bus x := le r.neg s.neg
  simp only [Line.parallel, Set.mem_ofPred_eq] at *
  constructor <;> linarith [(r.pack s).bus_add_nonneg (part x)]

lemma projects_parallel (hx : x ∈ (r.pack s).parallel) :
    Projects {p | ∃ y ∈ r.parallel, ∃ z ∈ s.parallel, p = y ⊠ z} x (part x) := by
  have : Nonempty (A Q) := ⟨r 0⟩
  have : Nonempty (A K) := ⟨s 0⟩
  constructor
  · obtain ⟨y,z,e⟩ := (projection x).mem
    have hp := (part_parallel r s hx).1
    rw [e, r.mem_parallel_pack] at hp
    exact ⟨y,hp.1,z,hp.2,e⟩
  · rintro _ ⟨y,-,z,-,rfl⟩
    exact (projection x).sq_le (product ..)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Split
