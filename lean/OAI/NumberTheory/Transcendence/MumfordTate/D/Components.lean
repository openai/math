module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Collision
public import OAI.NumberTheory.Transcendence.Torsion.QZ
public import OAI.NumberTheory.Transcendence.Arith.Often
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Resetting prime components

Labels lie in a power of Q/Z. We use a product of distinct primes, plus
one auxiliary level. At each step we track a specific decomposition of each
label over these levels. Each prime component maps into bins (quotient by
a fixed subspace). We operate on all prime components simultaneously via
the finite-level `reset`, and interpret its frequency in the adelic sense.
An extra bridge before the last transfer lets us count even actual labels,
not just bins, and spend a bounded mass loss at the terminal test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D


open Arith Function

section Mass
open MeasureTheory
open scoped Arith.Often


/-- Counting in a finite quotient of an open subgroup. -/
lemma _root_.OAI.NumberTheory.Transcendence.Arith.Often.of_finite
    {H : Subgroup GQ} (hH : IsOpen (H : Set GQ))
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    (π : H →* G) (hc : Continuous π) (hs : Surjective π)
    (s : Set G) {P : GQ → Prop}
    (hp : ∀ σ : H, π σ ∈ s → P σ) :
    Often ((H.index : ℝ)⁻¹ * fraction s) P := by
  classical
  let f (t : Set G) := (Subtype.val : H → GQ) '' (π ⁻¹' t)
  have hf (t : Set G) : IsClopen (f t) := by
    have h := (isClopen_discrete t).preimage hc
    exact ⟨(H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal.isClosedMap _ h.isClosed,
      hH.isOpenEmbedding_subtypeVal.isOpenMap _ h.isOpen⟩
  refine ⟨f s, hf s, ?_, fun _ h => ?_⟩
  case refine_2 =>
    obtain ⟨σ, h, rfl⟩ := h
    exact hp σ h
  have fibers (g : G) : haarGQ.real (f {g}) = haarGQ.real (f {1}) := by
    obtain ⟨y, rfl⟩ := hs g
    have h : f {1} = ((y : GQ) * ·) ⁻¹' f {π y} := by
      ext x
      constructor
      · rintro ⟨z, (hz : π z = 1), rfl⟩
        exact ⟨y * z, show π _ = π y by rw [map_mul, hz, mul_one], rfl⟩
      · rintro ⟨z, (hz : π z = π y), h⟩
        refine ⟨y⁻¹ * z, show π _ = 1 by rw [map_mul, map_inv, hz, inv_mul_cancel], ?_⟩
        change (y : GQ)⁻¹ * (z : GQ) = x
        rw [h, inv_mul_cancel_left]
    rw [h, Measure.real_def, Measure.real_def, measure_preimage_mul]
  have mass (t : Set G) : haarGQ.real (f t) = t.ncard * haarGQ.real (f {1}) := by
    let := Fintype.ofFinite t
    have h : f t = ⋃ g : t, f {g.val} := by
      simp_rw [f, ← Set.image_iUnion, ← Set.preimage_iUnion]
      congr 2
      ext
      simp
    rw [h, measureReal_iUnion_fintype _ (fun g ↦ (hf _).isOpen.measurableSet)]
    · rw [Finset.sum_congr rfl (fun (g : t) _ ↦ fibers g.val), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    · intro g g' hne
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, (hx : π x = g), rfl⟩ ⟨x', (hx' : π x' = g'), h⟩
      exact hne (Subtype.ext (hx.symm.trans ((congrArg π (Subtype.ext h.symm)).trans hx')))
  have h := mass Set.univ
  have hH' : f Set.univ = H := by ext; simp [f]
  rw [hH', Often.mass_subgroup _ hH, Set.ncard_univ] at h
  have hcard : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos (α := G) |>.ne'
  rw [mass, h, fraction, mul_comm, ← mul_assoc, div_mul_cancel₀ _ hcard]

end Mass

open Matrix

variable {B : Type}

/-- Label at a particular level. -/
abbrev Part (B : Type) (q : ℕ) := B → ZMod q

section

variable {q : ℕ} [NeZero q]

def embed : Part B q →+ (B → QZ) :=
  AddMonoidHom.mk' (fun x ↦ QZ.ofZMod q ∘ x) (by intro _ _; ext; simp)

lemma embed_killed (x : Part B q) : q • embed x = 0 := QZ.nsmul_ofZMod_vec x

lemma exists_embed {x : B → QZ} (h : q • x = 0) : ∃ y : Part B q, embed y = x :=
  QZ.exists_ofZMod_vec h

variable [Fintype B]

lemma card_part : Nat.card (Part B q) = q ^ Fintype.card B := by
  classical
  simp [Part, Nat.card_eq_fintype_card, ZMod.card]

variable [DecidableEq B]

/-- Matrix acting on a part. -/
def doPart (g : GL B (ZMod q)) : Part B q →+ Part B q := mvAdd g.val

omit [NeZero q] in
lemma doPart_mul (g h : GL B (ZMod q)) (x : Part B q) :
    doPart (g * h) x = doPart g (doPart h x) := mul_mv _ _ x

def low (q : ℕ) [NeZero q] : GL B ZHat →* GL B (ZMod q) :=
  GeneralLinearGroup.map (ZHat.mod q)

lemma continuous_low : Continuous (low q : GL B ZHat → GL B (ZMod q)) :=
  (ZHat.continuous_mod q).generalLinearGroup_map

lemma mv_embed (g : GL B ZHat) (x : Part B q) :
    mv g.val (embed x) = embed (doPart (low q g) x) := mv_ofZMod g.val x

end

variable (K : AddSubgroup (B → QZ))

abbrev Bins (q : ℕ) [NeZero q] := Part B q ⧸ K.comap embed

def binMap (q : ℕ) [NeZero q] : Part B q →+ Bins K q :=
  QuotientAddGroup.mk' _

section
variable {q : ℕ} [NeZero q]

lemma surjective_binMap : Surjective (binMap K q) := QuotientAddGroup.mk'_surjective _

lemma binMap_eq_zero {x} : binMap K q x = 0 ↔ embed x ∈ K :=
  QuotientAddGroup.eq_zero_iff _

lemma binMap_eq {x y} : binMap K q x = binMap K q y ↔ embed x - embed y ∈ K := by
  rw [← sub_eq_zero, ← map_sub, binMap_eq_zero, map_sub]

lemma bins_killed (x : Bins K q) : q • x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_binMap K x
  rw [← map_nsmul, binMap_eq_zero, map_nsmul, embed_killed]
  exact K.zero_mem

lemma card_bins_le [Fintype B] : Nat.card (Bins K q) ≤ q ^ Fintype.card B := by
  rw [← card_part]
  exact Nat.card_le_card_of_surjective _ (surjective_binMap K)


end

lemma kill_multiple {M : Type*} [AddCommGroup M] {x : M} {m n : ℕ}
    (hx : m • x = 0) (h : m ∣ n) : n • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx).trans h)

variable {J : Type} [Fintype J]

lemma bin_eq_of_sum {q : J → ℕ} [∀ j, NeZero (q j)] (hq : ∀ j, (q j).Prime)
    (hi : Injective q)
    {x y : ∀ j, Part B (q j)}
    (h : ∑ j, embed (x j) - ∑ j, embed (y j) ∈ K)
    (j : J) : binMap K (q j) (x j) = binMap K (q j) (y j) := by
  classical
  let n := ∏ l ∈ Finset.univ.erase j, q l
  have hc : Nat.Coprime (q j) n :=
    .prod_right fun l hl ↦ (Nat.coprime_primes (hq _) (hq _)).mpr
      (hi.ne (Finset.mem_erase.mp hl).1.symm)
  rw [← Finset.sum_sub_distrib] at h
  have h' := K.nsmul_mem h n
  rw [Finset.smul_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_] at h'
  swap
  · intro l hl hlj
    refine kill_multiple (m := q l) ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hlj,hl⟩))
    rw [← map_sub, embed_killed]
  rw [← map_sub, ← map_nsmul, ← binMap_eq_zero, map_nsmul] at h'
  have hd := Nat.dvd_gcd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (bins_killed K (q := q j) _))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h')
  rwa [hc, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul, map_sub, sub_eq_zero] at hd

variable [Fintype B] [DecidableEq B]

/-- Some element moves a q-torsion label out of the kernel. -/
def MovesAt (ρ : GQ →* GL B ZHat) (H : Subgroup GQ) (q : ℕ) : Prop :=
  ∃ σ ∈ H, ∃ x ∈ K, q • x = 0 ∧ mv (ρ σ).val x ∉ K

lemma MovesAt.moves {ρ : GQ →* GL B ZHat} {H : Subgroup GQ} {q : ℕ} [NeZero q]
    (h : MovesAt K ρ H q) :
    ∃ σ : H, Moves (binMap K q) (doPart (low q (ρ σ))) := by
  obtain ⟨σ, hs, x, hx, hk, hno⟩ := h
  obtain ⟨y, rfl⟩ := exists_embed hk
  rw [mv_embed] at hno
  exact ⟨⟨σ, hs⟩, y, (binMap_eq_zero _).mpr hx, mt (binMap_eq_zero _).mp hno⟩

lemma MovesAt.bin_count {ρ : GQ →* GL B ZHat} {H : Subgroup GQ} {q : ℕ} [NeZero q]
    (hq : q.Prime) (h : MovesAt K ρ H q) : q ≤ Nat.card (Bins K q) := by
  obtain ⟨_, hs⟩ := h.moves K
  exact hs.bin_count _ hq (bins_killed K)


variable {I : Type}

lemma often_reset [Nonempty J]
    {q : J → ℕ} [∀ j, NeZero (q j)]
    (ρ : GQ →* GL B ZHat) (hc : Continuous ρ)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (hq : ∀ j, (q j).Prime) (hl : ∀ j, 1 / (q j : ℝ) ≤ θ)
    (hm : ∀ j, MovesAt K ρ H (q j))
    (y : ∀ j, I → Part B (q j)) :
    let π := fun j ↦ binMap K (q j)
    ∃ z : ∀ j, I → Part B (q j),
      (∀ j i, π j (z j i) = π j (y j i)) ∧
      (∀ j, (Set.range (z j)).ncard ≤ (Set.range (π j ∘ y j)).ncard) ∧
      Often ((H.index : ℝ)⁻¹ * θ ^ 2) fun σ ↦ σ ∈ H ∧
        potential π (fun j ↦ doPart (low (q j) (ρ σ)) ∘ z j)
          ≤ max (32 * θ) (potential π y - θ ^ 2) := by
  intro π
  let red : H →* (∀ j, GL B (ZMod (q j))) :=
    MonoidHom.pi fun j ↦ (low (q j)).comp (ρ.comp H.subtype)
  have hred : Continuous red.rangeRestrict := by
    refine Continuous.subtype_mk (?_ : Continuous red) _
    exact continuous_pi fun j ↦ continuous_low.comp (hc.comp continuous_subtype_val)
  let act (j) (g : red.range) := doPart (g.val j)
  have hmove (j) : ∃ g, Moves (π j) (act j g) := by
    obtain ⟨σ, hs⟩ := (hm j).moves K
    exact ⟨red.rangeRestrict σ, hs⟩
  obtain ⟨z, hz, hz', hf⟩ := reset π hθ h1 act
    (fun j g h b ↦ doPart_mul (g.val j) (h.val j) b) q hq hl
    (fun _ ↦ bins_killed K) hmove y
  refine ⟨z, hz, hz', ?_⟩
  refine Often.mono ?_ (mul_le_mul_of_nonneg_left hf (by positivity)) (fun _ ↦ id)
  exact Often.of_finite hH red.rangeRestrict hred red.rangeRestrict_surjective _
    fun σ h ↦ ⟨σ.prop, h⟩

/-- A strategy to compress an array of labels, as used by D.

At each step a conjugation acts on the labels; we then shift each of them independently.
We can use all conjugations in some clopen set of mass ≥ δ (depending on the history
to date). They must fix the de Rham fields, encoded here as membership in H.
At the end there are few distinct labels left.
(This enables a final transfer using *all* conjugations in H.)
-/
def Compression (ρ : GQ →* GL B ZHat) (H : Subgroup GQ)
    (allowed : Set (B → QZ)) (n : ℕ) (target δ : ℝ) :
    ℕ → (I → B → QZ) → Prop
  | 0, L => n • L = 0 ∧ ((Set.range L).ncard : ℝ) ≤ target
  | s + 1, L => n • L = 0 ∧ Often δ fun σ ↦ σ ∈ H ∧
      ∃ L', (∀ i, L' i - mv (ρ σ).val (L i) ∈ allowed) ∧
        Compression ρ H allowed n target δ s L'

section Array

variable {q : J → ℕ} [∀ j, NeZero (q j)]
variable {aux : ℕ} [NeZero aux]

/-- Combine components into actual labels. -/
def labels (y : ∀ j, I → Part B (q j)) (x : I → Part B aux) :
    I → B → QZ := fun i => embed (x i) + ∑ j, embed (y j i)

lemma mv_labels (g : GL B ZHat) (y : ∀ j, I → Part B (q j))
    (x : I → Part B aux) (i : I) :
    mv g.val (labels y x i) =
      labels (fun j ↦ doPart (low (q j) g) ∘ y j)
        (doPart (low aux g) ∘ x) i := by
  rw [labels, ← mvAdd_apply, map_add, map_sum]
  simp only [mvAdd_apply, mv_embed, labels, Function.comp_apply]

omit [Fintype B] [DecidableEq B] in
lemma labels_killed {n : ℕ} (hqa : ∀ j, q j ∣ n) (haux : aux ∣ n)
    (y : ∀ j, I → Part B (q j)) (x : I → Part B aux) :
    n • labels y x = 0 := by
  funext i
  change n • (embed (x i) + ∑ j, embed (y j i)) = 0
  rw [smul_add, Finset.smul_sum, kill_multiple (embed_killed _) haux, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ kill_multiple (embed_killed _) (hqa j)

omit [DecidableEq B] in
lemma labels_count
    (y : ∀ j, I → Part B (q j)) (x : I → Part B aux) :
    (Set.range (labels y x)).ncard ≤ aux ^ Fintype.card B *
      ∏ j, (Set.range (y j)).ncard := by
  let f (z : Part B aux × ∀ j, Set.range (y j)) : B → QZ :=
    embed z.1 + ∑ j, embed (z.2 j).val
  have h : Set.range (labels y x) ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(x i, fun j ↦ ⟨_, ⟨i,rfl⟩⟩), rfl⟩
  refine ((Set.ncard_le_ncard h).trans (range_ncard_le f)).trans ?_
  rw [Nat.card_prod, card_part, Nat.card_pi]
  simp_rw [Nat.card_coe_set_eq]
  exact le_rfl

omit [Fintype B] [DecidableEq B] in
lemma correct_aux
    (allowed : Set (B → QZ))
    (haux : ∀ t ∈ K, ∃ s ∈ allowed, aux • (s - t) = 0)
    (y z : ∀ j, I → Part B (q j))
    (hz : ∀ j i, binMap K (q j) (z j i) = binMap K (q j) (y j i))
    (x : I → Part B aux) :
    ∃ x' : I → Part B aux, ∀ i, labels z x' i - labels y x i ∈ allowed := by
  let t i := ∑ j, embed (z j i) - ∑ j, embed (y j i)
  have ht (i) : t i ∈ K := by
    unfold t
    rw [← Finset.sum_sub_distrib]
    exact K.sum_mem fun j _ ↦ (binMap_eq K).mp (hz j i)
  choose s hs hs' using fun i ↦ haux _ (ht i)
  choose v hv using fun i ↦ exists_embed (hs' i)
  refine ⟨fun i ↦ x i + v i, fun i ↦ ?_⟩
  suffices labels z (fun i ↦ x i + v i) i - labels y x i = s i by rw [this]; exact hs i
  rw [labels, labels, map_add, hv, add_assoc, add_sub_add_left_eq_sub,
    add_sub_assoc]
  exact sub_add_cancel _ _

end Array

lemma build_compression [Nonempty J]
    {q : J → ℕ} [∀ j, NeZero (q j)]
    (ρ : GQ →* GL B ZHat) (hc : Continuous ρ)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (hq : ∀ j, (q j).Prime) (hl : ∀ j, 1 / (q j : ℝ) ≤ θ)
    (hm : ∀ j, MovesAt K ρ H (q j))
    {aux : ℕ} [NeZero aux]
    (allowed : Set (B → QZ))
    (haux : ∀ t ∈ K, ∃ s ∈ allowed, aux • (s - t) = 0)
    (n : ℕ) (hd : ∀ j, q j ∣ n) (hd' : aux ∣ n)
    (target : ℝ)
    (hsave : ∀ y : ∀ j, I → Part B (q j),
      potential (fun j ↦ binMap K (q j)) y ≤ 32 * θ →
      ((aux ^ Fintype.card B *
        ∏ j, (Set.range (binMap K (q j) ∘ y j)).ncard : ℕ) : ℝ) ≤ target)
    (m : ℕ) (hmθ : 1 ≤ m * θ ^ 2)
    (y₀ : ∀ j, I → Part B (q j)) (x₀ : I → Part B aux) :
    Compression ρ H allowed n target ((H.index : ℝ)⁻¹ * θ ^ 2) (m + 1) (labels y₀ x₀) := by
  let π (j) := binMap K (q j)
  let P := Compression (I := I) ρ H allowed n target ((H.index : ℝ)⁻¹ * θ ^ 2)
  have recStep (s : ℕ) (y : ∀ j, I → Part B (q j)) (x : I → Part B aux)
      (h : potential π y ≤ 32 * θ + s * θ ^ 2) :
      ∃ L', (∀ i, L' i - labels y x i ∈ allowed) ∧ P s L' := by
    induction s using Nat.strong_induction_on generalizing y x with
    | _ s ih =>
      obtain ⟨z, hz, hz', hz''⟩ := often_reset K ρ hc H hH hθ h1 hq hl hm y
      obtain ⟨x', hx'⟩ := correct_aux K allowed haux y z hz x
      refine ⟨labels z x', hx', ?_⟩
      cases s with
      | zero =>
        unfold P; rw [Compression]
        refine ⟨labels_killed hd hd' _ _, le_trans ?_ (hsave y (by simpa using h))⟩
        exact_mod_cast (labels_count z x').trans
          (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun j _ ↦ hz' j)))
      | succ s =>
        unfold P; rw [Compression]
        refine ⟨labels_killed hd hd' _ _, hz''.mono le_rfl fun σ ⟨hs, hp⟩ ↦ ⟨hs, ?_⟩⟩
        simp_rw [mv_labels]
        refine ih s (Nat.lt_succ_self _) _ _ (hp.trans (max_le ?_ ?_))
        · exact le_add_of_nonneg_right (by positivity)
        · rw [sub_le_iff_le_add, add_assoc, ← add_one_mul]
          exact_mod_cast h
  rw [Compression]
  refine ⟨labels_killed hd hd' _ _, (Often.subgroup H hH).mono ?_ fun σ hs ↦ ⟨hs, ?_⟩⟩
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ h1)
  · simp_rw [mv_labels]
    exact recStep _ _ _ ((potential_le_one π _).trans
      (hmθ.trans (le_add_of_nonneg_left (by positivity))))

open Filter

/-- The collision strategy of D.

* Fix the space and a large positive integer `D`, and use it to fix
  the (small) saving exponent `η` that will be needed.
* Take `T` sufficiently large and `T²+1` rounds
  (the last need not reduce potential further; it's for making
  label counts themselves small, not just bin counts).
* Use `u=T^D` primes q between u and u³. Start with all bins
  occupied independently for all these primes; `k` counts joint bins.
  Pay for the auxiliary level 2^u by `saving`.
* The allowed shifts must let us approximate kernel elements
  **mod auxiliary-level torsion**; this permits a radius ≈2^(−u)
  in our application.
* Each round uses mass at least [G:H]⁻¹ T⁻².
  The resulting array uses only k^(1−η) actual labels.

Labels can be used with arbitrary multiplicities.
-/
lemma compression_eventually
    (ρ : GQ →* GL B ZHat) (hc : Continuous ρ)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (hm : ∀ᶠ q : ℕ in atTop, q.Prime → MovesAt K ρ H q)
    (D : ℕ) (hD : 1 ≤ D)
    (η : ℝ) (hη : 0 ≤ η) (he : (6 : ℝ) * D * Fintype.card B * η ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∃ k ≥ T, ∃ n : ℕ, 0 < n ∧
      ∃ L : Fin k → B → QZ,
        (∀ i i', L i - L i' ∈ K → i = i') ∧
        ∀ A : Set (B → QZ),
        (∀ t ∈ K, ∃ s ∈ A, (2 ^ (T ^ D) : ℕ) • (s - t) = 0) →
        ∀ {I : Type} (dup : I → Fin k),
          Compression ρ H A n ((k : ℝ) ^ (1 - η))
            ((H.index : ℝ)⁻¹ * (1 / (T : ℝ)) ^ 2) (T ^ 2 + 1) (L ∘ dup) := by
  classical
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop q₀, eventually_ge_atTop 100,
    eventually_ge_atTop ((2 ^ Fintype.card B * 32) ^ 2)] with T hTq hT hT'
  have hTp : 0 < T := by omega
  let u := T ^ D
  have hu : T ≤ u := Nat.le_self_pow (by omega) _
  obtain ⟨q, hinj, hpr, hl, hg⟩ := exists_primes u (hT.trans hu)
  let aux := 2 ^ u
  let n := aux * ∏ j, q j
  have : NeZero u := ⟨(hTp.trans_le hu).ne'⟩
  have : ∀ j, NeZero (q j) := fun j => ⟨(hpr j).ne_zero⟩
  have : NeZero aux := ⟨pow_ne_zero _ (by decide)⟩
  let X := (j : Fin u) → Bins K (q j)
  let k := Nat.card X
  have hmove (j) := hq₀ (q j) ((hTq.trans hu).trans (hl j)) (hpr j)
  let e : Fin k ≃ X := (Finite.equivFin X).symm
  have hk : k = ∏ j, Nat.card (Bins K (q j)) := Nat.card_pi
  choose y hy using fun j i => surjective_binMap K (e i j)
  refine ⟨k, ?_, n, ?_, labels y (fun _ ↦ (0 : Part B aux)), ?_, ?_⟩
  · have hkpos : 0 < k := Nat.card_pos
    have hlarge : T ≤ Nat.card (Bins K (q 0)) :=
      (hu.trans (hl 0)).trans ((hmove 0).bin_count K (hpr 0))
    exact hlarge.trans (Nat.le_of_dvd hkpos
      (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)))
  · exact Nat.mul_pos (NeZero.pos aux) (Finset.prod_pos fun j _ => (hpr j).pos)
  · intro i i' h
    simp only [labels, map_zero, zero_add] at h
    apply e.injective
    funext j
    rw [← hy, ← hy]
    exact bin_eq_of_sum K hpr hinj (x := fun j ↦ y j i) (y := fun j ↦ y j i') h j
  intro A hA I dup
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hTp
  refine build_compression K ρ hc H hH (by positivity)
    (div_le_one_of_le₀ hT1 (by positivity))
    hpr ?_ hmove (aux := aux) A hA n
    (fun j => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
    (dvd_mul_right ..) _ ?_ (T ^ 2) ?_ (fun j ↦ y j ∘ dup) (fun _ ↦ 0)
  · intro j
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu.trans (hl j))
  · intro z hz
    rw [hk, show aux = 2 ^ Fintype.card (Fin u) by simp [aux]]
    rw [mul_one_div] at hz
    apply saving (T := T) (by exact_mod_cast hT') hη he _ _ (fun _ ↦ Nat.card_pos) _ hz
    intro j
    exact (card_bins_le K).trans (Nat.pow_le_pow_left (hg j) _)
  · rw [Nat.cast_pow, ← mul_pow, mul_one_div, div_self (by positivity), one_pow]

end OAI.NumberTheory.Transcendence.MumfordTate.D
