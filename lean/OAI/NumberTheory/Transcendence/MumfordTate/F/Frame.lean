module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Protocol

/-!
# The linear-algebra frame in the Frobenius argument

A measured space is used to study Frobenius on a subquotient. Here we
develop the linear algebra over arbitrary fields in such a frame, and
its relation to the slot polynomials. In application we have such
frames over ℚ (Betti) and a number field (de Rham), and we extend them
to various coefficient fields.

Key structures in a frame:

* `Passes`: compatibility of invertible linear maps with the frame
  (later e.g. the comparison isomorphism, or a Frobenius);
* `wall`: subspace of slot vectors in the measured space with
  vanishing value on the subquotient at the distinguished endomorphism
  `c`. Compatible with every pair satisfying `Passes`;
* `jet`: annihilation condition on slot vectors, measured by Taylor
  coefficients in the subquotient.

`Passes.collapse`: the wall and the staggered jet-kernel together span a space of
codimension at least the multiplicity under consideration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix

variable {T r K L M : Type} [Field K] [Field L] [Field M]
variable [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r] {s : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S]

def stagger (s : ℕ) (A : GL T R) : GL (T × Fin s) R :=
  glBlockDiagonal fun i => A ^ i.val

lemma stretches_eq (A : GL T R) (s f : ℕ) :
    stretches s f A = stagger s (A ^ f) := by
  unfold stretches stagger
  simp only [← pow_mul', Nat.mul_comm]

lemma map_stagger (j : R →+* S) (A : GL T R) :
    GeneralLinearGroup.map j (stagger s A) = stagger s (GeneralLinearGroup.map j A) := by
  simp [stagger, map_glBlockDiagonal]

lemma map_across (j : R →+* S) (A : GL T R) :
    GeneralLinearGroup.map j (across s A) = across s (GeneralLinearGroup.map j A) :=
  map_glBlockDiagonal j (fun _ => A)

end

lemma mv_surjective (U : GL T K) : Function.Surjective U.val.mulVec :=
  fun y => ⟨U⁻¹.val *ᵥ y, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

lemma lane_stagger (A : GL T K) (x : T × Fin s → K) (i : Fin s) :
    lane i ((stagger s A).val *ᵥ x) = (A ^ i.val).val *ᵥ lane i x :=
  funext fun t => mulVec_blockDiagonal (fun i : Fin s => (A ^ i.val).val) x t i

lemma lane_stagger_inv (A : GL T K) (x : T × Fin s → K) (i : Fin s) :
    lane i ((stagger s A)⁻¹.val *ᵥ x) = (A ^ i.val)⁻¹.val *ᵥ lane i x :=
  funext fun t => mulVec_blockDiagonal (fun i : Fin s => (A ^ i.val)⁻¹.val) x t i

lemma lane_across (A : GL T K) (x : T × Fin s → K) (i : Fin s) :
    lane i ((across s A).val *ᵥ x) = A.val *ᵥ lane i x :=
  funext fun t => mulVec_blockDiagonal (fun _ => A.val) x t i

lemma across_parcel (A : GL T K) (p : Polynomial K) (v : T → K) :
    (across s A).val *ᵥ parcel s p v = parcel s p (A.val *ᵥ v) :=
  lane_ext fun i => by rw [lane_across, lane_parcel, lane_parcel, mulVec_smul]

lemma trow_across (A : GL T K) (α : K) (j : ℕ) (x : T × Fin s → K) :
    trow α j ((across s A).val *ᵥ x) = A.val *ᵥ trow α j x := by
  simp only [trow_apply, lane_across, mulVec_sum, mulVec_smul]

/-- A subquotient `r` of an ambient space `T`, with specified endomorphism
`c` on it. We record it by a projection `pr` onto the subspace of `T`,
a map `q` on all of `T` giving the quotient there, and a section `back`. -/
@[ext]
structure Frame (T r K : Type) [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r] [Field K] where
  pr : Matrix T T K
  q : Matrix r T K
  back : Matrix T r K
  c : Matrix r r K
  pr_pr : pr * pr = pr
  pr_back : pr * back = back
  q_back : q * back = 1

namespace Frame
variable (R : Frame T r K)

@[simps]
def base (κ : K →+* L) : Frame T r L where
  pr := R.pr.map κ
  q := R.q.map κ
  back := R.back.map κ
  c := R.c.map κ
  pr_pr := by rw [← Matrix.map_mul, pr_pr]
  pr_back := by rw [← Matrix.map_mul, pr_back]
  q_back := by rw [← Matrix.map_mul, q_back]; simp

lemma base_base (κ : K →+* L) (j : L →+* M) :
    (R.base κ).base j = R.base (j.comp κ) := rfl

def space : Submodule K (T → K) := R.pr.mulVecLin.range

lemma mem_space (x : T → K) : x ∈ R.space ↔ R.pr *ᵥ x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, pr_pr]
  · exact fun h => ⟨x,h⟩

lemma back_mem (v : r → K) : R.back *ᵥ v ∈ R.space := by
  rw [mem_space, mulVec_mulVec, pr_back]

lemma q_surjective : Function.Surjective R.q.mulVec :=
  fun v => ⟨R.back *ᵥ v, by rw [mulVec_mulVec, q_back, one_mulVec]⟩

/-- The ambient and subquotient maps are compatible with the data.
This does not require the chosen splittings to be respected. -/
structure Passes (S : Frame T r K) (P : GL T K) (Q : GL r K) : Prop where
  space : S.pr * (P.val * R.pr) = P.val * R.pr
  quotient : S.q * (P.val * R.pr) = Q.val * (R.q * R.pr)
  inter : S.c * Q.val = Q.val * R.c

variable {R} {S U : Frame T r K} {P : GL T K} {Q : GL r K}

lemma Passes.commute (h : R.Passes R P Q) : Commute R.c Q.val := h.inter

lemma Passes.mem (h : R.Passes S P Q) {x} (hx : x ∈ R.space) :
    P.val *ᵥ x ∈ S.space := by
  rw [mem_space, ← (R.mem_space x).mp hx, mulVec_mulVec x, mulVec_mulVec, h.space]

lemma Passes.eval (h : R.Passes S P Q) {x} (hx : x ∈ R.space) :
    S.q *ᵥ P.val *ᵥ x = Q.val *ᵥ R.q *ᵥ x := by
  rw [← (R.mem_space x).mp hx, mulVec_mulVec x, mulVec_mulVec, h.quotient,
    ← mulVec_mulVec, ← mulVec_mulVec]

lemma passes_of_mem_eval
    (hm : ∀ x ∈ R.space, P.val *ᵥ x ∈ S.space)
    (hq : ∀ x ∈ R.space, S.q *ᵥ P.val *ᵥ x = Q.val *ᵥ R.q *ᵥ x)
    (hi : S.c * Q.val = Q.val * R.c) : R.Passes S P Q := by
  refine ⟨?_, ?_, hi⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    simpa only [mem_space, mulVec_mulVec, Matrix.mul_assoc] using
      hm (R.pr *ᵥ (Pi.single i 1)) ⟨_, rfl⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using
      hq (R.pr *ᵥ (Pi.single i 1)) ⟨_, rfl⟩

lemma passes_one (R : Frame T r K) : R.Passes R 1 1 := ⟨by simp [pr_pr], by simp, by simp⟩

lemma Passes.mul {P' : GL T K} {Q' : GL r K}
    (h : S.Passes U P Q) (h' : R.Passes S P' Q') : R.Passes U (P * P') (Q * Q') := by
  apply passes_of_mem_eval
  · intro x hx
    rw [Units.val_mul, ← mulVec_mulVec]
    exact h.mem (h'.mem hx)
  · intro x hx
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, h.eval (h'.mem hx), h'.eval hx,
      ← mulVec_mulVec]
  · rw [Units.val_mul, ← mul_assoc, h.inter, mul_assoc, h'.inter, mul_assoc]

lemma Passes.pow (h : R.Passes R P Q) (n : ℕ) : R.Passes R (P ^ n) (Q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact passes_one R
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Passes.mem_inv (h : R.Passes R P Q) {x} (hx : x ∈ R.space) :
    P⁻¹.val *ᵥ x ∈ R.space := by
  let f : R.space →ₗ[K] R.space := P.val.mulVecLin.restrict (fun _ => h.mem)
  have hi : Function.Injective f := by
    intro x y e
    exact Subtype.ext (mulVec_injective_of_isUnit P.isUnit (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨x,hx⟩
  have he : P.val *ᵥ y.val = x := congrArg Subtype.val hy
  rw [← he, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact y.property

lemma passes_of_base (κ : K →+* L)
    (h : (R.base κ).Passes (S.base κ)
      (GeneralLinearGroup.map κ P) (GeneralLinearGroup.map κ Q)) :
    R.Passes S P Q := by
  constructor <;> apply Matrix.map_injective κ.injective <;> simp only [Matrix.map_mul]
  · exact h.space
  · exact h.quotient
  · exact h.inter

variable (R)

def Supported (x : T × Fin s → K) : Prop :=
  ∀ i, lane i x ∈ R.space

variable {R} {x y : T × Fin s → K}

lemma Supported.sub (hx : R.Supported x) (hy : R.Supported y) : R.Supported (x-y) :=
  fun i => by rw [map_sub]; exact Submodule.sub_mem _ (hx i) (hy i)

lemma Supported.smul (c : K) (hx : R.Supported x) : R.Supported (c • x) :=
  fun i => by rw [map_smul]; exact Submodule.smul_mem _ _ (hx i)

lemma supported_sum {J : Type} [Fintype J] {z : J → T × Fin s → K}
    (hz : ∀ j, R.Supported (z j)) :
    R.Supported (∑ j, z j) :=
  fun i => by rw [map_sum]; exact Submodule.sum_mem _ fun j _ => hz j i

lemma supported_parcel {v : T → K} (hv : v ∈ R.space) (p : Polynomial K) :
    R.Supported (parcel s p v) :=
  fun i => by rw [lane_parcel]; exact Submodule.smul_mem _ _ hv

lemma Passes.across_supported (h : R.Passes S P Q) (hx : R.Supported x) :
    S.Supported ((across s P).val *ᵥ x) :=
  fun i => by rw [lane_across]; exact h.mem (hx i)

lemma Passes.stagger_supported (h : R.Passes R P Q) (hx : R.Supported x) :
    R.Supported ((stagger s P).val *ᵥ x) :=
  fun i => by rw [lane_stagger]; exact (h.pow i.val).mem (hx i)

variable (R)

/-- Evaluation at `c` through the chosen quotient map. -/
def readout : (T × Fin s → K) →ₗ[K] r → K := laneEval R.c R.q

variable {R}

lemma Passes.across_readout (h : R.Passes S P Q) (hx : R.Supported x) :
    S.readout ((across s P).val *ᵥ x) = Q.val *ᵥ (R.readout x) := by
  rw [readout, readout, laneEval_apply, laneEval_apply, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : S.c ^ i.val * Q.val = Q.val * R.c ^ i.val := by
    induction i.val with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_assoc, h.inter, ← mul_assoc, ih, mul_assoc]
  rw [lane_across, h.eval (hx i), mulVec_mulVec, he, ← mulVec_mulVec]

lemma Passes.stagger_readout (h : R.Passes R P Q) (hx : R.Supported x) :
    R.readout ((stagger s P).val *ᵥ x) = laneEval (R.c * Q.val) R.q x := by
  rw [readout, laneEval_apply, laneEval_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lane_stagger, (h.pow _).eval (hx i), Units.val_pow_eq_pow_val,
    h.commute.mul_pow, ← mulVec_mulVec]

lemma Passes.stagger_inv_supported (h : R.Passes R P Q) (hx : R.Supported x) :
    R.Supported ((stagger s P)⁻¹.val *ᵥ x) :=
  fun i => by rw [lane_stagger_inv]; exact (h.pow i.val).mem_inv (hx i)

variable (R)

/-- Put a vector back in slot zero. -/
def reset (s : ℕ) : (r → K) →ₗ[K] (T × Fin s → K) :=
  parcel s 1 ∘ₗ R.back.mulVecLin

lemma supported_reset (v : r → K) : R.Supported (R.reset s v) :=
  supported_parcel (R.back_mem v) _

lemma laneEval_reset (A : Matrix r r K) (hs : 0 < s) (v : r → K) :
    laneEval A R.q (R.reset s v) = v := by
  change laneEval _ _ (parcel s 1 (R.back *ᵥ v)) = _
  rw [laneEval_parcel _ _ (by simpa using hs), map_one, one_mulVec, mulVec_mulVec,
    q_back, one_mulVec]

lemma readout_reset (hs : 0 < s) (v : r → K) :
    R.readout (R.reset s v) = v := R.laneEval_reset _ hs v

def test : (T × Fin s → K) →ₗ[K] ((T × Fin s) ⊕ r → K) :=
  LinearMap.pi (Sum.elim
    (fun (t,i) => LinearMap.proj t ∘ₗ (R.pr.mulVecLin - LinearMap.id) ∘ₗ lane i)
    (fun j => LinearMap.proj j ∘ₗ R.readout))

/-- The supported vectors vanishing at `c` in the subquotient. -/
def wall (s : ℕ) : Submodule K (T × Fin s → K) := R.test.ker

lemma map_test (κ : K →+* L) (x : T × Fin s → K) :
    κ ∘ R.test x = (R.base κ).test (κ ∘ x) := by
  funext a
  rcases a with ⟨t,i⟩ | j
  · change κ ((R.pr *ᵥ lane i x) t - lane i x t) = _
    rw [map_sub, κ.map_mulVec]
    rfl
  · exact congrFun (map_laneEval κ R.c R.q x) j

lemma mem_wall : x ∈ R.wall s ↔ R.Supported x ∧ R.readout x = 0 := by
  rw [wall, LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨fun i => ?_, funext fun j => congrFun h (.inr j)⟩
    rw [mem_space, ← sub_eq_zero]
    exact funext fun t => congrFun h (.inl (t,i))
  · rintro ⟨hs,hr⟩
    funext a
    rcases a with ⟨t,i⟩ | j
    · exact congrFun (sub_eq_zero.mpr ((R.mem_space _).mp (hs i))) t
    · exact congrFun hr j

variable {R}

lemma Supported.sub_reset (hx : R.Supported x) (hs : 0 < s) :
    x - R.reset s (R.readout x) ∈ R.wall s := by
  rw [mem_wall, map_sub, readout_reset _ hs]
  exact ⟨hx.sub (R.supported_reset _), sub_self _⟩

lemma Passes.mem_wall (h : R.Passes S P Q) (hx : x ∈ R.wall s) :
    (across s P).val *ᵥ x ∈ S.wall s := by
  rw [Frame.mem_wall] at hx ⊢
  exact ⟨h.across_supported hx.1, by rw [h.across_readout hx.1, hx.2, mulVec_zero]⟩

lemma wall_map {J : Type} [Fintype J] (κ : K →+* L) {W : Matrix (T × Fin s) J K}
    (hW : W.mulVecLin.range = R.wall s) :
    (W.map κ).mulVecLin.range = (R.base κ).wall s :=
  range_eq_ker_map κ (R.map_test κ) hW

lemma exists_wall (R : Frame T r K) (s : ℕ) :
    ∃ (w : ℕ) (W : Matrix (T × Fin s) (Fin w) K),
      W.rank = w ∧ W.mulVecLin.range = R.wall s := by
  obtain ⟨W,hW⟩ := exists_range (n := Fin (Module.finrank K (R.wall s))) (R.wall s) (by simp)
  exact ⟨_, W, by rw [rank, hW], hW⟩

variable (R)

/-- Taylor coefficients on the subquotient (extended to the full space
using the splitting). -/
def jet (α : K) : (T × Fin s → K) →ₗ[K] (r × Fin (Fintype.card r) → K) :=
  thead α R.q (Fintype.card r)

lemma exists_kernel (α : K) (s : ℕ) :
    ∃ Λ : Matrix (T × Fin s) (T × Fin s) K, Λ.mulVecLin.range = (R.jet α).ker :=
  exists_range _ ((Submodule.finrank_le _).trans (by rw [Module.finrank_pi]))

variable {R}

lemma kernel_map {J : Type} [Fintype J] (κ : K →+* L) {α : K}
    {Λ : Matrix (T × Fin s) J K}
    (hΛ : Λ.mulVecLin.range = (R.jet α).ker) :
    (Λ.map κ).mulVecLin.range = ((R.base κ).jet (κ α)).ker :=
  range_eq_ker_map κ (fun x => map_thead κ α R.q _ x) hΛ

lemma Supported.trow_mem (hx : R.Supported x) (α : K) (j : ℕ) :
    trow α j x ∈ R.space := by
  rw [trow_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

lemma Passes.across_jet (h : R.Passes S P Q) (hx : R.Supported x) (α : K) :
    S.jet α ((across s P).val *ᵥ x) =
      (across (Fintype.card r) Q).val *ᵥ (R.jet α x) :=
  lane_ext fun i => by rw [lane_across, jet, jet, lane_thead, lane_thead,
    trow_across, h.eval (hx.trow_mem ..)]

/-- We can read jets correctly on supported vectors, and the resulting
kernel transports into the kernel in the second setting. The splittings
needn't agree. -/
lemma Passes.exists_jet_read (h : R.Passes S P Q)
    (α : K) (hs : Fintype.card r ≤ s) :
    ∃ f : (T × Fin s → K) →ₗ[K] (r × Fin (Fintype.card r) → K),
      Function.Surjective f ∧
      (∀ x, R.Supported x → f x = R.jet α x) ∧
      ∀ x ∈ f.ker, (across s P).val *ᵥ x ∈ (S.jet α).ker := by
  let U := across s P
  let V := across (Fintype.card r) Q
  let f := V⁻¹.val.mulVecLin ∘ₗ S.jet α ∘ₗ U.val.mulVecLin
  have hf (x) : f x = V⁻¹.val *ᵥ S.jet α (U.val *ᵥ x) := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (mv_surjective V⁻¹).comp
      ((surjective_thead α S.q_surjective hs).comp (mv_surjective U))
  · intro x hx
    rw [hf, h.across_jet hx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro x hx
    rw [LinearMap.mem_ker, hf] at hx
    rw [LinearMap.mem_ker]
    apply mulVec_injective_of_isUnit (V⁻¹).isUnit
    rw [mulVec_zero]
    exact hx

/-- Key rank collapse. In application `P,Q` are crystalline operators on
the ambient space and subquotient respectively. -/
lemma Passes.collapse (h : R.Passes R P Q) (hs : 0 < s)
    {J : Type} [Fintype J] {W : Matrix (T × Fin s) J K}
    {Λ : Matrix (T × Fin s) (T × Fin s) K} {α : K}
    (hW : W.mulVecLin.range = R.wall s) (hΛ : Λ.mulVecLin.range = (R.jet α).ker) :
    (W.fromCols ((stagger s P).val * Λ)).rank +
      (R.c * Q.val).charpoly.rootMultiplicity α ≤ Fintype.card (T × Fin s) := by
  let U := stagger s P
  let B := R.c * Q.val
  let f := laneEval B R.q ∘ₗ U⁻¹.val.mulVecLin
  have hf (x) : f (U.val *ᵥ x) = laneEval B R.q x := by
    simp only [f, LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]
  apply bound_rank_fromCols _ _ f
  · intro y
    exact ⟨_, (hf _).trans (R.laneEval_reset B hs y)⟩
  · rw [hW]
    intro y hy
    obtain ⟨x,rfl⟩ := mv_surjective U y
    obtain ⟨hx,h0⟩ := (R.mem_wall).mp hy
    have hx' := h.stagger_inv_supported hx
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at hx'
    rw [LinearMap.mem_ker, hf]
    exact (h.stagger_readout hx').symm.trans h0
  · rw [mulVecLin_mul, LinearMap.range_comp, hΛ]
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    change f (U.val *ᵥ x) ∈ _
    rw [hf]
    exact laneEval_mem_range B R.q α _ x hx

/-! ## Generating candidate vectors -/

open Polynomial

variable (R)

/-- Describes useful ℓ-adic vectors before applying Galois actions.
They evaluate into the `g`-image after any action on coefficients. -/
def Adapted (g : K[X]) (x : T × Fin s → K) : Prop :=
  R.Supported x ∧ ∀ (A : Matrix r r K) (P : GL T K),
    laneEval A R.q ((across s P).val *ᵥ x) ∈ (aeval A g).mulVecLin.range

variable {R} {g : K[X]}

lemma adapted_parcel {v : T → K} (hv : v ∈ R.space) {p : K[X]}
    (hd : g ∣ p) (hp : p.natDegree < s) : R.Adapted g (parcel s p v) := by
  refine ⟨supported_parcel hv p, fun A P => ?_⟩
  rw [across_parcel, laneEval_parcel _ _ hp]
  obtain ⟨q,rfl⟩ := hd
  rw [map_mul, ← mulVec_mulVec]
  exact ⟨_,rfl⟩

lemma adapted_sum {J : Type} [Fintype J] {z : J → T × Fin s → K}
    (hz : ∀ j, R.Adapted g (z j)) :
    R.Adapted g (∑ j, z j) := by
  refine ⟨supported_sum (fun j => (hz j).1), fun A P => ?_⟩
  rw [mulVec_sum, map_sum]
  exact Submodule.sum_mem _ fun j _ => (hz j).2 A P

lemma Adapted.smul (c : K) (hx : R.Adapted g x) : R.Adapted g (c • x) :=
  ⟨hx.1.smul _, fun A P => by rw [mulVec_smul, map_smul]; exact Submodule.smul_mem _ _ (hx.2 A P)⟩

lemma Adapted.after {P' : GL T K} {Q' : GL r K}
    (hx : R.Adapted g x) (h : R.Passes R P Q) (h' : R.Passes R P' Q') :
    let y := (stagger s P).val *ᵥ (across s P').val *ᵥ x
    R.Supported y ∧ R.readout y ∈ (aeval (R.c * Q.val) g).mulVecLin.range := by
  have hs := h'.across_supported hx.1
  refine ⟨h.stagger_supported hs, ?_⟩
  rw [h.stagger_readout hs]
  exact hx.2 _ _

abbrev Axis (r : Type) [Fintype r] := r × Fin (Fintype.card r)
def depth (a : Axis r) : ℕ := a.2.val

variable (R)

/-- Input polynomials (by coefficients) per axis. Multiply by `m^j`
in row `j`, include via the section, and sum all the vectors so formed. -/
def draw (s n : ℕ) (m : K[X]) : Matrix (T × Fin s) (Axis r × Fin n) K :=
  LinearMap.toMatrix' (∑ a : Axis r,
    spawn s n (m ^ depth a) (R.back.col a.1) ∘ₗ LinearMap.funLeft K K (Prod.mk a))

variable {n : ℕ}

lemma draw_mulVec (m : K[X]) (z : Axis r × Fin n → K) :
    R.draw s n m *ᵥ z =
      ∑ a, spawn s n (m ^ depth a) (R.back.col a.1) (fun i => z (a,i)) := by
  rw [draw, LinearMap.toMatrix'_mulVec, LinearMap.sum_apply]
  rfl

lemma draw_map (κ : K →+* L) (m : K[X]) (hn : 0 < n) :
    (R.draw s n m).map κ = (R.base κ).draw s n (m.map κ) := by
  apply map_toMatrix
  intro z
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, base_back, col_map]
  ext
  rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Function.comp_apply (f := κ), map_spawn _ _ _ hn, Polynomial.map_pow]
  rfl

lemma back_col_mem (b : r) : R.back.col b ∈ R.space := by
  obtain ⟨v,hv⟩ := col_mem_range R.back b
  rw [← hv]
  exact R.back_mem _

lemma supported_draw (m : K[X]) (z : Axis r × Fin n → K) :
    R.Supported (R.draw s n m *ᵥ z) := by
  rw [draw_mulVec]
  exact supported_sum fun a => supported_parcel (R.back_col_mem _) _

lemma adapted_draw (m : K[X]) (z : Axis r × Fin n → K)
    (hn : 0 < n) (hs : Fintype.card r * m.natDegree + n ≤ s)
    (hz : ∀ a, g ∣ packed (fun i => z (a,i))) :
    R.Adapted g (R.draw s n m *ᵥ z) := by
  rw [draw_mulVec]
  apply adapted_sum
  intro a
  apply adapted_parcel (R.back_col_mem _)
  · exact dvd_mul_of_dvd_right (hz a) _
  refine natDegree_mul_le.trans_lt (lt_of_lt_of_le ?_ hs)
  rw [natDegree_pow]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ a.2.isLt.le)
    (packed_natDegree hn _)

lemma jet_draw_coord {m : K[X]} {α : K} (hm : m.IsRoot α)
    (hn : 0 < n) (hs : Fintype.card r * m.natDegree + n ≤ s)
    (z : Axis r × Fin n → K) (a : Axis r)
    (hz : ∀ b, depth b < depth a → ∀ i, z (b,i) = 0) :
    R.jet α (R.draw s n m *ᵥ z) a =
      eval α (derivative m) ^ depth a * eval α (packed (fun i => z (a,i))) := by
  rw [draw_mulVec, map_sum, Finset.sum_apply]
  have he (b : Axis r) (hb : depth a ≤ depth b) :
      R.jet α (spawn s n (m ^ depth b) (R.back.col b.1) (fun i => z (b,i))) a =
      (if depth a = depth b then
        eval α (derivative m) ^ depth b * eval α (packed (fun i => z (b,i))) else 0) *
          (if a.1 = b.1 then 1 else 0) := by
    change (R.q *ᵥ trow α (depth a) (spawn _ _ _ _ _)) a.1 = _
    rw [trow_spawn hm hb _ hn, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    · have h : (R.q *ᵥ R.back.col b.1) a.1 = (R.q * R.back) a.1 b.1 := rfl
      rw [h, q_back, Matrix.one_apply]
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ b.2.isLt.le) _).trans hs
  rw [Finset.sum_eq_single a]
  · rw [he a le_rfl, ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · intro b _ hne
    rcases lt_or_ge (depth b) (depth a) with h|h
    · rw [show (fun i => z (b,i)) = 0 from funext (hz b h), map_zero, map_zero]
      rfl
    rw [he b h]
    rcases h.eq_or_lt with he|hl
    · rw [ite_eq_right (show a.1 ≠ b.1 from fun e => hne (Prod.ext e.symm (Fin.ext he.symm))), mul_zero]
    · rw [ite_eq_right hl.ne, zero_mul]
  · simp

abbrev Paths (r : Type) [Fintype r] (k : ℕ) := Axis r → Fin k

/-- Candidate vectors interpolating on jets. -/
def Seeds (α : K) {k : ℕ} (z : Paths r k → T × Fin s → K) : Prop :=
  (∀ u, R.Supported (z u)) ∧
  ∀ a u v, (∀ b, depth b < depth a → u b = v b) →
    (R.jet α (z u) a = R.jet α (z v) a ↔ u a = v a)

def pathVec {k : ℕ} (y : Fin k → Fin n → K) (u : Paths r k) :
    Axis r × Fin n → K :=
  fun bi => y (u bi.1) bi.2

lemma seeds_draw {m : K[X]} {α : K} (hm : m.IsRoot α) (hd : eval α (derivative m) ≠ 0)
    (hn : 0 < n) (hs : Fintype.card r * m.natDegree + n ≤ s)
    {k : ℕ} (y : Fin k → Fin n → K)
    (hi : Function.Injective (fun j => eval α (packed (y j)))) :
    R.Seeds α (fun u => R.draw s n m *ᵥ pathVec y u) := by
  refine ⟨fun _ => R.supported_draw _ _, ?_⟩
  intro a u v huv
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ← mulVec_sub, jet_draw_coord R hm hn hs]
  · change _ * eval α (packed (y (u a) - y (v a))) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hd), map_sub, eval_sub, sub_eq_zero]
    exact hi.eq_iff
  · intro b hb i
    simp [pathVec, huv b hb]

lemma Seeds.smul {R : Frame T r K} {α : K} {k : ℕ} {z : Paths r k → T × Fin s → K}
    (h : R.Seeds α z) {c : K} (hc : c ≠ 0) :
    R.Seeds α (fun u => c • z u) := by
  refine ⟨fun u => (h.1 u).smul _, ?_⟩
  intro a u v huv
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_right_inj' hc]
  exact h.2 a u v huv

/-! ## Construction from a span -/

variable {R}

variable {u : Type} [Fintype u]

structure Span (R : Frame T r K) (i : Matrix T u K) (b : Matrix r u K) : Prop where
  space : i.mulVecLin.range = R.space
  quo : R.q * i = b

lemma Span.base {i : Matrix T u K} {b : Matrix r u K} (h : R.Span i b)
    (κ : K →+* L) : (R.base κ).Span (i.map κ) (b.map κ) where
  space :=
    le_antisymm ((range_map_le_iff _ R.pr κ).mpr h.space.le)
      ((range_map_le_iff R.pr _ κ).mpr h.space.ge)
  quo := by rw [base_q, ← Matrix.map_mul, h.quo]

lemma exists_frame {i : Matrix T u K} {b : Matrix r u K}
    (hi : Function.Injective i.mulVec) (hb : Function.Surjective b.mulVec)
    (c : Matrix r r K) :
    ∃ R : Frame T r K, R.c = c ∧ R.Span i b := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Matrix u T K, l * i = 1 := by
    obtain ⟨l,hl⟩ := (toLin' i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨LinearMap.toMatrix' l, by
      simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hl⟩
  obtain ⟨e, he⟩ : ∃ e : Matrix u r K, b * e = 1 := by
    obtain ⟨e,he⟩ := (toLin' b).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
    exact ⟨LinearMap.toMatrix' e, by
      simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' he⟩
  have hp : i * l * i = i := by rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  have hq : b * l * i = b := by rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  let R : Frame T r K :=
    ⟨i * l, b * l, i * e, c, by rw [← Matrix.mul_assoc, hp],
      by rw [← Matrix.mul_assoc, hp], by rw [← Matrix.mul_assoc, hq, he]⟩
  refine ⟨R, rfl, ?_, hq⟩
  change _ = (i * l).mulVecLin.range
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨i *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, hp]; rfl⟩
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

lemma Span.passes {i i' : Matrix T u K} {b b' : Matrix r u K}
    (h : R.Span i b) (h' : S.Span i' b')
    (D : Matrix u u K) (hi : P.val * i = i' * D) (hb : Q.val * b = b' * D)
    (hc : Q.val * R.c = S.c * Q.val) :
    R.Passes S P Q := by
  apply passes_of_mem_eval _ _ hc.symm
  · rw [← h.space, ← h'.space]
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hi, ← mulVec_mulVec]
    exact ⟨_,rfl⟩
  · rw [← h.space]
    rintro _ ⟨x,rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hi, h.quo]
    rw [← Matrix.mul_assoc, h'.quo, hb]

/-! ## Degree bounds in the frame -/

open Module.End in
lemma Passes.root (h : R.Passes R P Q)
    {α : K} (ha : Q.val.charpoly.IsRoot α) : P.val.charpoly.IsRoot α := by
  contrapose ha
  rw [← charpoly_toLin', ← hasEigenvalue_iff_isRoot_charpoly,
    hasEigenvalue_iff, eigenspace_def, not_ne_iff, LinearMap.ker_eq_bot] at ha ⊢
  let f := toLin' P.val - α • (1 : Module.End K (T → K))
  have hf : ∀ y ∈ R.space, f y ∈ R.space := fun y hy =>
    Submodule.sub_mem _ (h.mem hy) (Submodule.smul_mem _ α hy)
  have hs : Function.Surjective (f.restrict hf) :=
    LinearMap.injective_iff_surjective.mp
      fun _ _ e => Subtype.ext (ha (congrArg Subtype.val e))
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  obtain ⟨⟨y,hy⟩,hfy⟩ := hs ⟨_, R.back_mem v⟩
  have he : P.val *ᵥ y - α • y = R.back *ᵥ v := congrArg Subtype.val hfy
  refine ⟨R.q *ᵥ y, ?_⟩
  change Q.val *ᵥ R.q *ᵥ y - α • (R.q *ᵥ y) = _
  rw [← h.eval hy, ← mulVec_smul, ← mulVec_sub, he, mulVec_mulVec, q_back, one_mulVec]

lemma degree_root_power [IsAlgClosed K] [CharZero K] (P : Matrix T T K)
    (D : ℕ) (h : ∀ α, P.charpoly.IsRoot α →
      IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D)
    {f : ℕ} (hf : 0 < f) :
    ∀ α, (P ^ f).charpoly.IsRoot α →
      IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D ^ f := by
  induction f, hf using Nat.le_induction with
  | base => simpa
  | succ f hf ih =>
    intro α ha
    rw [pow_succ] at ha
    obtain ⟨x,y,hx,hy,rfl⟩ := root_mul_root ((Commute.refl P).pow_left _) ha
    obtain ⟨ix,dx⟩ := ih x hx
    obtain ⟨iy,dy⟩ := h y hy
    rw [pow_succ]
    exact ⟨ix.mul iy, (degree_mul ix iy).trans (Nat.mul_le_mul dx dy)⟩

/-- Bounding the degree of a root on a subquotient, with insertion
of a rational endomorphism. -/
lemma Passes.degree_root [IsAlgClosed K] [CharZero K]
    {B : Frame T r ℚ} {X : GL T K} {Y : GL r K}
    (hc : (B.base (algebraMap ℚ K)).Passes R X Y)
    {f : ℕ} (hf : 0 < f)
    (hp : R.Passes R (P ^ f) Q)
    {D : ℕ} (h : ∀ α, P.val.charpoly.IsRoot α →
      IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D)
    {α} (ha : (R.c * Q.val).charpoly.IsRoot α) :
    IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ Fintype.card r * D ^ f := by
  obtain ⟨x,y,hx,hy,rfl⟩ := root_mul_root hp.commute ha
  rw [← mul_one R.c, ← Units.mul_inv Y, ← mul_assoc, hc.inter, charpoly_mul_comm,
    ← mul_assoc, Units.inv_mul, one_mul, base_c] at hx
  have hy' := hp.root hy
  rw [Units.val_pow_eq_pow_val] at hy'
  obtain ⟨ix,dx⟩ := degree_root_matrix _ hx
  obtain ⟨iy,dy⟩ := degree_root_power _ D h hf _ hy'
  exact ⟨ix.mul iy, (degree_mul ix iy).trans (Nat.mul_le_mul dx dy)⟩

end Frame

end OAI.NumberTheory.Transcendence.MumfordTate.F
