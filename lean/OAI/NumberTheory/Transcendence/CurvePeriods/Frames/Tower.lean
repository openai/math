module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.FlagEstimate
public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Boundary

/-!
# An abstract tower of systems for frame transfer

The first step in our approach is not an *a priori* selection of
high-weight equations for the frames. Instead, short hulls at all
stages of a tower collectively determine an ideal. It vanishes at a
chosen rational point ('center') by the putative short vectors and
convergence. A component through that point supplies a sufficiently
large triangular test space; see `boundary_data` and `flag_estimate`.
This leads to a contradiction.

Here we formulate the specification of the tower that the frame
construction will build.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open MvPolynomial Submodule

variable {K : Type} [Field K] [NumberField K]
  {S : Marks K} {d : Type}

/-- Information needed on the tower attached to a system. Each level is
a convergent system. It's marked by moments indexed by polynomials.
Only degrees ≤ D (or slightly higher) are meaningful; the moment map
is extended to all polynomials for convenience.

Killing some moments (of multiples of a given polynomial, by bounded
degree equations vanishing at center) permits another moment (at the
given polynomial itself) to function like evaluation against the
original tests: this moment becomes a filtered morphism. -/
structure Tower (σ : Type) (B : TestSystem S d) where
  center : σ → K
  b : ℕ
  shape : ℕ → Type
  [ft : ∀ D, Fintype (shape D)]
  m : S → ℝ
  stage (D : ℕ) : TestSystem S (shape D)
  low (D) (v) (j) : m v ≤ ((stage D).test v).wt j
  cvg (D) : (stage D).Converges
  moment (D) : (MvPolynomial σ K) →ₗ[K] (shape D → K) →ₗ[K] d → K
  lift (D) : (d → K) →ₗ[K] (shape D → K)
  pulls (D) : B.Pulls (stage D) (lift D)
  at_lift (D) (p) (x) (deg : p.totalDegree ≤ D) :
    moment D p (lift D x) = eval center p • x
  transition (D D') (r : MvPolynomial σ K) (deg : D + r.totalDegree ≤ D') :
    ∃ f, (stage D').Pulls (stage D) f ∧
      ∀ p : MvPolynomial σ K, p.totalDegree ≤ D →
        ∀ x, moment D' (p * r) x = moment D p (f x)
  filtered (D) (H : Submodule K (shape D → K)) (p : MvPolynomial σ K) :
    p.totalDegree ≤ D →
    (∀ q : MvPolynomial σ K, q.totalDegree ≤ b → eval center q = 0 →
      ∀ x ∈ H, moment D (p * q) x = 0) →
    ∀ v, (((stage D).test v).restrict H).Pulls (B.test v) (moment D p ∘ₗ H.subtype)

attribute [instance] Tower.ft

variable {σ : Type} {B : TestSystem S d}

namespace Tower

/-- The part played by convergence plus short points. -/
structure Hulls (T : Tower σ B) (s : ℝ) where
  U (D) : Submodule K (T.shape D → K)
  largest (D) : IsLargest (T.stage D).cost s (U D)
  natural {D D' f} :
    (T.stage D').Pulls (T.stage D) f → ∀ x ∈ U D', f x ∈ U D
  central (D) : ∃ y, y ≠ 0 ∧ T.lift D y ∈ U D

namespace Hulls
variable {T : Tower σ B} {s : ℝ} (H : T.Hulls s)

/-- Degree-D relations. -/
def rel (D : ℕ) : Submodule K (MvPolynomial σ K) :=
  piece σ K D ⊓ blind (T.moment D) (H.U D)

lemma rel_mul {D D' : ℕ} {p : MvPolynomial σ K}
    (h : p ∈ H.rel D) (r : MvPolynomial σ K)
    (deg : D + r.totalDegree ≤ D') :
    p * r ∈ H.rel D' := by
  have hp := mem_piece.mp h.1
  refine ⟨mem_piece.mpr ((totalDegree_mul p r).trans
    ((Nat.add_le_add_right hp _).trans deg)), (mem_blind _).mpr ?_⟩
  obtain ⟨f,hf,he⟩ := T.transition D D' r deg
  intro x hx
  rw [he p hp]
  exact (mem_blind _).mp h.2 _ (H.natural hf x hx)

lemma rel_mono : Monotone H.rel := by
  intro D D' le p h
  simpa using H.rel_mul (D' := D') h 1 (by simpa)

/-- All relations; an ideal vanishing at center. -/
def ideal : Ideal (MvPolynomial σ K) where
  __ := (iSup H.rel).toAddSubmonoid
  smul_mem' r p hp := by
    obtain ⟨D,h⟩ := (mem_iSup_of_directed H.rel H.rel_mono.directed_le).mp hp
    rw [smul_eq_mul, mul_comm]
    exact le_iSup H.rel _ (H.rel_mul h r le_rfl)

lemma mem_ideal {p} : p ∈ H.ideal ↔ ∃ D, p ∈ H.rel D :=
  mem_iSup_of_directed H.rel H.rel_mono.directed_le

lemma vanishes : H.ideal ≤ RingHom.ker (eval T.center) := by
  intro p hp
  obtain ⟨D,h⟩ := H.mem_ideal.mp hp
  obtain ⟨y,y0,hy⟩ := H.central D
  have hx := (mem_blind _).mp h.2 _ hy
  rw [T.at_lift D p y (mem_piece.mp h.1)] at hx
  exact (smul_eq_zero.mp hx).resolve_right y0

variable [Finite σ]

lemma stable (N : ℕ) :
    ∃ D ≥ N, ∀ p : MvPolynomial σ K, p.totalDegree ≤ N →
      (p ∈ H.ideal ↔ p ∈ blind (T.moment D) (H.U D)) := by
  have h : (piece σ K N ⊓ iSup H.rel).FG :=
    Module.Finite.iff_fg.mp (finiteDimensional_of_le inf_le_left)
  rw [fg_iff_compact, isCompactElement_iff_le_of_directed_sSup_le] at h
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := h _ (Set.range_nonempty H.rel)
    H.rel_mono.directed_le.directedOn_range inf_le_right
  refine ⟨max n N, le_max_right .., fun p hp =>
    ⟨fun h => (H.rel_mono (le_max_left n N) (hn ⟨mem_piece.mpr hp, h⟩)).2,
     fun h => H.mem_ideal.mpr ⟨_, mem_piece.mpr (hp.trans (le_max_right ..)), h⟩⟩⟩

open Module

include H in
/-- The abstract contradiction in a frame tower. -/
theorem contradiction [Fintype d] {a : ℝ} (hsa : s < a)
    (semi : ∀ L : Submodule K (d → K), a * finrank K L ≤ B.cost L) :
    False := by
  obtain ⟨t,n,F,N,anti,start,last,mul,small⟩ :=
    boundary_data T.b T.center H.ideal H.vanishes
      (mul_nonneg (loss_nonneg d a T.m) (Nat.cast_nonneg (Fintype.card d)))
      (sub_pos.mpr hsa)
  let W := piece σ K n
  let V := piece σ K (n + T.b)
  have wv : W ≤ V := piece_mono (Nat.le_add_right ..)
  obtain ⟨D,leD,stable⟩ := H.stable (n + T.b + t.totalDegree)
  let E := T.moment D ∘ₗ LinearMap.mulRight K t
  have shift {p} (h : p ∈ V) : (p * t).totalDegree ≤ n + T.b + t.totalDegree :=
    (totalDegree_mul p t).trans (Nat.add_le_add_right (mem_piece.mp h) _)
  have eq : V ⊓ (colon H.ideal {t}).restrictScalars K =
      V ⊓ blind E (H.U D) := by
    ext p
    exact and_congr_right fun hp =>
      mem_colon_singleton.trans (stable _ (shift hp))
  rw [eq] at last small
  apply small.not_ge
  apply flag_estimate (T.stage D) B hsa.le (H.largest D) semi
    (T.low D) E V W wv F anti start last
  intro i p hp hpw L blind'
  apply T.filtered D L (p * t) ((shift (wv hpw)).trans leD)
  intro q deg van
  rw [mul_right_comm]
  exact (mem_blind E).mp (blind' (mul i p hp hpw q (mem_piece.mpr deg) van))

end Hulls
end Tower
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
