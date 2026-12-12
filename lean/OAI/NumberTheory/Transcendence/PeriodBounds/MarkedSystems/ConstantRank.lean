module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Shared.Matrix.RankMinor

/-!
# Constant rank

Clarity for compatible maps; applies at all fibers over the model.
Adapts the splitting argument in IteratedPeriods (owners argument) for algebraic splitting.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups MatrixApprox
open GeometricPeriods (Tin)

public section

variable [Tin] {H : Hall}

lemma Hall.eval_ext {a b : H.A} (h : ∀ s, H.eval s a = H.eval s b) : a = b :=
  Tin.see_ext H none h

lemma Hall.eval_span {S : Set H.A}
    (h : ∀ s, ∃ a ∈ S, H.eval s a ≠ 0) : Ideal.span S = ⊤ :=
  Tin.see_span H none S h

lemma Hall.eval_matrix_ext {m n : Type} {A B : Matrix m n H.A}
    (h : ∀ s, A.map (H.eval s) = B.map (H.eval s)) : A = B :=
  Tin.matrix_ext none h

end

namespace Polish

variable [Tin] {H : Hall} {m n : Type} [Fintype m] [Fintype n]

lemma detects (I : Ideal H.A) (h : I ≠ ⊤) : ∃ s, I ≤ RingHom.ker (H.eval s) := by
  contrapose! h
  have : Ideal.span (I : Set H.A) = ⊤ := Hall.eval_span fun s => by
    exact Set.not_subset.mp (h s)
  rwa [Ideal.span_eq] at this

public theorem rank {d : Matrix m n H.A} {k : ℕ}
    (rk : ∀ s, (d.map (H.eval s)).rank = k) {L : Type} [Field L] (φ : H.A →+* L) :
    (d.map φ).rank = k := by
  apply le_antisymm
  · obtain ⟨f,g,nz⟩ := (le_rank_iff_minor (d.map φ) _).mp le_rfl
    have : ∃ s, H.eval s (d.submatrix f g).det ≠ 0 := by
      by_contra! h
      have z : (d.submatrix f g).det = 0 :=
        Hall.eval_ext (fun s => (h s).trans (map_zero _).symm)
      exact nz ((φ.map_det (d.submatrix f g)).symm.trans (by rw [z,map_zero]))
    obtain ⟨s,ns⟩ := this
    rw [RingHom.map_det] at ns
    exact ((le_rank_iff_minor (d.map (H.eval s)) _).mpr ⟨f,g,ns⟩).trans (rk s).le
  · obtain ⟨s,t⟩ := detects (RingHom.ker φ) (RingHom.ker_ne_top φ)
    exact (rk s).symm.le.trans (d.rank_map_le_of_ker_le _ _ t)

-- Adapting G/SilkProof
def owners (d : Matrix m n H.A) : Ideal H.A where
  carrier := {a | ∃ b : Matrix n m H.A, d * b * d = a • d}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a a' ⟨b,h⟩ ⟨b',h'⟩
    exact ⟨b + b', by rw [Matrix.mul_add, Matrix.add_mul, h, h', add_smul]⟩
  smul_mem' := by
    rintro r a ⟨b,h⟩
    exact ⟨r • b, by rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_assoc]⟩

lemma minor (d : Matrix m n H.A) (k : ℕ)
    (hr : ∀ s, (d.map (H.eval s)).rank = k)
    (f : Fin k → m) (g : Fin k → n) :
    (d.submatrix f g).det ∈ owners d := by
  rcases eq_or_ne (d.submatrix f g).det 0 with z | nz
  · rw [z]; exact Ideal.zero_mem _
  refine ⟨basisMap _ g * ((d.submatrix f g).adjugate * (basisMap _ f)ᵀ), ?_⟩
  rw [← Matrix.mul_assoc, mul_basisMap, Matrix.mul_assoc, Matrix.mul_assoc,
    basisMap_transpose_mul, ← Matrix.mul_assoc]
  let φ := algebraMap H.A (FractionRing H.A)
  have i : Function.Injective φ := IsFractionRing.injective ..
  let e := (d.map φ).submatrix f g
  have det : φ (d.submatrix f g).det = e.det := φ.map_det _
  have nz' : e.det ≠ 0 := by rwa [← det, ne_eq, map_eq_zero_iff φ i]
  have adj : ((d.submatrix f g).adjugate).map φ = e.det • e⁻¹ := by
    refine (φ.map_adjugate _).trans ?_
    change e.adjugate = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ nz', one_smul]
  apply Matrix.map_injective i
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, adj, Matrix.mul_smul, Matrix.smul_mul]
  change _ • ((d.map φ).submatrix id g * _ * (d.map φ).submatrix f id) = _
  have rk := (rank hr φ).le
  rw [skeleton (rk.trans (Fintype.card_fin k).ge) nz', ← det]
  ext
  exact (map_mul φ _ _).symm

public theorem split {d : Matrix m n H.A} {k : ℕ}
    (rk : ∀ s, (d.map (H.eval s)).rank = k) :
    ∃ b : Matrix n m H.A, d * b * d = d := by
  suffices owners d = ⊤ by
    obtain ⟨b,h⟩ := (show (1 : H.A) ∈ owners d by rw [this]; trivial)
    exact ⟨b,h.trans (one_smul ..)⟩
  by_contra h
  obtain ⟨s,t⟩ := detects _ h
  obtain ⟨f,g,nz⟩ := (le_rank_iff_minor ..).mp (rk s).ge
  exact nz (((H.eval s).map_det _).symm.trans (t (minor d _ rk f g)))

end Polish

namespace Polish

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Panel p H n} {Y : Panel p H m} (f : X.Map Y)

lemma rk (X : Panel p H n) (Y : Panel p H m)
    (B : Matrix m n ℚ) (D : Matrix m n H.A)
    (h : ∀ s, (Y.P s).val * D.map (H.eval s) =
      B.map (algebraMap ℚ ℂ) * (X.P s).val)
    (s) : (D.map (H.eval s)).rank = B.rank := by
  have i := (isUnit_iff_isUnit_det _).mp (X.P s).isUnit
  have j := (isUnit_iff_isUnit_det _).mp (Y.P s).isUnit
  rw [← rank_mul_eq_right_of_isUnit_det _ _ j, h, rank_mul_eq_left_of_isUnit_det _ _ i,
    rank_map]

variable [Tin] {L : Type} [Field L]

lemma rank_dR (x : H.A →+* L) : (f.dR.map x).rank = f.β.rank :=
  rank (rk X Y _ _ f.comm) x

lemma inj (x : H.A →+* L) :
    f.Mono ↔ Function.Injective (f.dR.map x).mulVec := by
  rw [HodgeSystem.Map.Mono, injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_dR]

lemma surj (x : H.A →+* L) :
    f.Epi ↔ Function.Surjective (f.dR.map x).mulVec := by
  rw [HodgeSystem.Map.Epi, surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_dR]

lemma splits : ∃ G : Matrix n m H.A, f.dR * G * f.dR = f.dR :=
  split (rk X Y _ _ f.comm)

lemma ext_beta (g : X.Map Y) (h : f.β = g.β) : f = g := by
  refine Panel.Map.ext h (Hall.eval_matrix_ext fun s => ?_)
  apply mat_cancel_left (minj_gl (Y.P s))
  rw [f.comm,g.comm,h]

omit [Tin] in
lemma minus {R S : Type} [CommRing R] [CommRing S]
    {i j : Type} (A B : Matrix i j R) (x : R →+* S) :
    (A - B).map x = A.map x - B.map x :=
  Matrix.ext fun _ _ => map_sub x _ _

lemma facts : f.RankFacts where
  rank := rank_dR f
  inj := inj f
  surj := surj f
  splits := splits f
  ext := ext_beta f
  left h := by
    obtain ⟨G,e⟩ := splits f
    rw [Matrix.mul_assoc] at e
    refine ⟨G,Hall.eval_matrix_ext fun s => ?_⟩
    apply mat_cancel_left ((inj f (H.eval s)).mp h)
    rw [← Matrix.map_mul,← Matrix.map_mul,e,Matrix.mul_one]
  right h := by
    obtain ⟨G,e⟩ := splits f
    refine ⟨G,Hall.eval_matrix_ext fun s => ?_⟩
    apply mat_cancel_right ((surj f (H.eval s)).mp h)
    rw [← Matrix.map_mul,← Matrix.map_mul,e,Matrix.one_mul]
  ext_dR x g h := by
    have k := rank (rk X Y (f.β - g.β) (f.dR - g.dR) (fun s => by
      rw [minus, minus, Matrix.mul_sub, f.comm, g.comm, Matrix.sub_mul])) x
    rw [minus,h,sub_self,rank_zero] at k
    refine ext_beta f g (sub_eq_zero.mp (LowRank.eq_zero ?_))
    simp [LowRank,← k]

end Polish

public theorem Clarity.of_prerequisites [Tin] : Clarity where
  facts f := Polish.facts f

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
