module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMoves
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactNormalize

/-!
# Restriction of a ready ribbon
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


lemma move_mem {K V W I : Type*} [Semiring K]
    [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    {x : I → V} (hx : Submodule.span K (Set.range x) = ⊤) (f : V →ₗ[K] W)
    {p : Submodule K W} (h : ∀ i, f (x i) ∈ p)
    (v : V) : f v ∈ p := by
  have t : Submodule.span K (Set.range x) ≤ p.comap f :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  exact t (show v ∈ _ by rw [hx]; trivial)

variable {B : L.Base} {n m F I : Type} [DecidableEq F]

section
variable (F) {S : Type*} [CommRing S]

def lower (d : Matrix n m S) : Matrix (F ⊕ n) (F ⊕ m) S :=
  fromBlocks 1 0 0 d

lemma lower_map (d : Matrix n m S) {T : Type*} [CommRing T] (f : S →+* T) :
    (lower F d).map f = lower F (d.map f) := by
  rw [lower,fromBlocks_map,cast_one,cast_zero,cast_zero,lower]

variable [Fintype F]

lemma lower_fst [Fintype n] (d : Matrix n m S) :
    matFst F n S * lower F d = matFst F m S := by
  rw [lower, msq_matFst, Matrix.one_mul]

lemma lower_inl [Fintype m] (d : Matrix n m S) :
    lower F d * matInl F m S = matInl F n S := by
  rw [lower, ← msq_matInl, Matrix.mul_one]

lemma lower_left [Fintype n] [DecidableEq m] {d : Matrix n m S} {e : Matrix m n S}
    (h : e * d = 1) : lower F e * lower F d = 1 := by
  simp [lower, fromBlocks_multiply, h, fromBlocks_one]

lemma lower_snd [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (d : Matrix n m S) :
    matSnd F n S * lower F d = d * matSnd F m S := msq_matSnd ..

end

variable [Fintype F] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {Z : Subbasis m n} {b d : Matrix n m ℚ} {G : GL n ℚ} {Ω : GL n ℂ} {Φ : GL m ℂ}

lemma Subbasis.Fits.inj (z : Z.Fits b G) :
    Function.Injective (b.map qc).mulVec := by
  refine (minj_mul_iff_left (mbij_gl (GeneralLinearGroup.map qc Z.basis))).mp ?_
  change Function.Injective (b.map qc * Z.basis.val.map qc).mulVec
  rw [← Matrix.map_mul, z.2, Matrix.map_mul, icast]
  exact minj_mul (minj_gl (GeneralLinearGroup.map qc G)) (minj_of_leftInverse (cast_left z.1 ic))

lemma Subbasis.Fits.posed (z : Z.Fits b G)
    (h : Ω.val * b.map qc = d.map qc * Φ.val) :
    (posed Ω G).val * Z.push.map ic = d.map qc * (posed Φ Z.basis).val := by
  change Ω.val * G.val.map qc * _ = _ * (Φ.val * Z.basis.val.map qc)
  rw [Matrix.mul_assoc, ← icast Z.push iq qc, ← Matrix.map_mul, ← z.2, Matrix.map_mul,
    ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma Subbasis.Fits.left (z : Z.Fits b G)
    (h : Ω.val * b.map qc = d.map qc * Φ.val) :
    ∃ e, e * d = (1 : Matrix m m ℚ) := by
  have l : Function.Injective (d.map qc).mulVec :=
    (minj_mul_iff_left (mbij_gl Φ)).mp (by rw [← h]; exact minj_mul (minj_gl Ω) z.inj)
  refine minj_iff_leftInverse.mp fun x y eq => ?_
  have e : qc ∘ x = qc ∘ y := l (by rw [← cast_mulVec, ← cast_mulVec, eq])
  exact funext fun i => (qc).injective (congr_fun e i)

lemma restrict_period {P : GL (F ⊕ n) ℂ} {a d : Matrix n m ℂ} {l : Matrix m n ℂ}
    (hl : l * a = 1)
    (eq : matSnd F n ℂ * P.val = Ω.val * matSnd F n ℂ)
    (ha : Ω.val * a = d * Φ.val) :
    ∃ X : GL (F ⊕ m) ℂ,
      P.val * lower F a = lower F d * X.val ∧
      matSnd F m ℂ * X.val = Φ.val * matSnd F m ℂ := by
  let Y := fromRows (matFst F n ℂ * (P.val * lower F a)) (Φ.val * matSnd F m ℂ)
  have e : P.val * lower F a = lower F d * Y := by
    refine mat_rows_ext ?_ ?_
    · rw [← Matrix.mul_assoc _ _ Y, lower_fst, matFst_mul_rows]
    · rw [← Matrix.mul_assoc _ _ Y, lower_snd, Matrix.mul_assoc, matSnd_mul_rows,
        ← Matrix.mul_assoc, eq, Matrix.mul_assoc, lower_snd, ← Matrix.mul_assoc,
        ha, Matrix.mul_assoc]
  have u : IsUnit Y := Matrix.mulVec_injective_iff_isUnit.mp
    (minj_of_mul (A := lower F d) (by
      rw [← e]
      exact minj_mul (minj_gl _) (minj_of_leftInverse (lower_left F hl))))
  exact ⟨u.unit,e,matSnd_mul_rows ..⟩

namespace Ribbon

variable {R : Ribbon B n F I} {S : Ribbon B m F I}

lemma read_limit (h : S.toFront = R.toFront.limitQuotient Z) (i) :
    S.read i = R.read i ᵥ* lower F Z.push := by rw [h]; rfl

lemma pad_limit (h : S.toFront = R.toFront.limitQuotient Z) (i) :
    R.pad i = (lower F Z.push).map ic *ᵥ S.pad i := by
  rw [Front.pad_eq, Front.pad_eq, mulVec_mulVec, lower_map, lower_inl, h]
  rfl

lemma spans_limit (r : R.Shape Ω) (t : S.E.Travels)
    (l : Z.left * Z.push = 1)
    (h : S.toFront = R.toFront.limitQuotient Z)
    (s : Sync S.E R.E (lower F Z.push) (lower F d)) :
    S.Spans where
  ne i := by
    rw [← vecMul_inl, read_limit h, vecMul_vecMul, lower_inl, vecMul_inl]
    exact r.spans.ne i
  readers := by
    apply top_unique
    intro v _
    let w := v ᵥ* (lower F Z.left).map iq
    have e : v = w ᵥ* (lower F Z.push).map iq := by
      dsimp only [w]
      rw [vecMul_vecMul, cast_left (lower_left F l), vecMul_one]
    rw [e]
    refine move_mem r.spans.readers ((lower F Z.push).map iq).vecMulLinear ?_ w
    exact fun ⟨i,p⟩ => Submodule.subset_span ⟨(i,p), s.readMove (read_limit h i) t r.travels p⟩
  writers := by
    have e : R.writeMove = S.writeMove := by
      refine funext fun ⟨i,p⟩ => ?_
      rw [s.writeMove (c := 1) (pad_limit h i) t r.travels
        (by rw [lower_map, lower_fst, Matrix.one_mul]), one_mulVec]
    rw [← e]
    exact r.spans.writers

lemma Ready.restrict [Fintype I] (r : R.Ready Ω) (z : Z.Fits b R.basis)
    (h : Ω.val * b.map qc = d.map qc * Φ.val) :
    ∃ S : Ribbon B m F I, S.Ready Φ ∧
      S.toFront = R.toFront.limitQuotient Z ∧
      S.N.toBlocks₁₁ = R.N.toBlocks₁₁ ∧
      Sync S.E R.E (lower F Z.push) (lower F d) := by
  choose P u q using fun x =>
    restrict_period (cast_left z.1 ic) (r.snd x) (z.posed h)
  obtain ⟨e,he⟩ := z.left h
  have bz := lower_left F z.1
  have dz := lower_left F he
  let S : Ribbon B m F I := ⟨R.toFront.limitQuotient Z, P,
      (lower F e).map cp * R.N * (lower F d).map cp⟩
  have s : Sync S.E R.E (lower F Z.push) (lower F d) := by
    intro x
    rw [lower_map,lower_map]
    exact u x
  have a : S.toFront = R.toFront.limitQuotient Z := rfl
  have t := s.travels r.travels bz (fun _ => rfl)
  have runs : S.E.Runs (finiteConn B S.N) := s.runs r.runs dz rfl
  refine ⟨S,⟨⟨t, runs, quotient_iff.mpr q, spans_limit r.toShape t z.1 a s, ?_, ?_⟩,
    s.nil runs r.runs dz r.nil, ?_⟩, a, ?_, s⟩
  · intro i
    obtain ⟨_, f⟩ := r.reader i
    exact ⟨_, (f.vecMul (lower F d)).congr fun _ => (s.reader (read_limit a i) _).symm⟩
  · intro i
    obtain ⟨_, f⟩ := r.writer i
    refine ⟨_, (f.mulVec (lower F e)).congr fun x => ?_⟩
    rw [s.writer (pad_limit a i), mulVec_mulVec, cast_left dz, one_mulVec]
  · exact Hosted.pre r.hosts (sync_iff.mp s)
      ⟨⟨_,_⟩, bz, cast_left dz _⟩ (read_limit a)
  · dsimp only [S]
    rw [← block_leading, lower_map, lower_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      lower_fst, Matrix.mul_assoc, lower_inl, block_leading]

lemma lower_connects (s : Sync S.E R.E (lower F Z.push) (lower F d)) :
    (includeBoth B F Z d).Connects S.E R.E := by
  apply sync_iff.mp at s
  rw [lower_map] at s
  exact s

lemma lower_kernel (s : Sync S.E R.E (lower F Z.push) (lower F d))
    {H K : Journey B F} (t : H.Travels) (u : K.Travels)
    (j : (first B F m).Connects H S.E)
    (k : (first B F n).Connects K R.E) : H = K := by
  refine Journey.eq_of_P t u (funext fun x =>
    Units.ext (mat_cancel_left (minj_matInl (m := n)) ?_))
  rw [← first_iff.mp k, ← lower_inl F (d.map qc), Matrix.mul_assoc,
    ← first_iff.mp j, ← Matrix.mul_assoc, ← lower_map, ← s, lower_map,
    Matrix.mul_assoc, lower_inl, lower_map, lower_inl]

end Ribbon

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
