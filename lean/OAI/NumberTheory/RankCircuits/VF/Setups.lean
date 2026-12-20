/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.SQ.Setup
public import OAI.NumberTheory.RankCircuits.Rectangle.Diff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open NSA Growth ScaleSeq Square Igneous

set_option synthInstance.maxSize 4096

private theorem diffJob [PlaceAPI] {E : EC.Env} (j : EC.Job E)
    (p : Nat.Primes) (ne : p ≠ E.ell) :
    diffLog j.K p ≤ Real.log p.val - Real.log ‖(E.C : Cp p)‖ := by
  apply (PlaceAPI.diffLog_le j.K p).trans
  have eu : ‖(E.ℓ : Cp p)‖ = 1 :=
    cp_norm_nat_unit.mpr fun h =>
      ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop E.ell.prop).mp h))
  have pos : (E.C : Cp p) ≠ 0 := by exact_mod_cast E.C_pos.ne'
  apply sub_le_sub_left
  apply Real.log_le_log (norm_pos_iff.mpr pos)
  obtain ⟨k,h⟩ := j.degree
  have eq := congrArg (fun d : ℕ => ‖(d : Cp p)‖) h
  push_cast at eq
  rw [norm_mul,norm_pow,eu,one_pow,mul_one,norm_mul] at eq
  rw [eq]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [cp_norm_nat]
  simpa using Padic.norm_int_le_one (p:=p.val) k

theorem diffStaff [PlaceAPI] (z : Archive) (p : HPrime) (ne : p ≠ z.main.q) :
    z.k.diff p ≼ 1 := by
  by_cases h : z.k.Ram p
  · let d := fun q : Nat.Primes => Real.log q.val - Real.log ‖(z.E.C : Cp q)‖
    have hp := z.staff.ram p h
    change p ≠ std z.E.ell at ne
    have b : z.k.diff p ≤ std (z.E.bad.sup' ⟨_,z.E.ell_bad⟩ d) := by
      standardize with hp ne
      exact le_trans (diffJob _ _ ne) (Finset.le_sup' d hp)
    trop
  · rw [z.k.diff_zero h]
    trop

theorem numStd (p : Nat.Primes) : HPrime.num (std p) ≼ 1 := by
  have : HPrime.num (std p) = std (p.val : ℝ) := by standardize; rfl
  trop

theorem neMainQ (z : Archive) (p : Nat.Primes) (h : p.val < 11) :
    std p ≠ z.main.q := by
  change std p ≠ std z.E.ell
  standardize
  exact ne_of_apply_ne Subtype.val (h.trans_le z.E.ell_large).ne

theorem sepStd (p q : Nat.Primes) (h : p.val ≠ q.val) : std p ≠ std q := by
  standardize; exact ne_of_apply_ne Subtype.val h

variable [PlaceAPI] (z : Archive)

/-- Common fixture on the main station. -/
def fixture : SQ.Fixture z.main where
  p₀ := std (⟨2,by decide⟩ : Nat.Primes)
  p₁ := std (⟨3,by decide⟩ : Nat.Primes)
  p₂ := std (⟨5,by decide⟩ : Nat.Primes)
  has₀ := Camp.main.standard_mem _
  ne₀ := neMainQ z _ (by decide)
  num₀ := numStd _
  has₁ := Camp.main.standard_mem _
  ne₁ := neMainQ z _ (by decide)
  num₁ := numStd _
  has₂ := Camp.main.standard_mem _
  ne₂ := neMainQ z _ (by decide)
  num₂ := numStd _
  ne₀₁ := sepStd _ _ (by decide)
  ne₀₂ := sepStd _ _ (by decide)
  ne₁₂ := sepStd _ _ (by decide)
  small := numStd _
  ram p h := by
    have hp := z.staff.ram p h
    have b : p.num ≤ std (z.E.C : ℝ) := by
      standardize with hp
      exact_mod_cast z.E.bad_le p hp
    trop
  diff := diffStaff z
  effective := z.effective

omit [PlaceAPI] in theorem logBound {x : Scale} (h : x.v ≤ Q 100000000) :
    0 ≤ hlog x.v ∧ hlog x.v ≤ hlog (Q 100000000) := by
  have h1 : 1 ≤ x.v := by trop
  standardize with h h1
  exact ⟨Real.log_nonneg h1,Real.log_le_log (one_pos.trans_le h1) h⟩

abbrev squareAt (n : ℕ) (h : n < 90000000) (h' : 200 ≤ n) : SQ.Setup z.main where
  toFixture := z.fixture
  g := QS n
  f := QS (n+1)
  W := QS (n+2)
  T := QS (n+3)
  J := QS (n+4)
  R := QS (n+5)
  Ω := QS (n+6)
  gaps := by
    refine ⟨by trop,?_,?_,?_,?_,?_,?_,?_⟩
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (show n+6 < 200000000 by omega)
  logR := by
    have h0 := QS_strictMono.monotone (Nat.zero_le n)
    have hr := QS_strictMono (show n+5 < 100000000 by omega)
    trop [logBound (x := QS (n+5)) (by trop)]
  logn := by
    have := QS_strictMono.monotone h'
    change (QS n).Mod (hlog (Q 1000000000))
    trop [logQ_large 1000000000]
  logdg := by trop [QS_strictMono.monotone h']
  cover p _ c :=
    (z.main_primes p).mpr (by trop [QS_strictMono (show n+5 < 100000000 by omega)])

abbrev torque := z.squareAt 500000 (by decide) (by decide)
abbrev vb := z.squareAt 900000 (by decide) (by decide)
abbrev vf := z.squareAt 40000000 (by decide) (by decide)

example : z.torque.Ω < z.vb.g := by trop

end OAI.NumberTheory.RankCircuits.Archive
