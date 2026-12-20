module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Kernel
public import OAI.NumberTheory.RankCircuits.XL.Cross.Readout
public import OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

/-- Standard edge in standard position at k. -/
def edge (k : KA) : Chord := ⟨ig k, o₀, ∞⟩

theorem edge_shift (k l : KA) :
    (edge k).shift (ig l) = edge (k * l) := by simp [edge, Chord.shift]

/-- Localized columns indexed by chords and linear in coefficients;
both dependences are compatible with level, and satisfy trace identities. -/
structure Columns (p : Primes) (t : Primes → ℤ_[p]) where
  /-- At level U associate a column to each chord and coefficient. -/
  put {U : Level} (hu : TameLevel p U) (Y : Chord) : Divs p →ₗ[ℤ_[p]] SymH p t

  chain {U} (hu : TameLevel p U) (b : Divs p) (g : GA) (x y z : P) :
    put hu ⟨g,x,y⟩ b + put hu ⟨g,y,z⟩ b = put hu ⟨g,x,z⟩ b
  move {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) (γ : QG) :
    put hu (Y.move γ) b = put hu Y b

  fixed {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) :
    Fixed U (put hu Y b)
  normal {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) {a : GA} (ha : a ∈ gray p)
      (norm : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    a • put hu Y b = put hu (Y.shift a⁻¹) b

  trace_left {U V} (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
      {ι : Type} [Fintype ι] {a : ι → GA} (r : Reps U.ga V.ga a)
      (Y : Chord) (b : Divs p) :
    ∑ i, a i • put hv Y b = put hu Y b

  trace_right {U V} (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
      {ι : Type} [Fintype ι] {a : ι → GA} (r : Reps U.ga V.ga a)
      (Y : Chord) (b : Divs p) :
    ∑ i, put hv (Y.shift (a i)) b = put hu Y b

  /-- Reconstruction at U from jumps on compact representatives. -/
  expansion {U} (hu : TameLevel p U)
      {ι : Type} [Fintype ι] {k : ι → KA} (r : Reps Set.univ U.ka k)
      {s : SymH p t} (hs : Fixed U s) :
    ∑ i, put hu (edge (k i)) (jumpN p (k i) s) = s

variable {p : Primes} {t : Primes → ℤ_[p]} {U : Level}

theorem tame_gray (hu : TameLevel p U) : U.ga ≤ gray p :=
  (Level.ga_mono hu.neat).trans (neat_gray p)

theorem Columns.shift (C : Columns p t) (hu : TameLevel p U)
    (Y : Chord) (b : Divs p) {a : GA} (ha : a ∈ U.ga) :
    C.put hu (Y.shift a) b = C.put hu Y b := by
  have h := U.ga.inv_mem ha
  simpa only [inv_inv, (C.fixed hu Y b).eq h] using
    (C.normal hu Y b (tame_gray hu h) (Subgroup.le_normalizer h)).symm

theorem compact_reps (hu : U.Good) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → KA), Reps Set.univ U.ka k :=
  exists_reps isCompact_univ hu.isOpen_ka

/-! ## Reconstruction on red chords with the bare kernel -/

private theorem jump_congr (hu : TameLevel p U) {s : SymH p t} (hs : Fixed U s)
    {k l : KA} (e : k⁻¹ * l ∈ U.ka) :
    jumpN p k s = jumpN p l s := by
  have g : ig (k⁻¹ * l) ∈ U.ga := ⟨_,e,rfl⟩
  simpa only [hs.eq g, mul_inv_cancel_left] using (jumpN_shift p k (tame_gray hu g) s).symm

theorem reconstruct_red (hp : 3 ≤ p.val) (hu : TameLevel p U)
    {ι : Type} [Fintype ι] {k : ι → KA} (r : Reps Set.univ U.ka k)
    {s : SymH p t} (hs : Fixed U s)
    (X : Chord) (hr : X.inside ({∞} : Set (Hue p))) :
    ∑ i, kernel U X (edge (k i)) • jumpN p (k i) s = s.val X.g X.x X.y := by
  obtain ⟨δ,l,x,y,rfl⟩ := X.reduce
  rw [Chord.inside_move] at hr
  simp only [kernel_move_left]
  simp only [Chord.move, Symb.eqv]
  have h := Totals.sum fun i =>
    (totals_sg U l (k i) x y o₀ ∞).map (LinearMap.toSpanSingleton ℤ _ (jumpN p (k i) s))
  simp only [LinearMap.toSpanSingleton_apply] at h
  refine h.match_of (jumpN_expansion p hp s l hr.1 hr.2) ?_
  intro γ
  obtain ⟨i,hi⟩ := r.cover (sgK γ * l) trivial
  rw [Fintype.sum_eq_single i, tick_of hi, one_mul, jump_congr hu hs hi]
  intro j ne
  have hj : (k j)⁻¹ * (sgK γ * l) ∉ U.ka := fun hj => ne (r.unique j i <|
    QuotientGroup.eq.mp ((QuotientGroup.eq.mpr hj).trans (QuotientGroup.eq.mpr hi).symm))
  simp [hj]

end OAI.NumberTheory.RankCircuits.XL.Cross
