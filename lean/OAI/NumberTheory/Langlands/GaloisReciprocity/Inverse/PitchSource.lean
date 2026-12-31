module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HeightPack
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchMatrix

/-!
# From height to pitch arithmetic

Wrapper producing a PitchKit whose residues are the reductions
of the actual unscaled arithmetic power traces, with the same
good primes independent of the precision k. Uses PitchMatrix
(adapting Cayley-Hamilton in the physical rows recurrence) for coefficients and their bounds.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

variable {K : Type} [Group K] [TopologicalSpace K] {τ : URep K}
    {d : ℕ} {good : Nat.Primes → Prop} {h : Nat.Primes → K}

@[expose] public section

def powered (τ : URep K) (s : ℕ) (p : Nat.Primes) (g : K) (l : ℤ) :=
  ((p.val : ℂ)^s)^l • τ.ρ (g ^ l)

/-- Arithmetic kit source with residue certificate from a height pack. -/
structure PitchSource (H : HeightPack τ d good h) [NumberField H.E]
    (g : Nat.Primes → Prop) (v : FinPlace H.E) (k : ℕ) where
  kit : PitchKit τ.dim g v k
  le_s : d ≤ kit.s
  contraction {p} (hp : g p) (l : ℤ) :
    (powered τ kit.s p (h p) l).trace = algebraMap ℝ ℂ (kit.C p l : H.E)
  recurrence {p} (hp : g p) (l : ℤ) (i : Fin τ.dim) :
    powered τ kit.s p (h p) (l+i.val) =
      ∑ j, algebraMap ℝ ℂ ((kit.B p ^ l).val i j : H.E) • powered τ kit.s p (h p) j.val
  reduce {p} (hp : g p) (l : ℤ) :
    ∃ x : PitchLocal v, (x : H.E) = H.t p l ∧ reduction v k x = kit.c p l

end

private lemma lifts_powers {R S : Type*} [Monoid R] [Monoid S] (f : R →* S)
    (hf : Function.Injective f) (y : Sˣ) (hy : ∀ k : ℤ, (y^k).val ∈ Set.range f) :
    ∃ x : Rˣ, ∀ k : ℤ, f (x^k).val = (y^k).val := by
  obtain ⟨r,hr⟩ : y.val ∈ Set.range f := by simpa using hy 1
  obtain ⟨s,hs⟩ : (y⁻¹).val ∈ Set.range f := by simpa using hy (-1)
  let x : Rˣ := ⟨r,s,hf (by simp [hr,hs]),hf (by simp [hr,hs])⟩
  have hx : Units.map f x = y := Units.ext hr
  exact ⟨x, fun k => congrArg Units.val (show Units.map f (x^k) = _ by rw [map_zpow,hx])⟩

variable (H : HeightPack τ d good h)


private lemma trace_map {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
    (f : R →+* S) (M : Matrix I I R) :
    (f.mapMatrix M).trace = f M.trace := by simp [Matrix.trace]

private def incl : H.E →+* ℂ := (algebraMap ℝ ℂ).comp (algebraMap H.E ℝ)

private lemma coeff {p} (hp : good p) (j : Fin τ.dim) :
    ∃ x, ((p.val : ℂ)^d • τ.ρ (h p)).charpoly.coeff j = incl H x ∧ PitchSize p 0 ⌈H.B⌉₊ x := by
  refine ⟨(H.poly p).coeff j, ?_, ?_, ?_⟩
  · rw [H.charpoly hp, Polynomial.coeff_map]; rfl
  · rw [pow_zero,one_mul]; convert H.coeff_integral hp j using 1
  · intro σ
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
    exact (H.coeff_le hp j σ.toRatAlgHom).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg (Real.log_nonneg hp1) _)))

variable [NumberField H.E] (v : FinPlace H.E)

private def cost (s : ℕ) := τ.dim + (s * τ.dim + ⌈H.B⌉₊)

private structure Valid (s : ℕ) (p : Nat.Primes)
    (B : (Matrix (Fin τ.dim) (Fin τ.dim) (PitchLocal v))ˣ) : Prop where
  bound (l : ℤ) (i j : Fin τ.dim) : PitchBound (cost H s) p l ((B ^ l).val i j : H.E)
  bound_trace (l : ℤ) : PitchBound (cost H s) p l ((B ^ l).val.trace : H.E)
  trace (l : ℤ) : (powered τ s p (h p) l).trace = incl H (B ^ l).val.trace
  recurrence (l : ℤ) (i : Fin τ.dim) : powered τ s p (h p) (l+i.val) =
    ∑ j, incl H ((B ^ l).val i j) • powered τ s p (h p) j.val

private lemma valid [NeZero τ.dim] {s : ℕ} (hs : d ≤ s)
    {p} (hp : good p) (hp3 : 3 ≤ p.val) (hv : v.p ≠ p) :
    ∃ B, Valid H v s p B := by
  obtain ⟨B,hB⟩ := pitch_matrix τ.ρ hp3
    ((H.charpoly hp).trans (H.charpoly_inv hp).symm) (coeff H hp) hs
  let f := (PitchLocal v).subtype
  let F := f.mapMatrix (m := Fin τ.dim)
  have hi : Function.Injective F := by
    intro x y hxy
    ext i j : 1
    apply Subtype.ext
    exact congrArg (fun M => M i j) hxy
  have hr (l : ℤ) : (B ^ l).val ∈ Set.range F := by
    let x : Matrix _ _ (PitchLocal v) := Matrix.of fun i j =>
      ⟨(B ^ l).val i j, pitchSize_mem v hv ((hB l).2.2.1 i j)⟩
    exact ⟨x,rfl⟩
  obtain ⟨L,hL⟩ := lifts_powers F.toMonoidHom hi B hr
  have hB' (l : ℤ) : (B ^ l).val = f.mapMatrix (L ^ l).val := (hL l).symm
  simp only [hB',trace_map] at hB
  exact ⟨L, fun l => (hB l).2.2.1, fun l => (hB l).2.2.2,
    fun l => (hB l).2.1.symm, fun l i => ((hB l).1 i).symm⟩

private def primeUnit (p : Nat.Primes) (hv : v.p ≠ p) : (PitchLocal v)ˣ where
  val := (p.val : PitchLocal v)
  inv := ⟨_, prime_inv_mem v hv⟩
  val_inv := Subtype.ext (by
    simpa using mul_inv_cancel₀ (show (p.val : H.E) ≠ 0 by exact_mod_cast p.property.ne_zero))
  inv_val := Subtype.ext (by
    simpa using inv_mul_cancel₀ (show (p.val : H.E) ≠ 0 by exact_mod_cast p.property.ne_zero))

private def scale (k : ℕ) : ℕ :=
  Nat.card (ResRing v.Comp k)ˣ * (d+1)

private lemma scale_gt (k : ℕ) : d < scale H v k := by
  have h : 0 < Nat.card (ResRing v.Comp k)ˣ := Nat.card_pos
  calc d < 1 * (d+1) := by omega
       _ ≤ _ := Nat.mul_le_mul_right _ h


omit [NumberField H.E] in
private lemma t_incl {p} (hp : good p) (l : ℤ) :
    incl H (H.t p l) = (τ.ρ (h p ^ l)).trace := H.t_eq hp l

omit [NumberField H.E] in
private lemma t_even {p} (hp : good p) (l : ℤ) : H.t p (-l) = H.t p l := by
  apply (incl H).injective
  rw [t_incl H hp, zpow_neg, τ.ρ_inv, Matrix.trace_conjTranspose, ← t_incl H hp]
  change star ((_:ℝ) : ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal]
  rfl

private lemma reduce (k : ℕ) {p} (hp : good p) (hv : v.p ≠ p)
    {B} (hB : Valid H v (scale H v k) p B) (l : ℤ) :
    ∃ x : PitchLocal v, (x : H.E) = H.t p l ∧
      reduction v k x = reduction v k (B ^ l).val.trace := by
  let u := primeUnit H v p hv
  let z := (u ^ scale H v k) ^ l
  let x := (z⁻¹).val * (B ^ l).val.trace
  refine ⟨x, ?_, ?_⟩
  · let f := (incl H).comp (PitchLocal v).subtype
    let F := Units.map f.toMonoidHom
    have hu : (F u).val = p.val := map_natCast f _
    have hz : (F z).val = ((p.val : ℂ)^scale H v k)^l := by
      change (F (_ ^ l)).val = _
      rw [map_zpow,map_pow,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,hu]
    apply (incl H).injective
    change f (_ * _) = _
    rw [map_mul,t_incl H hp]
    change (F z⁻¹).val * incl H (B ^ l).val.trace = _
    rw [map_inv, ← hB.trace, powered, Matrix.trace_smul, smul_eq_mul, ← hz, ← mul_assoc]
    rw [Units.inv_mul, one_mul]
  · let G := Units.map (reduction v k).toMonoidHom
    have hz : G z⁻¹ = 1 := by
      dsimp only [z]
      rw [map_inv,map_zpow,map_pow,scale,pow_mul,pow_card_eq_one',one_pow,one_zpow,inv_one]
    dsimp only [x]
    rw [map_mul,show reduction v k (z⁻¹).val = 1 from congrArg Units.val hz, one_mul]


private lemma trace_period (k : ℕ) {n : ℕ}
    (B : (Matrix (Fin n) (Fin n) (PitchLocal v))ˣ) (l : ℤ) :
    reduction v k (B ^ (l + pitchPeriod n v k)).val.trace =
      reduction v k (B ^ l).val.trace := by
  rw [← trace_map, ← trace_map, zpow_add, Units.val_mul, map_mul,
    reduction_pow_one k B dvd_rfl, mul_one]


public theorem pitchSource [NeZero τ.dim] (g : Nat.Primes → Prop)
    (hg : ∀ p, g p → good p ∧ 3 ≤ p.val ∧ v.p ≠ p) (k : ℕ) :
    Nonempty (PitchSource H g v k) := by
  let s := scale H v k
  have hs : d < s := scale_gt ..
  have hm (p) (hp : g p) : ∃ B, Valid H v s p B :=
    valid H v hs.le (hg p hp).1 (hg p hp).2.1 (hg p hp).2.2
  choose! B hB using hm
  have hr (p) (hp : g p) := reduce H v k (hg p hp).1 (hg p hp).2.2 (hB p hp)
  refine ⟨{ kit := {
              s := s
              s_pos := Nat.zero_le d |>.trans_lt hs
              A := cost H s
              A_pos := Nat.add_pos_left (NeZero.pos τ.dim) _
              B := B
              C := fun p l => (B p ^ l).val.trace
              c := fun p l => reduction v k (B p ^ l).val.trace
              bound_B := fun hp => (hB _ hp).bound
              bound_C := fun hp => (hB _ hp).bound_trace
              reduce_C := fun _ _ => rfl
              period_c := fun _ => trace_period H v k _
              even_c := ?_
              zero_c := ?_ }
            le_s := hs.le
            contraction := fun hp => (hB _ hp).trace
            recurrence := fun hp => (hB _ hp).recurrence
            reduce := hr _ }⟩
  · intro p hp l
    obtain ⟨x,hx,hx'⟩ := hr p hp (-l)
    obtain ⟨y,hy,hy'⟩ := hr p hp l
    have hxy : x = y := Subtype.ext (by rw [hx,hy,t_even H (hg p hp).1])
    rw [← hx', ← hy', hxy]
  · intro p hp; simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
