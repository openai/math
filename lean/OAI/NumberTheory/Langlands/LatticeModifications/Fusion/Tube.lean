module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fusion.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-! A tube enclosing two tags. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fusion

open ArithmeticGeometry.Langlands

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K]
  [IsUltrametricDist K] [CharP K p] [PerfectRing K p] [CompleteSpace K]

local notation "A" => WittVector p (unitBall K)
local notation "J" => Tags.integralDepth p K

variable {d : ℝ} {x y u v : Tag p K}

structure Tube (d : ℝ) (u v x y : Tag p K) : Prop where
  first : u.α - v.α ∈ J d
  lhs : u.α - v.α ∣ x.α - u.α
  rhs : u.α - v.α ∣ y.α - u.α
  gap : u.α = v.α ∨ ∃ e ≥ d, ∀ a, u.α - v.α ∣ a ↔ a ∈ J e

namespace Tube

omit [CompleteSpace K] in
lemma refl (x : Tag p K) (d) : Tube d x x x x :=
  ⟨by simp,dvd_refl _,dvd_refl _,.inl rfl⟩

variable (t : Tube d u v x y)
include t

omit [CompleteSpace K] in
lemma near_l : x.α - u.α ∈ J d :=
  Ideal.mem_of_dvd _ t.lhs t.first

omit [CompleteSpace K] in
lemma symm : Tube d u v y x := ⟨t.first,t.rhs,t.lhs,t.gap⟩

lemma turn (hd : 0 < d) (n : ℕ) (hn : ¬ p ∣ n) (b : Aˣ) (h : x.α * b.val = y.α) :
    ∃ w : Aˣ, w^n = b ∧ u.α - v.α ∣ w.val - 1 ∧ w.val - 1 ∈ J d := by
  have k : u.α - v.α ∣ x.α * (b.val - 1) := by
    simpa [mul_sub,h] using dvd_sub t.rhs t.lhs
  rcases t.gap with same|⟨e,ge,gap⟩
  · rw [same,sub_self,zero_dvd_iff,mul_sub,sub_eq_zero] at k
    have : b = 1 := Units.ext (x.regular.1 k)
    subst b
    exact ⟨1, by simp⟩
  · rw [gap,x.mul_mem_depth] at k
    obtain ⟨w,pow,near⟩ := root (hd.trans_le ge) hn k
    exact ⟨w,pow,(gap _).mpr near,Tags.integralDepth_antitone ge near⟩

open IsLocalRing in
lemma edge {n : ℕ} {E : Type} (s : Step n E) :
    s.edge x.α ≤ gate s u.α v.α := by
  let : IsLocalRing A := Tags.localRing
  refine edge_le_gate s (residue A) ?_ t.lhs
  rw [residue_eq_zero_iff]
  obtain ⟨r,hr,h⟩ := x.deep
  have lr : 0 < r / Real.log p :=
    div_pos hr (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))
  have k := Witt.bracket_le_jacobson lr h
  have mp : (p:A) ∈ maximalIdeal A := by
    intro hp
    simpa [CharP.cast_eq_zero] using
      hp.map (WittVector.constantCoeff : A →+* unitBall K)
  have small : x.α - p ∈ maximalIdeal A := by
    simpa [jacobson_eq_maximalIdeal] using k
  simpa using (maximalIdeal A).add_mem small mp

end Tube

omit [CompleteSpace K] in
private lemma between (e : ℝ) (de : d ≤ e) (q : unitBall K) (hq : q ≠ 0)
    (small : ‖q‖ < 1) (dep : -Real.log ‖q‖ = e)
    (hx : x.α - p ∈ J e) (hy : y.α - p ∈ J e) :
    Tube d (Tag.standard p 0 (by simp)) (Tag.standard p q small) x y := by
  have dep' : Depth p q (e / Real.log p) := by
    rw [Depth, ← dep, neg_div, pRad_log _ (norm_pos_iff.mpr hq)]
  have depK : Depth p q.val (e / Real.log p) := dep'
  have ne : q.val ≠ 0 := fun h => hq (Subtype.ext h)
  have eq (a : A) : WittVector.teichmuller p q ∣ a ↔ a ∈ J e :=
    (Witt.mem_bracket_iff_dvd_of_scaled q dep' ⟨_,mul_inv_cancel₀ ne,depK.inv⟩ a).symm
  have mem := Tags.integralDepth_antitone de ((eq _).mp (dvd_refl _))
  constructor
  · simpa [Tag.standard] using mem
  · simpa [Tag.standard] using (eq _).mpr hx
  · simpa [Tag.standard] using (eq _).mpr hy
  · exact .inr ⟨e,de, by simpa [Tag.standard]⟩

end

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {I : Type}

private lemma yaw (b : Signet l I) {x y} (h : b.Blends x y)
    (i : I) (j : S.clock.Panel) :
    ∃ u v, lockAt l.field u b.t (b.q i j) (b.N i j) ∧
      lockAt l.field v b.t (b.q i j) (b.N i j) ∧ Tube b.depth u v (x i j) (y i j) := by
  rcases h i j with ⟨eq,lock⟩|⟨z,n,k,hx,hy⟩
  · rw [← eq]
    exact ⟨_,_, lock,lock,Tube.refl ..⟩
  · rw [z,k]
    let q := b.t^n.val
    have small : ‖q‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) b.small n.pos.ne'
    have dep : -Real.log ‖q‖ = n * b.depth := by
      rw [norm_pow, Real.log_pow, Signet.depth]; ring
    have gt : b.depth ≤ n * b.depth :=
      le_mul_of_one_le_left b.positive.le (by exact_mod_cast n.pos)
    refine ⟨_,_, ?_, ?_, between _ gt q (pow_ne_zero _ b.nonzero) small dep hx hy⟩
    · exact ⟨0, by simp [Tag.standard]⟩
    · exact ⟨1, by simp [Tag.standard, Precision.power, q]⟩

abbrev Span (b : Signet l I) (u v x y : I → S.clock.Panel → StringTag p) : Prop :=
  ∀ i j, Tube b.depth (u i j) (v i j) (x i j) (y i j)

lemma slant (b : Signet l I) {x y} (h : b.Blends x y) :
    ∃ u v, b.Fits u ∧ b.Fits v ∧ Span b u v x y := by
  choose u v hu hv s using yaw b h
  exact ⟨u,v,hu,hv,s⟩

lemma rich {G : Ground} (K : FieldOver G) :
    ∃ x y : (WittVector G.p (unitBall K.K))ˣ, y.val = 1 + x.val := by
  classical
  obtain ⟨c,h⟩ := Infinite.exists_notMem_finset ({0,-1} : Finset G.k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have h₁ := (isUnit_iff_ne_zero.mpr h.1).map (algebraMap G.k (unitBall K.K))
  have h₂ : 1+c ≠ 0 := by rw [Ne, add_comm, ← eq_neg_iff_add_eq_zero]; exact h.2
  have k := (isUnit_iff_ne_zero.mpr h₂).map (algebraMap G.k (unitBall K.K))
  let t := WittVector.teichmuller G.p (algebraMap G.k (unitBall K.K) c)
  have u : IsUnit t := h₁.map (WittVector.teichmuller G.p)
  have v : IsUnit (1+t) := by
    have := WittVector.isLocalHom_constantCoeff G.p (unitBall K.K)
    apply isUnit_of_map_unit WittVector.constantCoeff
    rw [map_add, map_one]
    simpa [t] using k
  exact ⟨u.unit,v.unit,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fusion
