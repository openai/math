module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.HeightBounds

/-!
# Orbit certificates API

Image and projection lemmata. Compare OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Span, in
particular its stronger integral basis construction over ℤ.
Here we start with a rectangular low rational matrix (inside
a ℤ₂-module); obtain simultaneously a square integer matrix and
saturation control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix

variable {Ω I J : Type} {l : Filter Ω} {k : Ω → ℝ}

structure Traces (B : Matrix I J ℚ_[2]) (X : Set (I → ℚ_[2])) : Prop where
  mem (j : J) : B.col j ∈ Submodule.span ℤ_[2] X
  eq : Submodule.span ℚ_[2] (Set.range B.col) = Submodule.span ℚ_[2] X

variable {X : Set (I → ℚ_[2])} {B : Matrix I J ℚ_[2]}

lemma fieldSpan : Submodule.span ℤ_[2] X ≤
    (Submodule.span ℚ_[2] X).restrictScalars ℤ_[2] :=
  Submodule.span_le_restrictScalars ..

lemma intoSpan (mem : ∀ j, B.col j ∈ Submodule.span ℤ_[2] X) :
    Submodule.span ℚ_[2] (Set.range B.col) ≤ Submodule.span ℚ_[2] X :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => fieldSpan (mem j))

lemma span_smul {v} (hv : v ∈ Submodule.span ℤ_[2] X) {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) :
    a • v ∈ Submodule.span ℤ_[2] X :=
  Submodule.smul_mem (Submodule.span ℤ_[2] X) (⟨a, ha⟩ : ℤ_[2]) hv

variable [Fintype J]

lemma Traces.mulVec (h : Traces B X) {v} (hv : IntegralAtTwo v) :
    B *ᵥ v ∈ Submodule.span ℤ_[2] X := by
  rw [mulVec_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  convert span_smul (h.mem j) (hv j) using 1
  exact funext fun _ => mul_comm _ _

variable [Fintype I]

structure ScaledLatticeProjection (C : Matrix I I ℤ) (d : ℕ) (X : Set (I → ℚ_[2])) : Prop where
  pos : 0 < d
  mem (i : I) : (C.map (Int.castRingHom ℚ_[2])).col i ∈ Submodule.span ℤ_[2] X
  fixed (x) : x ∈ Submodule.span ℚ_[2] X →
    (C.map (Int.castRingHom ℚ_[2])) *ᵥ x = (d : ℚ_[2]) • x

lemma ScaledLatticeProjection.traces {C d} (h : ScaledLatticeProjection C d X) :
    Traces (C.map (Int.castRingHom ℚ_[2])) X := by
  refine ⟨h.mem, (intoSpan h.mem).antisymm ?_⟩
  intro x hx
  rw [← range_mulVecLin]
  apply (Submodule.smul_mem_iff _ (show (d : ℚ_[2]) ≠ 0 from
    Nat.cast_ne_zero.mpr h.pos.ne')).mp
  exact ⟨x, h.fixed x hx⟩

local notation "z" => Int.castRingHom ℚ_[2]
local notation "σ" => algebraMap ℚ ℚ_[2]

lemma Traces.oblique (h : Traces B X)
    {F : Matrix J I ℚ_[2]} (hF : B * F * B = B)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {G : Matrix J I ℤ} {C : Matrix I I ℤ}
    (e : G.map z = (a : ℚ_[2]) • F)
    (e' : C.map z = (b : ℚ_[2]) • (B * G.map z)) :
    ScaledLatticeProjection C (b*a) X := by
  refine ⟨Nat.mul_pos hb ha, fun i => ?_, fun x hx => ?_⟩
  · rw [e']
    apply span_smul (v := B *ᵥ (G.map z).col i) (a := b)
    · exact h.mulVec fun j => Padic.norm_int_le_one _
    · simpa using Padic.norm_int_le_one (p := 2) b
  · rw [← h.eq, ← range_mulVecLin] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [e', e, Matrix.mul_smul, mulVecLin_apply,
      smul_mulVec, smul_mulVec, mulVec_mulVec, hF, smul_smul, Nat.cast_mul]

omit [Fintype J] [Fintype I] in
lemma roundtrip (C : Matrix I J ℤ) : (C.map (Int.castRingHom ℚ)).map σ = C.map z :=
  ext fun _ _ => map_intCast σ _

lemma SubpowerHeightMatrix.dyclear [Grows l k] {F : Ω → Matrix J I ℚ} (h : SubpowerHeightMatrix l k F) :
    ∃ (d : Ω → ℕ) (G : Ω → Matrix J I ℤ),
      Quiet l k (fun n => (d n : ℝ)) ∧ SubpowerNormMatrix l k G ∧ (∀ n, 0 < d n) ∧
      ∀ n, (G n).map z = (d n : ℚ_[2]) • (F n).map σ := by
  obtain ⟨d,G,hd,hG,p,e⟩ := h.clear
  have ee (n) : ((d n).toNat : ℤ) = d n := Int.toNat_of_nonneg (p n).le
  refine ⟨fun n => (d n).toNat, G, hd.mono ?_, hG, fun n => Int.natCast_pos.mp ((ee n).symm ▸ p n), fun n => ?_⟩
  · filter_upwards with n
    have dd : ((d n).toNat : ℝ) = d n := by exact_mod_cast ee n
    rw [dd]
    exact le_rfl
  · have dd : ((d n).toNat : ℚ_[2]) = d n := by exact_mod_cast ee n
    rw [← roundtrip, e, dd]
    exact ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) (map_intCast σ _))

variable {Y : Ω → Set (I → ℚ_[2])}

lemma compression [Grows l k] {M : Ω → Matrix I J ℚ}
    (hM : SubpowerHeightMatrix l k M) (h : ∀ᶠ n in l, Traces ((M n).map σ) (Y n)) :
    ∃ (d : Ω → ℕ) (C : Ω → Matrix I I ℤ),
      Quiet l k (fun n => (d n : ℝ)) ∧ SubpowerNormMatrix l k C ∧
      ∀ᶠ n in l, ScaledLatticeProjection (C n) (d n) (Y n) := by
  obtain ⟨F,hF,e⟩ := hM.subpower_generalizedInverse
  obtain ⟨a,G,ha,hG,pa,ea⟩ := hF.dyclear
  obtain ⟨b,C,hb,hC,pb,eb⟩ := (hM.mul (.int hG)).dyclear
  refine ⟨fun n => b n * a n, C, ?_, hC, ?_⟩
  · simp only [Nat.cast_mul]
    exact hb.mul ha
  · filter_upwards [h] with n t
    apply t.oblique _ (pa n) (pb n) (ea n)
    · rw [eb, Matrix.map_mul, roundtrip]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, e]

lemma Comb.of_rectangular {M : Ω → Matrix I J ℚ} (hk : Tendsto k l atTop)
    (hM : SubpowerHeightMatrix l k M) (h : ∀ᶠ n in l, Traces ((M n).map σ) (Y n)) :
    Comb l k Y := by
  have : Grows l k := ⟨hk⟩
  obtain ⟨_,C,-,hC,e⟩ := compression hM h
  exact ⟨C,hC,e.mono fun _ H => ⟨H.traces.mem, H.traces.eq⟩⟩

omit [Fintype I] in
lemma Comb.square [Grows l k] (h : Comb l k Y) :
    ∃ M : Ω → Matrix I I ℚ, SubpowerHeightMatrix l k M ∧
      ∀ᶠ n in l, Traces ((M n).map σ) (Y n) := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨_, .int hC, ?_⟩
  filter_upwards [e] with n H
  rw [roundtrip]
  exact ⟨H.1,H.2⟩

omit [Fintype J] in
lemma Traces.map {K : Type} (h : Traces B X) (A : Matrix K I ℚ_[2]) :
    Traces (A * B) (A.mulVecLin '' X) where
  mem j := by
    change _ ∈ Submodule.span ℤ_[2] (A.mulVecLin.restrictScalars ℤ_[2] '' X)
    rw [← Submodule.map_span]
    exact ⟨_, h.mem j, rfl⟩
  eq := by
    rw [← Submodule.map_span, ← h.eq, Submodule.map_span, ← Set.range_comp]
    rfl

lemma Comb.map (h : Comb l k Y) (hk : Tendsto k l atTop) {A : Ω → Matrix J I ℚ}
    (hA : SubpowerHeightMatrix l k A) :
    Comb l k (fun n => ((A n).map σ).mulVec '' Y n) := by
  have : Grows l k := ⟨hk⟩
  obtain ⟨M,hM,e⟩ := h.square
  apply Comb.of_rectangular hk (hA.mul hM)
  filter_upwards [e] with n h
  rw [Matrix.map_mul]
  exact h.map _

omit [Fintype I] in
lemma Comb.congr {Y'} (h : Comb l k Y)
    (eq : ∀ᶠ n in l, Submodule.span ℤ_[2] (Y n) = Submodule.span ℤ_[2] (Y' n)) : Comb l k Y' := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [e,eq] with n a b
  refine ⟨by rw [← b]; exact a.1, a.2.trans ?_⟩
  rw [← Submodule.span_span_of_tower ℤ_[2], b, Submodule.span_span_of_tower]

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
