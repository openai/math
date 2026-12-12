module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import all OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot

/-!
# Flags from integral frames

A finite flag over the fraction field of a valuation ring admits a
basis of the standard lattice adapted to it.

Reuse the project's filtered pivoting (private proof import for the
internal pivot lemma with degree key), and FlagInterpolation tape API. To fit
the input of the pivot lemma, express the flag as induced by a
split injection of free modules: just add a copy with high degree.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix

variable {m n R : Type} [Fintype m] [Fintype n] [CommRing R] {d : n → ℤ}

section Tests

public lemma mem_framed {i : ℤ} {v : n → R} {M : Matrix n n R} :
    v ∈ framed M d i ↔ ∃ x, (∀ j, d j < i → x j = 0) ∧ M *ᵥ x = v :=
  Iff.rfl

public lemma mem_pick {I : Set n} {v : n → R} {M : Matrix n n R} :
    v ∈ pick M I ↔ ∃ x, (∀ j, j ∉ I → x j = 0) ∧ M *ᵥ x = v :=
  Iff.rfl

public lemma mem_framed_mulVec {i : ℤ} {v : n → R} [DecidableEq n] (M : GL n R) :
    M.val *ᵥ v ∈ framed M.val d i ↔ ∀ j, d j < i → v j = 0 := by
  rw [mem_framed]
  have hi : Function.Injective M.val.mulVec := by
    refine Function.LeftInverse.injective (g := M⁻¹.val.mulVec) ?_
    intro x
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  simp only [hi.eq_iff, exists_eq_right]

public lemma mem_framed_iff [DecidableEq n] {i : ℤ} {v : n → R} {M : GL n R} :
    v ∈ framed M.val d i ↔ ∀ j, d j < i → ((M⁻¹).val *ᵥ v) j = 0 := by
  rw [← mem_framed_mulVec M, mulVec_mulVec, Units.mul_inv, one_mulVec]

public lemma pick_level (M : Matrix n n R) (d : n → ℤ) (i : ℤ) :
    pick M {j | i ≤ d j} = framed M d i := by
  ext
  simp only [mem_pick, mem_framed, Set.mem_ofPred_eq, not_le]

end Tests

variable [DecidableEq n] {K : Type} [Field K]

public lemma ModuleFlag.Good.exists_framed {F : ModuleFlag K n} (h : F.Good) :
    ∃ (M : GL n K) (d : n → ℤ), F = framed M.val d := by
  obtain ⟨d, _, s⟩ := FlagInterpolation.exists_shows (F := F) ⟨h.anti, h.bot, h.top⟩
  exact ⟨s.unit.unit, d, s.eq.symm⟩

namespace IntegralFrames

/-- Pivot consequence in terms of coordinate preimages. -/
lemma pull_integral [IsDomain R] (ι : R →+* K) (hi : Function.Injective ι)
    (ht : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (B : Matrix m n R) (hs : ∃ C : Matrix n m R, C * B = 1)
    (d : m → ℤ) :
    ∃ (U : GL n R) (e : n → ℤ),
      FlagInterpolation.pull (B.map ι) (FlagInterpolation.std d) = framed (U.val.map ι) e := by
  let a := Equiv.intEquivNat
  obtain ⟨U,e,hB,c,hc,L,hL,h⟩ :=
    OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot.mono ht (a ∘ d) a.symm hs
  rw [show a.symm ∘ a ∘ d = d by funext x; exact a.symm_apply_apply _] at hB hL
  refine ⟨U,a.symm ∘ e,?_⟩
  let V := GeneralLinearGroup.map ι U
  have eq : U.val.map ι = V.val := rfl
  ext p v
  obtain ⟨v, rfl⟩ : ∃ w, V.val *ᵥ w = v :=
    ⟨V⁻¹.val *ᵥ v, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  rw [eq, mem_framed_mulVec, ← FlagInterpolation.mem_std]
  change B.map ι *ᵥ (V.val *ᵥ v) ∈ FlagInterpolation.std d p ↔ _
  rw [mulVec_mulVec, ← eq, ← Matrix.map_mul]
  refine ⟨fun hm => ?_, fun hm =>
    FlagInterpolation.maps_std.mpr (hB.map' _ (map_zero ι)) hm⟩
  have z := FlagInterpolation.maps_std.mpr (hL.map' _ (map_zero ι)) hm
  have eqc : ((c • (1 : Matrix n n R)).map ι) = ι c • 1 := by
    ext i j
    by_cases h' : i = j <;> simp [h']
  rwa [mulVec_mulVec, ← Matrix.map_mul, h, eqc, smul_mulVec, one_mulVec,
    Submodule.smul_mem_iff _ ((map_ne_zero_iff ι hi).mpr hc)] at z

end IntegralFrames

/-- There is a frame with entries over the valuation ring and invertible
there. -/
public lemma ModuleFlag.Good.exists_integral_frame (R : Type) [CommRing R] [IsDomain R]
    [Algebra R K] [IsFractionRing R K]
    (ht : ∀ x y : R, x ∣ y ∨ y ∣ x) {F : ModuleFlag K n} (h : F.Good) :
    ∃ (U : GL n R) (e : n → ℤ), F = framed (U.val.map (algebraMap R K)) e := by
  obtain ⟨M,d,rfl⟩ := h.exists_framed
  let X := M⁻¹.val
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i : n × n => X i.1 i.2)
  choose y hy using hb
  let ι := algebraMap R K
  let a := ι b.val
  let Y : Matrix n n R := Matrix.of fun i j => y (i,j)
  have hi : Function.Injective ι := IsFractionRing.injective ..
  have ha : a ≠ 0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero b.property)
  have hY : Y.map ι = a • X := by
    ext i j
    exact (hy (i,j)).trans (Algebra.smul_def _ _)
  obtain ⟨q,hq⟩ := h.bot
  obtain ⟨U,e,hU⟩ := IntegralFrames.pull_integral ι hi ht (Matrix.fromRows Y 1)
    ⟨Matrix.fromCols 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩ (Sum.elim d (fun _ : n => q))
  refine ⟨U, e, Eq.trans ?_ hU⟩
  ext p v
  change _ ↔ ((Y.fromRows 1).map ι) *ᵥ v ∈ FlagInterpolation.std _ p
  have eye : (1 : Matrix n n R).map ι = 1 := _root_.map_one ι.mapMatrix
  rw [fromRows_map, hY, eye, fromRows_mulVec, smul_mulVec, one_mulVec, FlagInterpolation.mem_std]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_eq_zero, ha, false_or]
  refine ⟨fun hv => ⟨mem_framed_iff.mp hv, fun k hqp => ?_⟩, fun hh => mem_framed_iff.mpr hh.1⟩
  have hv' := h.anti hqp.le hv
  rw [hq, Submodule.mem_bot] at hv'
  exact congrFun hv' k

section Specialization

/-!
Applying this to specialization. Compare PathGen.Pivot's lift through
a split map, here the same reasoning in ℤ-indexed flag terms.
-/

omit [DecidableEq n] in
public lemma framed_forward {S : Type} [CommRing S] (f : R →+* S)
    {M : Matrix n n R} {i : ℤ} {v : n → R} (h : v ∈ framed M d i) :
    f ∘ v ∈ framed (M.map f) d i := by
  obtain ⟨w, hw, rfl⟩ := mem_framed.mp h
  exact mem_framed.mpr ⟨f ∘ w, fun j hj => by rw [Function.comp_apply, hw _ hj, map_zero],
    funext fun j => (f.map_mulVec M w j).symm⟩

public lemma mem_framed_map_iff {S : Type} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {M : GL n R} {i : ℤ} {v : n → R} :
    f ∘ v ∈ framed (M.val.map f) d i ↔ v ∈ framed M.val d i := by
  refine ⟨?_, framed_forward _⟩
  change f ∘ v ∈ framed (GeneralLinearGroup.map f M).val d i → _
  rw [mem_framed_iff, mem_framed_iff, ← map_inv]
  change (∀ j, d j < i → ((M⁻¹.val.map f) *ᵥ (f ∘ v)) j = 0) → _
  simp only [← f.map_mulVec]
  exact fun h j hj => (map_eq_zero_iff f hf).mp (h _ hj)

open scoped PowerSeries LaurentSeries

public lemma ModuleFlag.Good.exists_lattice_frame {F : ModuleFlag K⸨X⸩ n} (h : F.Good) :
    ∃ (M : GL n K⟦X⟧) (d : n → ℤ), F = framed (M.val.map (algebraMap _ _)) d :=
  h.exists_integral_frame _ ValuationRing.dvd_total

public lemma ModuleFlag.integral_framed (M : GL n K⟦X⟧) (d : n → ℤ) :
    (framed (M.val.map (algebraMap _ _)) d).integral = framed M.val d := by
  ext i v
  exact mem_framed_map_iff _ (IsFractionRing.injective K⟦X⟧ K⸨X⸩)

omit [Fintype n] [DecidableEq n] in
public lemma centerCoord_eq (v : n → K⟦X⟧) :
    centerCoord v = PowerSeries.constantCoeff ∘ v := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

public lemma ModuleFlag.sp_framed (M : GL n K⟦X⟧) (d : n → ℤ) :
    (framed (M.val.map (algebraMap _ _)) d).sp =
      framed (M.val.map PowerSeries.constantCoeff) d := by
  ext i v
  simp only [sp, integral_framed, Submodule.mem_map, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [centerCoord_eq]
    exact framed_forward _ hw
  · intro hv
    obtain ⟨w, h, rfl⟩ := mem_framed.mp hv
    refine ⟨M.val *ᵥ (PowerSeries.C ∘ w), ?_, ?_⟩
    · refine (mem_framed_mulVec M).mpr fun j hj => ?_
      rw [Function.comp_apply, h _ hj, map_zero]
    · rw [centerCoord_eq]
      have e : PowerSeries.constantCoeff ∘ (PowerSeries.C ∘ w) = w :=
        funext fun _ => PowerSeries.constantCoeff_C _
      funext j
      rw [Function.comp_apply, RingHom.map_mulVec, e]

end Specialization

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
