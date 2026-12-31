module

public import OAI.NumberTheory.Langlands.PeriodPairings
import Mathlib.RingTheory.Trace.Basic

/-!
# Duality for semistable periods

Scalar-valued pairing via trace on the constants. Perfectness is obtained
using potential admissibility and averaging, not assuming monodromy here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module Function FRep

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {i : G →* Gp p} {X Y : FRep ℚ_[p] G}
    {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]}

local notation "k" => ℚ_[p]

theorem BSt.exists_trace (hi : IsOpen (Set.range i)) :
    ∃ L : BSt p →ₗ[k] k, L 1 ≠ 0 ∧ ∀ x ∈ (base i).range, L (phi p x) = L x := by
  have := fixedUnram.finite hi
  let K := (base i).range
  have : FiniteDimensional k K :=
    Module.Finite.of_surjective (base i).rangeRestrict.toLinearMap
      (base i).rangeRestrict_surjective
  let f : K →ₐ[k] K := ((phi p).toAlgHom.comp K.val).codRestrict K (by
    rintro ⟨x, y, rfl⟩
    refine (regular hi).const fun g => ?_
    change i g • phi p (base i y) = _
    rw [smul_phi]
    exact congrArg (phi p) ((regular hi).fixed y g))
  have hf : Injective f := fun _ _ e => Subtype.ext
    ((phi p).injective (congrArg Subtype.val e))
  let e := AlgEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hf⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := K.toSubmodule) (Algebra.trace k K)
  have he (x : K) : L x = Algebra.trace k K x := LinearMap.congr_fun hL x
  refine ⟨L, ?_, fun x hx => (he (e ⟨x, hx⟩)).trans
    ((Algebra.trace_eq_of_algEquiv _ _).trans (he _).symm)⟩
  rw [show (1 : BSt p) = (algebraMap k K 1 : BSt p) by simp, he,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  exact_mod_cast (finrank_pos (R := k) (M := K)).ne'

namespace PT

variable (b)

omit [PeriodRingFacts] in
theorem pair_stPhi (x : PT k k X (BSt p)) (y : PT k k Y (BSt p)) :
    pair b (stPhi p k X x) (stPhi p k Y y) = BSt.phi p (pair b x y) := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ih ih' =>
    simp only [map_add, LinearMap.add_apply, ih, ih']
  | tmul x a =>
    induction y using induction_on with
    | zero => simp
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | tmul y c =>
      rw [stPhi_tmul, stPhi_tmul, pair_tmul, pair_tmul, map_smul, map_mul]

theorem pair_stMon (x : PT k k X (BSt p)) (y : PT k k Y (BSt p)) :
    BSt.N p (pair b x y) = pair b (stMon p k X x) y + pair b x (stMon p k Y y) := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ih ih' =>
    simp only [map_add, LinearMap.add_apply, ih, ih']
    exact add_add_add_comm ..
  | tmul x a =>
    induction y using induction_on with
    | zero => simp
    | add _ _ ih ih' =>
      simp only [map_add, ih, ih']
      exact add_add_add_comm ..
    | tmul y c =>
      rw [stMon_tmul, stMon_tmul, pair_tmul, pair_tmul, pair_tmul, map_smul, BSt.N_mul,
        smul_add]

end PT

variable [TopologicalSpace G]

omit [PeriodRings] [PeriodRingFacts] in
private theorem open_comp (hi : IsOpenMap i) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    IsOpen (Set.range (i.comp H.subtype)) := by
  change IsOpen (Set.range (i ∘ H.subtype))
  rw [Set.range_comp, show Set.range H.subtype = H from Subtype.range_val]
  exact hi _ hH

namespace CyclotomicDuality

theorem potSt (h : CyclotomicDuality i b) (hi : IsOpenMap i)
    (hx : X.PotStAdmissible i) : Y.PotStAdmissible i := by
  obtain ⟨H, hH, hx⟩ := hx
  have ho := open_comp hi hH
  have := fixedUnram.finite ho
  refine ⟨H, hH, (h.flip.comp H.subtype).admissible (BSt.action _) (BSt.isUnit_t p)
    (fun g => BSt.smul_t _) (hx.adm.dual (BSt.regular ho))⟩

variable [IsTopologicalGroup G] [CompactSpace G]

theorem injective_pair_st (h : CyclotomicDuality i b) (hi : IsOpenMap i)
    (hy : Y.PotStAdmissible i) {L : BSt p →ₗ[k] k} (hL : L 1 ≠ 0) :
    Injective (periodsPair (BSt.rep i) b (BSt.t p) L) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x, hx⟩ he
  refine Subtype.ext ?_
  change x = 0
  by_contra hx0
  obtain ⟨H, hH, hy⟩ := hy
  obtain ⟨y, hym, hxy⟩ := (h.comp H.subtype).exists_pair_one (BSt.regular (open_comp hi hH))
    (BSt.isUnit_t p) (fun g => BSt.smul_t _) hy.adm (x := x) (fun g => hx _) hx0
  change BSt.t p * PT.pair b x y = 1 at hxy
  have := H.quotient_finite_of_isOpen hH
  let := Fintype.ofFinite (G ⧸ H)
  let z := ∑ q : G ⧸ H, Y.diag (BSt.rep i) q.out y
  have hz : z ∈ Y.DSt i := PeriodAux.sum_reps_fixed H _ _ Quotient.out_eq y
    (fun g hg => hym ⟨g, hg⟩)
  have hall g : BSt.t p * PT.pair b x (Y.diag (BSt.rep i) g y) = 1 := by
    have hh := h.pair_diag (BSt.action i) (t := BSt.t p) (fun _ => BSt.smul_t _) g x y
    rw [hx g, hxy, (BSt.action i).one] at hh
    exact hh
  have he' : L (BSt.t p * PT.pair b x z) = 0 := LinearMap.congr_fun he ⟨z, hz⟩
  unfold z at he'
  rw [map_sum, Finset.mul_sum] at he'
  simp_rw [hall] at he'
  rw [Finset.sum_const, Finset.card_univ, map_nsmul, nsmul_eq_mul] at he'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hL he'

end CyclotomicDuality

theorem stDuality : StDuality := by
  constructor
  · exact fun hi _ _ _ hb hx => hb.potSt hi hx
  · intro p hp G _ _ _ _ i hi X Y b hb hx hy
    have := X.finiteDSt hi.isOpen_range
    obtain ⟨L, hL, hphi⟩ := BSt.exists_trace hi.isOpen_range
    let B := periodsPair (BSt.rep i) b (BSt.t p) L
    have hB : Bijective B :=
      ⟨hb.injective_pair_st hi hy hL, LinearMap.flip_injective_iff₁.mp (by
        unfold B
        rw [← periodsPair_flip]
        exact hb.flip.injective_pair_st hi hx hL)⟩
    have hc (x : X.DSt i) (y : Y.DSt i) :
        BSt.t p * PT.pair b x y ∈ (BSt.base i).range :=
      hb.pair_const (BSt.regular hi.isOpen_range) (fun g => BSt.smul_t _) x.prop y.prop
    refine ⟨B, hB, LinearMap.flip_bijective_iff₁.mpr hB, fun x y => ?_, fun x y => ?_⟩
    · unfold B
      rw [map_nsmul, LinearMap.smul_apply, periodsPair_apply, coe_DStPhi, coe_DStPhi,
        PT.pair_stPhi, ← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← BSt.phi_t,
        ← map_mul, hphi _ (hc x y)]
      rfl
    · obtain ⟨c, he⟩ := hc x y
      have hz : BSt.N p (BSt.t p * PT.pair b x y) = 0 := by
        rw [← he]; exact BSt.N_unram _
      rw [BSt.N_mul, show BSt.N p (BSt.t p) = 0 from BSt.N_cris _, zero_mul, zero_add,
        PT.pair_stMon, mul_add] at hz
      unfold B
      rw [periodsPair_apply, periodsPair_apply, coe_DStN, coe_DStN,
        eq_neg_iff_add_eq_zero, ← map_add, hz, map_zero]

end OAI.NumberTheory.Langlands
