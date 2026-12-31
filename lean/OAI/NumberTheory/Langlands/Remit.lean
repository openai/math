module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Receipt

/-!
# Paying K-fixed plaques from their slices

If the observable is invariant under a compact open subgroup K,
a plaque measurement known by the receipt determines the measurement
on its K-flood as well, by finite addition.
-/
@[expose] public noncomputable section

open OAI.Topology.Langlands

namespace OAI.NumberTheory.Langlands.Plaques

open MulOpposite MeasureTheory Set
variable {J D : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    {K V : Subgroup J}



variable [MulAction Jᵐᵒᵖ D] {P : Plaques J D}
    [MeasurableSpace J] [BorelSpace J]
    (vol : Measure J) [vol.IsHaarMeasure]

lemma flood_act_sum (hK : IsCO K) (hV : IsCO V) (le : V ≤ K)
    {a : Set D} (ca : P.Coin V K a) :
    ∃ c : ℕ, vol.real K = c * vol.real V ∧
      ∀ f : P.weights →ₗ[ℂ] ℂ, (∀ j ∈ K, f (P.rep j (P.chip ca.small)) = f (P.chip ca.small)) →
        f (P.chip (flood_small hK.isCompact ca.small)) = c * f (P.chip ca.small) := by
  classical
  let π : J → J ⧸ V := QuotientGroup.mk
  let s := π '' (K : Set J)
  have := QuotientGroup.discreteTopology hV.isOpen
  have fin : s.Finite := (hK.isCompact.image QuotientGroup.continuous_mk).finite_of_discrete
  let := fin.fintype
  choose g hg pg using (fun i : s => i.property)
  have eq (i : s) (x) : i.val = π x ↔ (g i)⁻¹ * x ∈ V := by
    rw [← pg]; exact QuotientGroup.eq
  refine ⟨Fintype.card s, ?_, ?_⟩

  · let b := fun i => ((g i)⁻¹ * ·) ⁻¹' (V : Set J)
    have disj : Pairwise (Function.onFun Disjoint b) := fun i k ne =>
      disjoint_left.mpr fun x hx hy =>
        ne (Subtype.ext (((eq i x).mpr hx).trans ((eq k x).mpr hy).symm))
    have meas (i) : MeasurableSet (b i) :=
      hV.isOpen.measurableSet.preimage (by fun_prop)
    have un : (K : Set J) = ⋃ i, b i := by
      ext x; rw [mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨π x,x,h,rfl⟩,(eq _ x).mp rfl⟩
      · rintro ⟨i,h⟩
        simpa using K.mul_mem (hg i) (le (show (g i)⁻¹ * x ∈ V from h))
    have mass (i) : vol (b i) = vol V := measure_preimage_mul vol _ _
    calc vol.real ↑K
        = (vol (⋃ i, b i)).toReal := congrArg vol.real un
      _ = _ := by rw [measure_iUnion disj meas, tsum_fintype]; simp [mass, Measure.real]
  · intro f hf
    have eqn : P.chip (flood_small hK.isCompact ca.small) =
        ∑ i, P.rep (g i) (P.chip ca.small) := by
      refine Subtype.ext (bfun_ext fun d => ?_)
      let eval : P.weights →ₗ[ℂ] ℂ :=
        (evalCLM d).toLinearMap.comp P.weights.subtype
      change ind (flood K a) d = eval (∑ i, P.rep (g i) (P.chip ca.small))
      rw [map_sum]; change _ = ∑ i, ind a (op (g i) • d)
      by_cases h : d ∈ flood K a
      · obtain ⟨x,hx,hxa⟩ := mem_flood.mp h
        let i : s := ⟨π x,x,hx,rfl⟩
        have hi : op (g i) • d ∈ a := by
          have e : op ((g i)⁻¹ * x) • op (g i) • d = op x • d := by rw [← mul_smul,← op_mul]; simp
          exact (ca.fixed.memFD ((eq i x).mp rfl) _).mp (e.symm ▸ hxa)
        rw [Finset.sum_eq_single i]
        · simp [ind_apply,h,hi]
        · intro k _ ne
          rw [ind_apply]; refine indicator_of_notMem (fun hk => ?_) _
          let z := (g i)⁻¹ * g k
          have bad : z ∈ (K : Set J) \ V :=
            ⟨K.mul_mem (K.inv_mem (hg i)) (hg k),
              fun hz => ne (Subtype.ext (((eq i _).mpr hz).trans (pg k)).symm)⟩
          apply disjoint_left.mp (ca.indep z bad) hi
          change op z • op (g i) • d ∈ a
          rw [← mul_smul,← op_mul]; simpa only [z,mul_inv_cancel_left] using hk
        · simp
      · have hi (i) : op (g i) • d ∉ a := fun hi => h ⟨_,hg i,hi⟩
        simp [ind_apply,h,hi]
    rw [eqn,map_sum]
    simp [hf _ (hg _)]

end OAI.NumberTheory.Langlands.Plaques

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

lemma Offer.Receipt.fixed [R.Valid] {w : A.Offer σ} {μ : b.Stamp}
    {f} (r : w.Receipt μ f)
    {V K} (co : IsCO V) (co' : IsCO K) (le : V ≤ K)
    {c} (ok : w.CanTest V c) (coin : A.D.plaques.Coin V K c)
    (fixed : ∀ j ∈ K, f (A.D.plaques.rep j (A.D.plaques.chip coin.small)) =
      f (A.D.plaques.chip coin.small)) :
    f (A.D.plaques.chip (flood_small co'.isCompact coin.small)) =
      R.Haar.real K * w.pay μ (flood w.U c) := by
  obtain ⟨n,hk,p⟩ := flood_act_sum R.Haar co' co le coin
  have eq : f _ = n * f _ := p f.toLinearMap fixed
  rw [eq,r co ok,hk]
  push_cast
  rw [mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
