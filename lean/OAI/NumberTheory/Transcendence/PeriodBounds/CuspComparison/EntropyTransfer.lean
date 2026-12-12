module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FeeCollection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CroppedPhase

/-! # Predicting replica queries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open Matrix StateSpace

variable {ι J : Type} [Fintype ι] [Fintype J] {n : ℕ}

structure EntropyTransportBound
    (H : Matrix (J × ι) (J × ι) ℝ) (p : Equiv.Perm (box (J × ι) n)) (C ε : ℝ) : Prop where
  run {Y : Type} [Alphabet Y] (s : Y → box (J × ι) n) :
    let old (z : Y × box (J × ι) n) := (z.1, coarse z.2)
    ∃ f : Y × box (J × ι) n → J × ι → ℝ,
      shannon (fun z => (old z, f z)) - shannon old ≤ C * Nat.card (J × ι) ∧
      ∀ y x, dist (fracVec (p (x - s y)) - H.mulVec (fracVec x)) (f (y,x)) ≤ ε

private lemma ceTransfer {X Z T T' S S' : Type} [Alphabet X] [Alphabet Z] (e : X ≃ Z)
    (old : Z → T) (old' : X → T')
    (ho : ∀ x y, old (e x) = old (e y) ↔ old' x = old' y)
    (f : Z → S) (r : S → S') :
    (unif X).CE (r ∘ f ∘ e) old' ≤ shannon (fun z => (old z, f z)) - shannon old := by
  rw [← shannon_equiv e old, ← shannon_equiv e (fun z => (old z, f z))]
  change shannon (fun x => (r (f (e x)), old' x)) - shannon old' ≤ _
  apply sub_le_sub
  · apply shannon_mono
    intro x y h
    exact Prod.ext (congrArg r (congrArg Prod.snd h)) ((ho x y).mp (congrArg Prod.fst h))
  · exact shannon_mono (fun x y => (ho x y).mpr)

theorem EntropyTransportBound.predict {H : Matrix (J × ι) (J × ι) ℝ}
    {p : Equiv.Perm (box (J × ι) n)} {C ε} (h : EntropyTransportBound H p C ε)
    (q q' q'' : Query ι) (G : Matrix J J ℂ)
    (row : ∀ v, projectRows q' (H *ᵥ v) = G *ᵥ projectRows q v)
    {Y : Type} [Alphabet Y] (s : Y → box (J × ι) n) :
    ∃ f : Y × (J → box ι n) → J → ℂ,
      (unif _).CE f (fun yx => (yx.1, coarse ∘ yx.2)) ≤
        C * Nat.card ι * Nat.card J ∧
      ∀ yx j, ‖collect q'' p s yx j - (G *ᵥ (ask q ∘ yx.2)) j - f yx j‖ ≤
        dist q'' q' + ‖q'‖ * ε := by
  let e : Y × (J → box ι n) ≃ Y × box (J × ι) n :=
    (Equiv.refl Y).prodCongr stacker
  obtain ⟨f,hf,err⟩ := h.run s
  refine ⟨projectRows q' ∘ f ∘ e, ?_, ?_⟩
  · have hw : C * Nat.card ι * Nat.card J = C * Nat.card (J × ι) := by
      rw [Nat.card_prod, Nat.cast_mul]; ring
    rw [hw]
    refine le_trans (ceTransfer e (fun w => (w.1, coarse w.2)) _ ?_ f _) hf
    intro x y
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact and_congr Iff.rfl
      ⟨fun eq => funext fun j => funext fun i => congrFun eq (j,i),
        fun eq => funext fun (j,i) => congrFun (congrFun eq j) i⟩
  · intro yx j
    let u := stacker yx.2
    let t := processed p s yx
    let pr := Prod.mk j (β := ι)
    change ‖q'' (fracVec t ∘ pr) -
      (G *ᵥ projectRows q (fracVec u)) j - q' (f (e yx) ∘ pr)‖ ≤ _
    rw [← row, dist_eq_norm]
    have e' : ‖(fracVec t - H *ᵥ fracVec u - f (e yx)) ∘ pr‖ ≤ ε := by
      have e0 : ‖fracVec t - H *ᵥ fracVec u - f (e yx)‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact err yx.1 u
      exact le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun i => norm_le_pi_norm _ (pr i))) e0
    have split :
        q'' (fracVec t ∘ pr) - projectRows q' (H *ᵥ fracVec u) j - q' (f (e yx) ∘ pr) =
        ask (q'' - q') (stacker.symm t j) +
          q' ((fracVec t - H *ᵥ fracVec u - f (e yx)) ∘ pr) := by
      change q'' _ - q' _ - q' _ = (q'' (fracVec t ∘ pr) - q' (fracVec t ∘ pr)) +
        q' (fracVec t ∘ pr - (H *ᵥ fracVec u) ∘ pr - f (e yx) ∘ pr)
      rw [map_sub, map_sub]
      abel
    rw [split]
    exact (norm_add_le ..).trans (add_le_add (norm_ask ..)
      ((q'.le_opNorm _).trans (mul_le_mul_of_nonneg_left e' (norm_nonneg _))))

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
