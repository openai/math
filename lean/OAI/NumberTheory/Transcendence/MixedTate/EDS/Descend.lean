module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Inputs
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Stuffle
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Ly
import OAI.NumberTheory.Transcendence.MixedTate.EDS.Regularize
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# From generation to an observation problem in characteristic two

Dualizing the proposed generation step gives primitive-linear
constraints. To reduce mod 2, first keep these with coefficients in a
torsion-free abelian group and pass to the finite free lattice generated
by the individual coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

/-- Linear constraints, without looking at any multiplication on the
coefficient module. -/
structure Wave {M : Type} [AddCommMonoid M] (n : ℕ) (f : List Bool → M) : Prop where
  length (w) : w.length ≠ n → f w = 0
  primitive (u v) : u ≠ [] → v ≠ [] → shuffleSum f u v = 0
  stuffle : Harmonic (fun u => f (spell u))
  ly (w) : Hoffman.Lyndon w → f (spell (coded w).val) = 0

/-- Key char-2 statement (only with the *ordinary* Lie constraint). -/
def Observation : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [Infinite k] (P : T k Bool) (n : ℕ),
    2 ≤ n → Wave n P → IsLie P → P = 0

variable {n : ℕ} {M N F : Type} [AddCommGroup M] [AddCommGroup N]
variable {f : List Bool → M} [FunLike F M N] [AddMonoidHomClass F M N]

lemma Wave.map (h : Wave n f) (g : F) : Wave n (fun w => g (f w)) where
  length w hw := by rw [h.length _ hw, map_zero]
  primitive u v hu hv := by rw [← map_shuffleSum, h.primitive u v hu hv, map_zero]
  stuffle u v hu hv hc := by
    rw [← map_ss (fun w => f (spell w)), h.stuffle u v hu hv hc, map_zero]
  ly w hw := by rw [h.ly w hw, map_zero]

lemma Wave.inj (g : F) (hi : Function.Injective g)
    (h : Wave n (fun w => g (f w))) : Wave n f where
  length w hw := hi (by rw [map_zero]; exact h.length w hw)
  primitive u v hu hv := hi (by rw [map_zero, map_shuffleSum]; exact h.primitive u v hu hv)
  stuffle u v hu hv hc := hi (by rw [map_zero, map_ss]; exact h.stuffle u v hu hv hc)
  ly w hw := hi (by rw [map_zero]; exact h.ly w hw)

lemma Wave.reduce_int {k : Type} [Field k] [CharP k 2] [Infinite k]
    (obs : Observation) (hn : 2 ≤ n) {f : List Bool → ℤ} (h : Wave n f) (w) :
    (f w : k) = 0 := by
  obtain ⟨P,rfl⟩ : ∃ P : T ℤ Bool, P.get = f := by
    exact ⟨equiv.symm (Finsupp.ofSupportFinite f ((Hoffman.length_eq_finite Bool n).subset
      (fun v hv => not_not.mp (fun ne => Function.mem_support.mp hv (h.length v ne))))), rfl⟩
  have hp : Prim P := h.primitive
  have hlie := hp.lie (h.length _ (by simp; omega))
  let g := Int.castRingHom k
  have he : (base g P).get = (fun w => g (P w)) := funext (coeff_base g P)
  have hz := obs k (base g P) n hn (by rw [he]; exact h.map g) (hlie.change_base g)
  exact (congrFun he w).symm.trans (by rw [hz]; rfl)

lemma Wave.zero [IsAddTorsionFree M] (obs : Observation) (hn : 2 ≤ n) (h : Wave n f) (w) :
    f w = 0 := by
  have hfin : (Set.range f).Finite := by
    refine (((Hoffman.length_eq_finite Bool n).image f).insert 0).subset ?_
    rintro _ ⟨v,rfl⟩
    by_cases hv : v.length = n
    · exact Or.inr ⟨_, hv, rfl⟩
    · exact Or.inl (h.length _ hv)
  let U := Submodule.span ℤ (Set.range f)
  let s (v) : U := ⟨f v, Submodule.subset_span ⟨_,rfl⟩⟩
  have hs : Wave n s := Wave.inj U.subtype Subtype.val_injective h
  have : Module.Finite ℤ U := Module.Finite.iff_fg.mpr (Submodule.fg_span hfin)
  by_contra! hw
  have : Nontrivial U := ⟨s w, 0, fun e => hw (congrArg Subtype.val e)⟩
  let b := Module.Free.chooseBasis ℤ U
  let i := Classical.arbitrary (Module.Free.ChooseBasisIndex ℤ U)
  let k := AlgebraicClosure (ZMod 2)
  let φ : U →ₗ[ℤ] k := ((Int.castRingHom k).toAddMonoidHom.toIntLinearMap).comp (b.coord i)
  have hφ (v) : φ (s v) = 0 := (hs.map (b.coord i)).reduce_int obs hn v
  have hi : φ (b i) = 0 := by
    have : U ≤ φ.ker.map U.subtype :=
      Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact ⟨_, hφ v, rfl⟩)
    obtain ⟨x,hx,e⟩ := this (b i).prop
    exact Subtype.ext e ▸ (show φ x = 0 from hx)
  change (↑(b.coord i (b i)) : k) = 0 at hi
  simp at hi

theorem descent (obs : Observation) : Generation := by
  intro K _ _ reg hr m B hB hy
  let U := B.toSubmodule
  intro i hi
  generalize he : (spell i.val).length = n at hi
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases ei : i.val = []
    · obtain rfl : i = unitIndex := Subtype.ext ei
      exact one_mem _
    have hn : 2 ≤ n := by
      rw [← he]
      obtain ⟨_|⟨(_|_),_⟩, h⟩ := i
      · contradiction
      · simp at h
      · simp; omega
    have low (w : List Bool) (hw : w.length < n) : regAll K (word K w) ∈ B :=
      grade_Z_le w.length U (fun j hj => ih _ hw j hj (hw.le.trans hi)) (regAll_grade K w)
    let f (w) := if w.length = n then U.mkQ (regAll K (word K w)) else 0
    suffices h : Wave n f by
      have : IsAddTorsionFree (_ ⧸ U) := .of_isTorsionFree K _
      have hz := h.zero obs hn (spell i.val)
      simp only [f, he, ite_true, regAll_Z] at hz
      exact (Submodule.Quotient.mk_eq_zero U).mp hz
    refine ⟨fun w hw => ite_eq_right hw, ?_, ?_, ?_⟩
    · intro u v hu hv
      by_cases e : u.length + v.length = n
      · rw [shuffleSum_congr (g := fun w => U.mkQ (regAll K (word K w)))
              (fun w hw => ite_eq_left ((length_of_mem_shuffles hw).trans e))]
        rw [← map_shuffleSum, ← map_shuffleSum, ← H.word_mul, map_mul]
        have := List.length_pos_iff.2 hu
        have := List.length_pos_iff.2 hv
        exact (Submodule.Quotient.mk_eq_zero U).mpr (B.mul_mem (low u (by omega)) (low v (by omega)))
      · exact (shuffleSum_congr (fun w hw => ite_eq_right (by rw [length_of_mem_shuffles hw]; exact e))).trans
          (shuffleSum_zero ..)
    · intro u v hu hv hc
      by_cases e : (spell u).length + (spell v).length = n
      · have he' (w) (hw : w ∈ stuffle u v) : f (spell w) = U.mkQ (reg (Y K w)) := by
          simp [f, stuffle_length hw, e, regAll_Y K hr]
        rw [ss_congr he', ← map_ss, ← map_ss]
        refine (Submodule.Quotient.mk_eq_zero U).mpr ?_
        have h := hB u ⟨v,hc⟩
        change reg (Y K u * Y K v - ss (Y K) u v) ∈ B at h
        rw [map_sub, map_mul, ← regAll_Y K hr, ← regAll_Y K hr] at h
        have : 0 < (spell u).length := by simp [List.length_pos_iff, hu]
        have : 0 < (spell v).length := by simp [List.length_pos_iff, hv]
        have m' := B.mul_mem (low (spell u) (by omega)) (low (spell v) (by omega))
        simpa only [sub_sub_cancel] using U.sub_mem m' h
      · exact ss_zero _ (fun w hw => ite_eq_right (by rw [stuffle_length hw]; exact e))
    · intro w hw
      simp only [f, length_spell_coded, regAll_Z]
      split
      · exact (Submodule.Quotient.mk_eq_zero U).mpr (hy w hw (by omega))
      · rfl

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
