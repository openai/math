module

public import OAI.NumberTheory.RankCircuits.WTag
import OAI.LinearAlgebra.TensorProduct.Induction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open NumberField
open scoped TensorProduct

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {S : Scene} {p : Nat.Primes} {α : Type}
variable (w : World S p α) (F : Frame S) (U : Set F.M)

lemma oe_signal_eq_sum [Fintype α] [DecidableEq α] (f : α → 𝓞 K) :
    w.M.oe F U (w.signal f) = ∑ a, w.proj F U (Pi.single a 1) ⊗ₜ f a := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  apply Over.ext b
  intro i
  rw [w.M.coord_oe, w.coord_signal, map_sum]
  change w.proj F U _ = _
  simp only [Over.coord_tmul, ← zsmul_eq_mul, mul_comm _ (Int.cast _), ← map_zsmul]
  rw [← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

lemma oe_signal_mul_const [Finite α] (f : α → 𝓞 K) (c : 𝓞 K) :
    w.M.oe F U (w.signal fun a => f a * c)
      = w.M.oe F U (w.signal f) * Over.ofR _ c := by
  classical
  have := Fintype.ofFinite α
  rw [oe_signal_eq_sum, oe_signal_eq_sum, Finset.sum_mul]
  simp [Over.ofR_apply]

variable {w F U} {v : FinEmb K p} {n : ℕ} {f g : α → 𝓞 K}

lemma Tag.mul_const [Finite α] (hf : w.Tag F U v n f) (c : 𝓞 K) :
    w.Tag F U v n (fun a => f a * c) := by
  rw [Tag, oe_signal_mul_const]
  exact Ideal.mul_mem_right _ _ hf

lemma Tag.add (hf : w.Tag F U v n f) (hg : w.Tag F U v n g) :
    w.Tag F U v n (f+g) := by
  rw [Tag, map_add, map_add]
  exact Ideal.add_mem _ hf hg

lemma Tag.sub (hf : w.Tag F U v n f) (hg : w.Tag F U v n g) :
    w.Tag F U v n (f-g) := by
  rw [Tag, map_sub, map_sub]
  exact Ideal.sub_mem _ hf hg

lemma Tag.map [Finite α] (hf : w.Tag F U v n f)
    (ι : K →+* L) (v' : FinEmb L p) (hv : v'.comp ι = v) :
    w.Tag F U v' n (RingOfIntegers.mapRingHom ι ∘ f) := by
  subst v
  let R := W p w.M.A
  let j := RingOfIntegers.mapRingHom ι
  let φ : Over K R →+* Over L R :=
    Over.lift (Over.ofL L) ((Over.ofR _).comp j)
  have tmul (x : R) (a) : φ (x ⊗ₜ a) = x ⊗ₜ j a := by
    dsimp only [φ]
    rw [Over.lift_tmul, RingHom.comp_apply, Over.ofL_mul_ofR]
  have eval (x) : W.branchEval v' 0 (φ x) = W.branchEval (v'.comp ι) 0 x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul => rw [tmul, W.branchEval_tmul, W.branchEval_tmul]; rfl
  have br : (W.branch (v'.comp ι) 0).map φ ≤ W.branch v' 0 :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => (eval x).trans hx)
  have hφ : w.M.oe F U (w.signal (j ∘ f)) = φ (w.M.oe F U (w.signal f)) := by
    classical
    have := Fintype.ofFinite α
    simp only [oe_signal_eq_sum, map_sum, tmul, Function.comp_apply]
  rw [Tag, hφ]
  apply Ideal.pow_right_mono br
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hf

end OAI.NumberTheory.RankCircuits.Spectrum.World
