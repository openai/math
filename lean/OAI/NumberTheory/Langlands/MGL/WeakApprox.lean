module

public import OAI.NumberTheory.Langlands.MGL.Concrete
import OAI.NumberTheory.Langlands.Place.Approximation
import Mathlib.Analysis.Matrix.Normed

/-! Weak approximation in GL. -/

public section

namespace OAI.NumberTheory.Langlands.MGL

open Matrix _root_.Topology
open scoped Matrix.Norms.Operator

variable (n : ℕ) {F ι : Type} [Field F] [NumberField F] [Finite ι]
  (v : ι → Place F)

private lemma matrix_dense (hv : Function.Injective v) :
    DenseRange (fun g : Matrix (Fin n) (Fin n) F =>
      fun i => g.map (algebraMap F (v i).Comp)) := by
  let f (g : Fin n → Fin n → Π i, (v i).Comp) (i) : Matrix (Fin n) (Fin n) (v i).Comp :=
    of fun a b => g a b i
  have : Function.Surjective f := fun x => ⟨fun a b i => x i a b, rfl⟩
  exact this.denseRange.comp (.piMap fun _ => .piMap fun _ => Place.denseRange_pi v hv)
    (continuous_pi fun i => continuous_matrix fun _ _ => by simp [f]; fun_prop)

lemma glVal_open {ι L : Type} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField L] [CompleteSpace L] :
    IsOpenEmbedding (fun x : GL ι L => x.val) := by
  let : CompleteSpace (Matrix ι ι L) := FiniteDimensional.complete L _
  exact Units.isOpenEmbedding_val

lemma dense_eval_rat (hv : Function.Injective v) :
    DenseRange (fun g : MGL n F => fun i => eval (v i) (rat g)) := by
  have he : IsOpenEmbedding (fun g : Π i, MGL n (v i).Comp => fun i => (g i).val) :=
    .piMap fun _ => glVal_open
  refine ((matrix_dense n v hv).preimage he.isOpenMap).mono ?_
  rintro g ⟨x, hx⟩
  cases isEmpty_or_nonempty ι
  · exact ⟨1, Subsingleton.elim ..⟩
  rename_i h
  obtain ⟨i⟩ := h
  have hd : x.det ≠ 0 := by
    have e : (algebraMap F _).mapMatrix x = (g i).val := congrFun hx i
    intro hz
    apply (GeneralLinearGroup.det (g i)).ne_zero
    change (g i).val.det = 0
    rw [← e, ← RingHom.map_det, hz, map_zero]
  exact ⟨.mkOfDetNeZero _ hd, funext fun i => Units.ext (congrFun hx i)⟩

variable (F)

lemma dense_arch_rat : DenseRange (fun g : MGL n F => arch (rat g)) :=
  dense_eval_rat n Place.infinite fun _ _ => Place.infinite.inj

lemma dense_prime_rat (p : Nat.Primes) :
    DenseRange (fun g : MGL n F => primePart p (rat g)) :=
  dense_eval_rat n _ fun _ _ h => Subtype.ext (Place.finite.inj h)

end OAI.NumberTheory.Langlands.MGL
