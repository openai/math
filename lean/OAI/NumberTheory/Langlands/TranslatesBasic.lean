module

public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Frobenius functions: closures and characters
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter

variable {F k : Type} [Field F] [NumberField F] [Field k] {f h : AbsGal F → k}

/-- For central `f`, vanishing of inertia action on the translate representation
is equivalent to `f` itself being right-invariant under inertia. -/
theorem FiniteTranslates.unramifiedAt_iff (hf : FiniteTranslates f)
    (hc : ∀ x y, f (x * y) = f (y * x)) (v : FinPlace F) :
    (translateRep hf).UnramifiedAt v ↔
    ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, f (g * v.loc.galMap i) = f g :=
  forall_congr' fun i => forall_congr' fun _ => hf.mem_ker_iff hc (v.loc.galMap i)

namespace FrobeniusFunction

variable [TopologicalSpace k]

theorem unramifiedAt_iff (hf : FrobeniusFunction f) (v : FinPlace F) :
    (translateRep hf.finite).UnramifiedAt v ↔
    ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, f (g * v.loc.galMap i) = f g :=
  hf.finite.unramifiedAt_iff hf.central v

theorem invariant (hf : FrobeniusFunction f) :
    ∀ᶠ v : FinPlace F in cofinite,
      ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, f (g * v.loc.galMap i) = f g :=
  hf.finitelyRamified.mono fun v => (hf.unramifiedAt_iff v).mp

theorem of_invariant (hc : Continuous f) (hz : ∀ x y, f (x * y) = f (y * x))
    (hf : FiniteTranslates f)
    (hi : ∀ᶠ v : FinPlace F in cofinite,
      ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, f (g * v.loc.galMap i) = f g) :
    FrobeniusFunction f :=
  ⟨hc, hz, hf, hi.mono fun v => (hf.unramifiedAt_iff hz v).mpr⟩

theorem zero : FrobeniusFunction (0 : AbsGal F → k) :=
  of_invariant continuous_const (fun _ _ => rfl) .zero
    (Eventually.of_forall fun _ _ _ _ => rfl)

theorem map (hf : FrobeniusFunction f) {l : Type} [Field l] [TopologicalSpace l]
    (j : k →+* l) (hj : Continuous j) :
    FrobeniusFunction (fun g => j (f g)) :=
  of_invariant (hj.comp hf.continuous) (fun x y => congrArg j (hf.central x y))
    (hf.finite.map j)
    (hf.invariant.mono fun _ hv i hi g => congrArg j (hv i hi g))

variable [IsTopologicalRing k]

theorem isContinuous (hf : FrobeniusFunction f) :
    (translateRep hf.finite).IsContinuous :=
  hf.finite.isContinuous_iff.mpr hf.continuous

theorem add (hf : FrobeniusFunction f) (hh : FrobeniusFunction h) :
    FrobeniusFunction (f + h) :=
  of_invariant (hf.continuous.add hh.continuous)
    (fun x y => congrArg₂ (· + ·) (hf.central x y) (hh.central x y))
    (hf.finite.add hh.finite)
    ((hf.invariant.and hh.invariant).mono fun _ hv i hi g =>
      congrArg₂ (· + ·) (hv.1 i hi g) (hv.2 i hi g))

theorem sum {ι : Type*} {s : Finset ι} {g : ι → AbsGal F → k}
    (h : ∀ i ∈ s, FrobeniusFunction (g i)) :
    FrobeniusFunction (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem smul (hf : FrobeniusFunction f) (c : k) : FrobeniusFunction (c • f) :=
  of_invariant (continuous_const.mul hf.continuous)
    (fun x y => congrArg (c * ·) (hf.central x y))
    (hf.finite.smul c)
    (hf.invariant.mono fun _ hv i hi g => congrArg (c * ·) (hv i hi g))

theorem of_char {X : FRep k (AbsGal F)}
    (hc : X.IsContinuous) (hr : X.FinitelyRamified) :
    FrobeniusFunction X.char := by
  apply of_invariant hc.continuous_char X.char_mul_comm X.finiteTranslates_char
  apply hr.mono
  intro v hv i hi g
  have e : X.ρ (v.loc.galMap i) = 1 := hv i hi
  simp only [FRep.char, map_mul, e, mul_one]

theorem twist (hf : FrobeniusFunction f) (χ : AbsGal F →* k)
    (hχ : FrobeniusFunction (⇑χ)) :
    FrobeniusFunction (fun g => χ g * f g) :=
  of_invariant (hχ.continuous.mul hf.continuous)
    (fun x y => congrArg₂ (· * ·) (hχ.central x y) (hf.central x y))
    (hf.finite.twist χ)
    ((hχ.invariant.and hf.invariant).mono fun _ hv i hi g =>
      congrArg₂ (· * ·) (hv.1 i hi g) (hv.2 i hi g))

end FrobeniusFunction

end OAI.NumberTheory.Langlands
