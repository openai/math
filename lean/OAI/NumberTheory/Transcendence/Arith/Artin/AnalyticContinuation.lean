module

public import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticEuler
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGalois
public import OAI.NumberTheory.Transcendence.Arith.Artin.ComplexSpec
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalMatch
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

/-!
# Meromorphic continuation via Brauer induction

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter Set
open scoped Classical Topology

namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open Euler

lemma near_two : ∀ᶠ s : ℂ in 𝓝[≠] 2, 1 < s.re :=
  mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num)))

variable {A B S}

namespace IsComplexL

variable {f g : ℂ → ℂ}

lemma hasProd (h : A.IsComplexL S f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (factors A S s) (f s) := h.euler _ hs

lemma unique (h : A.IsComplexL S f) (h' : A.IsComplexL S g) : f = g :=
  Thesis.meroNF_ext h.nf h'.nf (near_two.mono fun _ hs => (h.hasProd hs).unique (h'.hasProd hs))

lemma congr (h : A.IsComplexL S f) (e : A.character = B.character) :
    B.IsComplexL S f where
  nf := h.nf
  euler s hs := by
    change HasProd (factors B S s) _
    rw [← (isMultiplicative_factors S s).congr e]
    exact h.hasProd hs

lemma ind (V : Artin qbar (GK L)) (e : K ≤ L) (h : V.IsComplexL (overPlaces (inc e) S) f) :
    (V.ind e).IsComplexL S f where
  nf := h.nf
  euler s hs := factors_hasProd_ind S e V s _ (h.hasProd hs)


lemma null (S : Finset (FinPlace K)) : (Artin.null qbar (GK K)).IsComplexL S 1 where
  nf := fun _ _ => analyticAt_const.meromorphicNFAt
  euler s _ := by
    change HasProd (factors _ S s) _
    rw [(isMultiplicative_factors S s).base]
    exact hasProd_one

variable (S)

lemma char [Thesis.LTheory.{0}] [CFT.Reciprocity] {χ : CFT.GalChar K} {ψ : CFT.Hecke K}
    (h : CFT.Match χ ψ) :
    χ.toArtin.IsComplexL S (ψ.L S) where
  nf := ψ.L_meromorphicNFOn S
  euler s hs := by
    simpa only [eulerDen_char, CFT.Hecke.eulerDen, h.euler_eq_atPrime] using ψ.L_hasProd S hs

end IsComplexL

namespace Euler

variable (A S)

def HasContinuation : Prop :=
  ∃ f, A.IsComplexL S f ∧ ∀ s : ℂ, 1 < s.re → f s ≠ 0

variable {A S}

lemma analytic_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicNFAt f s) (hne : f s ≠ 0) :
    AnalyticAt ℂ f s :=
  h.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (h.meromorphicOrderAt_eq_zero_iff.mpr hne).ge

lemma continuation_of_mero (f : ℂ → ℂ) (hm : MeromorphicOn f univ)
    (hf : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ HasProd (factors A S s) (f s) ∧ f s ≠ 0) :
    HasContinuation A S := by
  let g := toMeromorphicNFOn f univ
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..

  have he (s : ℂ) (hs : 1 < s.re) : g s = f s :=
    Thesis.mero_eval (hg trivial) (hf s hs).1.meromorphicNFAt
      (hm.toMeromorphicNFOn_eq_self_on_nhdsNE trivial)
  exact ⟨g,⟨hg,fun s hs => by rw [he s hs]; exact (hf s hs).2.1⟩,
    fun s hs => by rw [he s hs]; exact (hf s hs).2.2⟩

lemma prop_continuation (S : Finset (FinPlace K)) :
    TwoOfThree (fun A => HasContinuation A S) where
  base := ⟨1,IsComplexL.null S,fun _ _ => one_ne_zero⟩
  congr e := ⟨fun ⟨f,h,h'⟩ => ⟨f,h.congr e,h'⟩, fun ⟨f,h,h'⟩ => ⟨f,h.congr e.symm,h'⟩⟩
  iff_right := by
    rintro A B ⟨f,hf,hn⟩
    constructor <;> rintro ⟨g,hg,hm⟩
    · exact continuation_of_mero (g/f) (hg.nf.meromorphicOn.div hf.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hg.nf trivial) (hm s hs)).div
          (analytic_of_ne_zero (hf.nf trivial) (hn s hs)) (hn s hs),
          hasProd_of_prod (hf.hasProd hs) (hn s hs) (hg.hasProd hs),
          div_ne_zero (hm s hs) (hn s hs)⟩)
    · exact continuation_of_mero (f*g) (hf.nf.meromorphicOn.mul hg.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hf.nf trivial) (hn s hs)).mul
          (analytic_of_ne_zero (hg.nf trivial) (hm s hs)),
          hasProd_prod (hf.hasProd hs) (hg.hasProd hs),
          mul_ne_zero (hn s hs) (hm s hs)⟩)

variable [Thesis.LTheory.{0}] [CFT.Reciprocity] (A S)

theorem continuation : A.IsComplexL S (A.complexL S) ∧ ∀ s : ℂ, 1 < s.re → A.complexL S s ≠ 0 := by
  have hc : HasContinuation A S := (prop_continuation S).brauer A fun L _ e χ =>
    ⟨_, IsComplexL.ind _ e (IsComplexL.char _ χ.match_hecke), fun _ hs => χ.hecke.L_ne_zero _ hs⟩
  obtain ⟨f,hf,hn⟩ := hc
  have h : A.IsComplexL S (A.complexL S) := Classical.epsilon_spec ⟨f,hf⟩
  rw [h.unique hf]
  exact ⟨hf,hn⟩

theorem theory : ComplexTheory where
  atField K _ := {
    frob := Arith.arithFrobAt_spec K
    poly := fun A _ _ _ _ hg => ⟨_,A.localPoly_finPlace hg⟩
    rank := fun A => A.localRank_finPlace
    spec := fun A S _ =>
      ⟨fun h => h.unique (continuation A S).1, fun e => e.symm ▸ (continuation A S).1⟩
    ne := fun A S => (continuation A S).2
    den_ne := eulerDen_ne
  }

end Euler

end Artin

end OAI.NumberTheory.Transcendence
