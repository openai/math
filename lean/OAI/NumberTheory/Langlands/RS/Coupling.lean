module

public import OAI.NumberTheory.Langlands.RS.WeakAlgebra
public import OAI.NumberTheory.Langlands.RS.PacketFactor
import OAI.NumberTheory.Langlands.RS.Factored.FactoredTilde

/-!
# Couple local and global integral theories

We apply the abstract analytic results at a configuration of local tests
and a factored Whittaker system realizing them. No specific archimedean or
nonarchimedean representation classification data are mentioned here.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F] {m : ℕ}
variable (b : Balanced)

/-- Unramified matching including growth. No condition at any finite number of places. -/
def MatchesAlmost
    (w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ)
    (w' : ∀ v : Place F, MGL m v.Comp → ℂ)
    (Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ)
    (D : EulerData F) : Prop :=
  ∀ᶠ S in atTop, MatchesAway b w w' Φ S (D.omit S)

section

variable {b}
    {w u : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ}
    {w' u' : ∀ v : Place F, MGL m v.Comp → ℂ}
    {Φ Ψ : ∀ v : Place F, (Fin m → v.Comp) → ℂ}
    {D : EulerData F}

theorem MatchesAway.congr {S} (h : MatchesAway b w w' Φ S D)
    (he : ∀ v ∉ Place.withInfinite S, u v = w v ∧ u' v = w' v ∧ Ψ v = Φ v) :
    MatchesAway b u u' Ψ S D := by
  refine ⟨h.growth,h.empty,?_⟩
  filter_upwards [h.value] with _ h v hv
  obtain ⟨h₁,h₂,h₃⟩ := he (.finite v) (by simpa using hv)
  rw [h₁,h₂,h₃]
  exact h v hv

end

/-- Cancellation of local scalar signs by evaluating at the global negative identity. -/
theorem cancel_signs
    {W : MGL m (Adele F) → ℂ}
    {w : ∀ v : Place F, MGL m v.Comp → ℂ}
    {c : ℂ} (hw : Factored W w c)
    (hn : W 1 ≠ 0)
    (hg : W (-1) = W 1)
    {sg : Place F → ℂˣ} (hl : ∀ v, w v (-1) = sg v * w v 1) :
    ∀ᶠ T : Finset (Place F) in atTop, ∏ v ∈ T, sg v = 1 := by
  have he (g) : ∀ᶠ T : Finset (Place F) in atTop,
      W g = c * ∏ v ∈ T, w v (eval v g) := by
    have hf : (Function.mulSupport (fun v => w v (eval v g))).Finite := hw.eventually g
    filter_upwards [eventually_ge_atTop hf.toFinset] with T hT
    rw [hw.eq, finprod_eq_prod_of_mulSupport_subset _ (s := T)]
    exact fun v hv => hT (hf.mem_toFinset.mpr hv)
  have hev (v : Place F) : eval v (-1 : MGL m (Adele F)) = -1 := by
    ext i j
    rw [val_eval_apply]
    simp [Matrix.one_apply]
    split <;> simp
  filter_upwards [he 1, he (-1)] with T h1 h2
  simp_rw [map_one] at h1
  simp_rw [hev, hl, Finset.prod_mul_distrib] at h2
  apply Units.ext
  trans ∏ v ∈ T, (sg v : ℂ)
  · exact map_prod (Units.coeHom ℂ) _ _
  rw [Units.val_one]
  apply mul_right_cancel₀ hn
  rw [one_mul]
  nth_rw 1 [h1]
  rw [mul_left_comm, ← h2, hg]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

def Balanced.signed (b : Balanced) (m : ℕ) (sg : ℂˣ) (γ : MerUnits) : MerUnits :=
  MerUnits.const sg ^ (b.rank m - 1) * γ

/-- Local input used for coupling. The sign and test may depend on the Whittaker
functionals. -/
def PairTest (ψ : AddCharacter K)
    (A : Fiber (MGL (b.rank m) K)) (B : Fiber (MGL m K)) (M γ : MerUnits) : Prop :=
  ∀ (L : A.V →L[ℂ] ℂ) (L' : B.V →L[ℂ] ℂ), A.IsWh ψ L → B.IsWh ψ⁻¹ L' →
    L ≠ 0 → L' ≠ 0 →
    ∃ sg : ℂˣ, (∀ y, B.coeff L' y (-1) = sg * B.coeff L' y 1) ∧
      ∀ s : ℂ, ∃ x y Φ, IsLocalSB Φ ∧
        ∃ I : MerUnits, (b = .equal → I.ord s ≤ M.ord s) ∧
          IsFEPair b (unipLocalQ m K) (A.coeff L x) (B.coeff L' y)
            Φ (ψ.fourierVec Φ) (b.signed m sg γ) I

end

variable {b}
  {A : Family (b.rank m) F} {B : Family m F}
  {x₀ : A.Vec} {y₀ : B.Vec}
  {ψ : ∀ v : Place F, AddCharacter v.Comp}

namespace Realization.WhFactors

section

variable {C : Family m F} {z₀ : C.Vec} {W : Realization C}

/-- Local functions. -/
def coeff (l : W.WhFactors ψ z₀) (x : C.Vec) (v : Place F) :
    MGL m v.Comp → ℂ :=
  (C v).coeff (l.L v) (x v)

theorem wh_coeff (l : W.WhFactors ψ z₀) (x) (v) :
    (ψ v).IsWhittaker (l.coeff x v) :=
  (l.isWh v).isWhittaker _

/-- A nonzero value follows from local nonzero functionals and normalization. -/
theorem exists_ne (l : W.WhFactors ψ z₀) :
    ∃ x : C.Vec, (∀ᶠ v in cofinite, x v = z₀ v) ∧ W x 1 ≠ 0 := by
  have hex (v) : ∃ x, l.L v x ≠ 0 ∧ (l.L v (z₀ v) = 1 → x = z₀ v) := by
    by_cases h : l.L v (z₀ v) = 1
    · exact ⟨_,h.symm ▸ one_ne_zero, fun _ => rfl⟩
    · have : ∃ x, l.L v x ≠ 0 := by
        by_contra! hn
        exact l.ne v (by ext x; exact hn x)
      obtain ⟨x,hx⟩ := this
      exact ⟨x,hx, fun h' => (h h').elim⟩
  choose x hn hx using hex
  have hr := l.normalized.mono hx
  refine ⟨x,hr,?_⟩
  rw [(l.factored x hr).eq]
  refine mul_ne_zero l.c_ne (finprod_ne_zero ?_)
  intro v
  rw [map_one, Fiber.coeff, map_one]
  exact hn v

end

variable {W : Realization A} {W' : Realization B}
  (l : W.WhFactors ψ x₀) (l' : W'.WhFactors ψ⁻¹ y₀)
  {Φ₀ : ∀ v : Place F, (Fin m → v.Comp) → ℂ}

-- Local notation for Fourier transform of a tuple
local notation:max "hat " Φ:arg => (fun v => AddCharacter.fourierVec (ψ v) (Φ v))

theorem input {x y} (hx : ∀ᶠ v in cofinite, x v = x₀ v) (hy : ∀ᶠ v in cofinite, y v = y₀ v)
    (hΦ : IsPureSB Φ₀) :
    EulerInput b (W x) (W' y) (l.coeff x) (l'.coeff y) Φ₀ l.c l'.c where
  first := l.factored x hx
  second := l'.factored y hy
  wh v := ⟨ψ v,l.wh_coeff x v,l'.wh_coeff y v⟩
  sb := hΦ

variable [IntegralFactorization F]

/-- Prepare a global test from local tests, cancelling signs, with
transfer of FE and (in equal rank) upper pole bounds from global integral. -/
theorem test (s : ℂ)
    (Htilde : ∀ (v : Place F) (n) (η : AddCharacter v.Comp)
      (w : MGL n v.Comp → ℂ), η.IsWhittaker w → η⁻¹.IsWhittaker (tilde w))
    (hsb : ∀ Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ, IsPureSB Φ → IsPureSB (hat Φ))
    (hneg : ∀ y, W' y (-1) = W' y 1)
    {D : Datum F}
    (htest : ∀ v, PairTest b (ψ v) (A v) (B v) (D.fwd.unarch v) (D.gamma v))
    (h₀ : IsPureSB Φ₀)
    (h₁ : MatchesAlmost b (l.coeff x₀) (l'.coeff y₀) Φ₀ D.fwd)
    (h₂ : MatchesAlmost b (fun v => tilde (l.coeff x₀ v)) (fun v => tilde (l'.coeff y₀ v))
      (hat Φ₀) D.bwd) :
    ∀ᶠ S in atTop, ∃ x y Φ, IsPureSB Φ ∧
      ∀ Z, IsFEPair b (unipAdelQ m F) (W x) (W' y) (Adele.tensor Φ) (Adele.tensor (hat Φ)) 1 Z →
        WeakAt S (D.fwd.omit S) (D.bwd.omit S) D.gamma ∧
          (b = .equal → meromorphicOrderAt Z s ≤ D.fwd.L.ord s) := by
  classical
  choose sg hs tests using fun v =>
    htest v _ _ (l.isWh v) (l'.isWh v) (l.ne v) (l'.ne v)
  choose x y Φ hΦ hf using fun v => tests v s
  let γ (v) := b.signed m (sg v) (D.gamma v)
  have hγ : ∀ᶠ T : Finset (Place F) in atTop, ∏ v ∈ T, γ v = ∏ v ∈ T, D.gamma v := by
    obtain ⟨z,hz,hn⟩ := l'.exists_ne
    filter_upwards [cancel_signs (l'.factored z hz) hn (hneg z) (fun v => hs v _)] with T hT
    simp only [γ, Balanced.signed, Finset.prod_mul_distrib, Finset.prod_pow,
      ← map_prod, hT, map_one, one_pow, one_mul]

  filter_upwards [h₁, h₂, Place.tendsto_withInfinite.eventually hγ]
    with S h₁ h₂ hγ
  let T := Place.withInfinite S
  let X v := if v ∈ T then x v else x₀ v
  let Y v := if v ∈ T then y v else y₀ v
  let P v := if v ∈ T then Φ v else Φ₀ v
  have hev : ∀ᶠ v in cofinite, v ∉ T := T.finite_toSet.compl_mem_cofinite
  have hP : IsPureSB P := by
    refine ⟨?_, ?_⟩
    · intro v
      dsimp only [P]
      split
      · exact hΦ v
      · exact h₀.isLocalSB v
    · filter_upwards [hev, h₀.standard] with v hv he
      exact (ite_eq_right hv).trans he
  have hi := input l l' (x := X) (y := Y)
    (hev.mono (fun _ hv => ite_eq_right hv)) (hev.mono (fun _ hv => ite_eq_right hv)) hP

  refine ⟨X,Y,P,hP,fun Z hZ => ?_⟩
  suffices WeakAt S (D.fwd.omit S) (D.bwd.omit S) γ ∧
      (b = .equal → meromorphicOrderAt Z s ≤ D.fwd.L.ord s) from
    ⟨this.1.congr rfl rfl hγ, this.2⟩
  refine hi.weak (mul_ne_zero l.c_ne l'.c_ne)
    ⟨hi.first.tilde, hi.second.tilde, ?_, hsb _ hP⟩
    (h₁.congr ?_) (h₂.congr ?_) hZ s ?_
  · intro v
    obtain ⟨η,h,h'⟩ := hi.wh v
    exact ⟨η⁻¹,Htilde _ _ _ _ h,Htilde _ _ _ _ h'⟩
  · intro v hv
    simp only [coeff, X, Y, P, ite_eq_right (show v ∉ T from hv), and_self]
  · intro v hv
    simp only [coeff, X, Y, P, ite_eq_right (show v ∉ T from hv), and_self]
  · intro v hv
    simp only [coeff, X, Y, P, ite_eq_left (show v ∈ T from hv)]
    exact hf v

end Realization.WhFactors

end OAI.NumberTheory.Langlands.RS
