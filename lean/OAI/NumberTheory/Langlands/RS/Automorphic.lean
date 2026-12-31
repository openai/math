module

public import OAI.NumberTheory.Langlands.RS.PacketFactor
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
public import OAI.NumberTheory.Langlands.RS.FEAPI

/-!
Automorphic realizations and global Whittaker functional.

`Ready`: moderate split eigenspace with restricted tensor condition
and nonzero Whittaker functional. `Cusp`: also cuspidal with good Whittaker
bounds and purely imaginary split exponent. Given local uniqueness, deduce
factorization from readiness. Also the self pairing, which supplies a
pole at one when the residue pairing and the Fourier row test do not vanish.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open MGL Filter Function

variable {n : ℕ} {F : Type} [Field F] [NumberField F] {A : Family n F}

/-- Rational-invariant automorphic realization. -/
structure Automorphic (A : Family n F) extends Realization A where
  rational (x) (γ) (g) : toFun x (rat γ * g) = toFun x g

namespace Automorphic

instance : CoeFun (Automorphic A) (fun _ => A.Vec → MGL n (Adele F) → ℂ) :=
  ⟨fun r => r.toFun⟩

variable [HaveMirabolic F] (r : Automorphic A) (ψ : AddCharacter (Adele F))

def wh : Realization A where
  toFun x := whittakerCoeff ψ (r x)
  equivariant x g h := by
    rw [← whittakerCoeff_right]
    simp only [r.equivariant]
  add x v y z g := by
    rw [show r (update x v (y + z)) = _ + _ from funext (r.add x v y z),
      HaveMirabolic.coeff_add _ (r.continuous _) (r.rational _) (r.continuous _) (r.rational _)]
    rfl
  smul x v c y g := by
    rw [show r (update x v (c • y)) = c • _ from funext (r.smul x v c y),
      whittakerCoeff_smul]
    rfl
  continuous_update x v :=
    HaveMirabolic.coeff_continuous_family _ (r.continuous_update x v)
      (fun _ => r.rational _)

lemma wh_apply (x) : r.wh ψ x = whittakerCoeff ψ (r x) := rfl

variable {ψ}

lemma whittaker (hψ : ψ.IsGlobal) (x) : ψ.IsWhittaker (r.wh ψ x) :=
  HaveMirabolic.coeff_whittaker hψ (r.continuous _) (r.rational _)

lemma isWh (hψ : ψ.IsGlobal) : (r.wh ψ).IsWh ψ.loc := by
  intro x v u
  let g := MGL.single v u.val
  have hgv : eval v g = u.val := eval_single ..
  have hgw {w} (hw : w ≠ v) : eval w g = 1 := eval_single_of_ne hw _
  have hg : g ∈ unip n (Adele F) := by
    rw [mem_unip]
    refine fun i j hij => DFunLike.ext _ _ fun w => ?_
    change (eval w g).val i j = (eval w (1 : MGL n (Adele F))).val i j
    rw [map_one]
    by_cases hw : w = v
    · subst w
      rw [hgv]
      exact mem_unip.mp u.property hij
    · rw [hgw hw]
  have hs : simpleSum g = Adele.single v (simpleSum u.val) := by
    refine DFunLike.ext _ _ fun w => ?_
    have he : simpleSum (eval w g) = simpleSum g w :=
      simpleSum_map (Adele.eval w).toRingHom g
    rw [← he]
    by_cases hw : w = v
    · subst w
      rw [hgv, Adele.single_same]
    · rw [hgw hw, simpleSum_one, Adele.single_of_ne hw]
  simpa only [mul_one, hs, AddCharacter.whit_apply, AddCharacter.apply_single] using
    (r.whittaker hψ x).eq hg 1

lemma ne_of_wh {x} (h : r.wh ψ x ≠ 0) : r x ≠ 0 := by
  intro hz
  apply h
  rw [wh_apply, hz]
  ext g
  simp [whittakerCoeff]

lemma restricted_wh {vac} (hr : r.Restricted vac) : (r.wh ψ).Restricted vac := by
  intro x g hn
  obtain ⟨g', hg'⟩ := Function.ne_iff.mp (r.ne_of_wh (ψ := ψ) (fun e => hn (congrFun e g)))
  exact hr x g' hg'

lemma factors (hψ : ψ.IsGlobal) {vac} (hr : r.Restricted vac) (hv : A.IsVacuum vac)
    (hn : ∃ x, r.wh ψ x ≠ 0)
    (hu : ∀ v, (A v).WhUnique (ψ.loc v)) :
    Nonempty ((r.wh ψ).WhFactors ψ.loc vac) := by
  apply (r.restricted_wh hr).nonempty_whFactors (r.isWh hψ) hu hv
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, Function.ne_iff.mp hx⟩

variable (ψ)

lemma wh_neg (x) : r.wh ψ x (-1) = r.wh ψ x 1 := by
  rw [wh_apply]
  unfold whittakerCoeff
  congr 1
  funext u
  have e : u.val * (-1) = rat (-1 : MGL n F) * (u.val * 1) := by
    have h : rat (-1 : MGL n F) = -1 := by
      ext i j : 2
      simp [MGL.rat, Matrix.one_apply, apply_ite]
    rw [h]
    ext
    simp
  rw [e, r.rational]

structure Ready (c : ℂ) : Prop where
  moderate (x) : IsModerate (r x)
  eigen (x) : SplitEigen c (r x)
  vacuum : ∃ vac, A.IsVacuum vac ∧ r.Restricted vac
  nonzero : ∃ x, whittakerCoeff ψ (r x) ≠ 0

structure Cusp (c : ℂ) : Prop extends Ready r ψ c where
  cusp (x) : IsCuspidal (r x)
  good (x) : IsGoodWhittaker ψ (whittakerCoeff ψ (r x))
  re : c.re = 0

variable {r ψ} {c : ℂ}

lemma Ready.factors (h : r.Ready ψ c) (hψ : ψ.IsGlobal)
    (hu : ∀ v, (A v).WhUnique (ψ.loc v)) :
    ∃ vac, A.IsVacuum vac ∧ Nonempty ((r.wh ψ).WhFactors ψ.loc vac) := by
  obtain ⟨vac, hv, hr⟩ := h.vacuum
  exact ⟨_, hv, r.factors hψ hr hv h.nonzero hu⟩

variable [HaveGlobalFE F]

open scoped ComplexConjugate

lemma Cusp.self (hn : 0 < n) (hψ : ψ.IsGlobal) (h : r.Cusp ψ c)
    (x) (Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ) (hΦ : IsPureSB Φ)
    (hr : residuePair .equal (r x) (fun g => conj (r x g)) ≠ 0)
    (hn' : Adele.tensor (fun v => (ψ.loc v).fourierVec (Φ v)) 0 ≠ 0) :
    ∃ Z : Mer, IsIntegral .equal (unipAdelQ n F) (r.wh ψ x)
      (fun g => conj (r.wh ψ x g)) (Adele.tensor Φ) Z ∧ Z ∉ Mer.Reg 1 := by
  let f g := conj (r x g)
  have hm : IsModerate f :=
    { continuous := (r.continuous x).star
      rat := fun _ _ => congrArg (starRingEnd ℂ) (r.rational ..)
      bound := by simpa [f] using (h.moderate x).bound }
  have he : SplitEigen (conj c) f := by
    intro t g
    dsimp only [f]
    rw [h.eigen, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have hw : whittakerCoeff ψ⁻¹ f = fun g => conj (r.wh ψ x g) := by
    funext g
    simp only [f, wh_apply, whittakerCoeff, ← integral_conj, map_mul, map_inv₀,
      AddCharacter.whit_inv, AddCharacter.conj_whit]
  obtain ⟨I, hI, -, hp⟩ := HaveGlobalFE.poles hn .equal hψ
    (r.continuous x) (r.rational x) (h.cusp x) (h.good x) hm (h.eigen x) he hΦ
  rw [hw] at hI
  exact ⟨_, hI.1, (hp 1).mpr ⟨hr, .inr ⟨by rw [Complex.add_conj, h.re]; simp, hn'⟩⟩⟩

end Automorphic
end OAI.NumberTheory.Langlands.RS
