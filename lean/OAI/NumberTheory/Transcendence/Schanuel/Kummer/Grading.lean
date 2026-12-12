module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix
public import OAI.NumberTheory.Transcendence.Schanuel.Kummer.Displacement
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Scalar Kummer displacement and letter-grading

`GM.Galois` computes affine transformations in level 1 on Gₘ, using
aligned endpoints and bases of paths. Here: analogous calculation on
path representatives, without alignment or rational endpoints, for
an arbitrary unit (later the pole coordinates). Plus diagonal consequence
for conjugation matrices in higher degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Kummer

open Curves Matrix Complex

variable {A : Type} [CommRing A] [Algebra ℚ A]
variable {x y z x' y' : Sol (algebraMap ℚ ℂ) A}

def code (n : ℕ) (ℓ : ℂ) (w : ℤ_[2]) : ℂ :=
  exp (ℓ / 2^n) * tateChar (2^n) (PadicInt.toZModPow n w)

/-- On nth roots, transport is exponential to ℓ + τw (formal). -/
structure Turns (t : A) (p : ProPath x y) (ℓ : ℂ) (w : ℤ_[2]) : Prop where
  unit : IsUnit t
  val : exp ℓ = y t / x t
  move (n : ℕ) (B : FinEt ℚ A) (r : B)
    (hr : r ^ (2^n : ℕ) = algebraMap A B t) (u : B.Fiber x) :
    B.tr p u r = u r * code n ℓ w

lemma code_add (n : ℕ) (ℓ ℓ' : ℂ) (w w' : ℤ_[2]) :
    code n (ℓ+ℓ') (w+w') = code n ℓ w * code n ℓ' w' := by
  rw [code, add_div, exp_add, map_add, AddChar.map_add_eq_mul, code, code]
  change _ * (_ * _ : ℂ) = _
  exact mul_mul_mul_comm ..

lemma code_zero (n : ℕ) : code n 0 0 = 1 := by simp [code]

variable {t : A} {p : ProPath x y} {ℓ ℓ' : ℂ} {w w' : ℤ_[2]}

lemma Turns.trans {q : ProPath y z} (h : Turns t p ℓ w) (h' : Turns t q ℓ' w') :
    Turns t (p.trans q) (ℓ+ℓ') (w+w') where
  unit := h.unit
  val := by rw [exp_add, h.val, h'.val, mul_comm, div_mul_div_cancel₀ (h.unit.map y).ne_zero]
  move _ _ _ hr _ := by
    rw [FinEt.tr_trans, h'.move _ _ _ hr, h.move _ _ _ hr, mul_assoc, code_add]

lemma Turns.symm (h : Turns t p ℓ w) : Turns t p.symm (-ℓ) (-w) where
  unit := h.unit
  val := by rw [exp_neg, h.val, inv_div]
  move n B r hr u := by
    rw [FinEt.tr_symm]
    nth_rw 2 [← (B.tr p).apply_symm_apply u]
    rw [h.move _ _ _ hr, mul_assoc, ← code_add, add_neg_cancel, add_neg_cancel, code_zero,
      mul_one]

lemma Turns.transfer {m : ℤ} (h : Turns t p (ℓ + (2*Real.pi*I)*m) 0) : Turns t p ℓ m where
  unit := h.unit
  val := by rw [← h.val, exp_add, mul_comm _ (m : ℂ), exp_int_mul]; simp
  move _ _ _ hr _ := by
    rw [h.move _ _ _ hr, code, code, map_zero, map_intCast, coe_tateChar_intCast]
    simp [add_div, exp_add]

lemma Turns.extend (ht : IsUnit t) (f : ProPath x y → ℤ_[2]) (hf : Continuous f)
    (h : ∀ p : πpath x y, Turns t (.of p) ℓ (f (.of p))) (p : ProPath x y) :
    Turns t p ℓ (f p) where
  unit := ht
  val := by
    induction p using ProPath.induction with
    | closed => exact isClosed_const
    | of p => exact (h p).val
  move n B r hr u := by
    induction p using ProPath.induction with
    | of p => exact (h p).move n B r hr u
    | closed =>
      refine isClosed_eq (((B.lc x y u).comp (fun v => v r)).continuous)
        (continuous_const.mul <| continuous_const.mul <|
          (continuous_of_discreteTopology (f := fun a => (tateChar (2^n) a : ℂ))).comp ?_)
      exact (PadicInt.continuous_toZModPow n).comp hf

private lemma one_sheet (ht : IsUnit t) (x : Sol (algebraMap ℚ ℂ) A) (n : ℕ) :
    ∃ (B : FinEt ℚ A) (r : B) (_ : B.Fiber x),
      r ^ (2^n : ℕ) = algebraMap A B t ∧ IsUnit r := by
  have ht' : IsUnit ((2^n : ℕ) : A) := by
    rw [← map_natCast (algebraMap ℚ A)]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).map _
  let E : EtRoot A := ⟨2^n, by positivity, t, ht, ht'⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x t) (n := 2^n) (by positivity)
  refine ⟨FinEt.of ℚ A E.Alg, E.root, E.lift _ z hz, E.root_pow, ?_⟩
  change IsUnit E.root
  exact (isUnit_pow_iff E.ne).mp (by rw [E.root_pow]; exact E.t_unit.map _)

lemma Turns.galois {σ : Gal(ℂ/ℚ)} {q : ProPath x' y'}
    (h : Turns t p ℓ w) (h' : Turns t q ℓ' w') (e : p.GalRel σ q) :
    w' = (χ σ).val * w + shift σ ℓ ℓ' := by
  have val : σ (exp ℓ) = exp ℓ' := by
    rw [h.val, h'.val, map_div₀, e.source, e.target]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨B,r,u,hr,unit⟩ := one_sheet h.unit x n
  have tr := e.tr B (.conj σ e.source u) r
  erw [h.move _ _ _ hr, h'.move _ _ _ hr, Sol.conj_apply, map_mul] at tr
  have tt := (mul_left_cancel₀ ((unit.map u).map σ).ne_zero tr).symm
  rw [code, code, map_mul, shift_spec val, χ_spec, mul_assoc] at tt
  apply injective_tateChar
  rw [add_comm, map_add, map_mul, AddChar.map_add_eq_mul]
  exact Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) tt)

lemma Turns.of_log (ht : IsUnit t) (γ : Path x y) (l : unitInterval → ℂ)
    (hc : Continuous l) (hl : ∀ s, exp (l s - l 0) = γ s t / x t) :
    Turns t (.of (.mk γ)) (l 1 - l 0) 0 where
  unit := ht
  val := by rw [hl, γ.target]
  move n B r hr u := by
    let cov := (B.proj_finCovering (algebraMap ℚ ℂ)).covering
    let e := cov.liftPath γ (B.point u) (γ.source.trans (B.proj_point u).symm)
    have base : e 0 r = u r := by simp [e, IsCoveringMap.liftPath_zero]
    have endpt : B.tr (.of (.mk γ)) u r = e 1 r := by
      rw [FinEt.tr, PathAction.proAct_of]; rfl
    have lift (s) : (e s r) ^ (2^n : ℕ) = γ s t := by
      rw [← map_pow, hr]
      exact congrArg (fun a => a t) (congrFun (cov.liftPath_lifts γ _ _) s)
    have ne (s) : e s r ≠ 0 := by
      intro eq
      apply (ht.map (γ s)).ne_zero
      rw [← lift, eq, zero_pow (by positivity)]
    let f (s) : {z : ℂ // z ≠ 0} := ⟨e s r, ne s⟩
    let g (s) : {z : ℂ // z ≠ 0} := ⟨e 0 r * exp ((l s - l 0) / 2^n),
      mul_ne_zero (ne _) (exp_ne_zero _)⟩
    have fg : f = g := by
      apply (isCoveringMap_npow (2^n) (NeZero.ne ((2^n : ℕ) : ℂ))).eq_of_comp_eq _ _ _ 0
      · simp [f,g]
      · exact ((Sol.continuous_apply _).comp e.continuous).subtype_mk _
      · unfold g; fun_prop
      funext s
      apply Subtype.ext
      dsimp [f,g]
      rw [lift, mul_pow, lift, γ.source, ← exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ (NeZero.ne (2^n : ℂ)), hl, mul_div_cancel₀ _ (ht.map x).ne_zero]
    rw [endpt]
    simpa [f,g,base,code] using congrArg Subtype.val (congrFun fg 1)

variable {α : Type} {b : PathBasis (Sol (algebraMap ℚ ℂ) A) α} {u : α → A}

/-- Standard residues on all loops. -/
def Standard (b : PathBasis (Sol (algebraMap ℚ ℂ) A) α) (u : α → A) : Prop :=
  ∀ {x} (p : ProPath x x) (i), Turns (u i) p 0 (b.proBetti ℤ_[2] 1 p [i])

lemma Standard.diagonal [Finite α] [DecidableEq α] [SmoothCurve ℚ A] [ProGalois]
    (h : Standard b u) {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (n : ℕ) (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    (GeneralLinearGroup.map (ZHat.proj two)
      (b.galMatrix n b x y x' y' σ)).val v w =
      if v = w then (χ σ).val ^ w.val.length else 0 := by
  rw [b.map_galMatrix_eq _ _ (ZHat.continuous_proj _) hx hy, PathBasis.proPushGL_val,
    PathBasis.proPush]
  apply b.tri_lift _ _ _ _ v w he
  intro hn i j
  rw [PathBasis.firstMatrix, Matrix.of_apply, PathBasis.proPull_app]
  let p := ProPath.of (b.gen x j)
  let q := (ProPathMap.gal σ hx.base).map p
  change b.proBetti ℤ_[2] n q [i] = _
  have less : Bound.fin 1 ≤ .fin n := by simpa
  have e : p.GalRel σ q := ProPath.galRel ..
  rw [← Series.trunc_apply less _ (by simp), b.trunc_proBetti, (h p i).galois (h q i) e]
  simp [p, Series.X_apply, eq_comm, mul_ite]
  congr 1

end OAI.NumberTheory.Transcendence.Schanuel.Kummer
