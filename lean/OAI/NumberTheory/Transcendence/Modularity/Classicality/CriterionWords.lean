module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Layer
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Series
import OAI.NumberTheory.Transcendence.Exponential.ME.QOver

/-!
# Monomials and integral q-series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

abbrev Series := PowerSeries ℂ

/-- Exponents of E₂, E₄, Δ, and a fourth series. -/
@[ext] structure Word where
  r : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  deriving DecidableEq

namespace Word

def deg (w : Word) : ℕ := w.r + w.s + w.t + w.u

/-- Weight when the fourth variable is Δ^B F. -/
def wt (w : Word) (B : ℕ := 0) : ℕ :=
  2 * w.r + 4 * w.s + 12 * w.t + (2 + 12 * B) * w.u

lemma wt_le (w : Word) (B : ℕ) : w.wt B ≤ (12 + 12 * B) * w.deg := by
  unfold wt deg
  rw [mul_add (12 + _), mul_add (12 + _), mul_add (12 + _)]
  gcongr <;> omega

def eval {R : Type*} [CommMonoid R] (w : Word) (e a d f : R) : R :=
  e^w.r * a^w.s * d^w.t * f^w.u

theorem map_eval {R S T : Type*} [CommMonoid R] [CommMonoid S] [FunLike T R S]
    [MonoidHomClass T R S] (φ : T) (w : Word) (e a d f : R) :
    φ (w.eval e a d f) = w.eval (φ e) (φ a) (φ d) (φ f) := by
  simp [eval]

theorem scale_eval {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (w : Word) (x : ℂ) (B : ℕ) (e a d f : R) :
    w.eval (x^2 • e) (x^4 • a) (x^12 • d) (x^(2+12*B) • f) =
      x^(w.wt B) • w.eval e a d f := by
  simp only [eval, wt, smul_pow, smul_mul_smul_comm, pow_add, pow_mul]

instance : Add Word where
  add w v := ⟨w.r + v.r, w.s + v.s, w.t + v.t, w.u + v.u⟩

instance : Zero Word := ⟨⟨0,0,0,0⟩⟩

lemma deg_add (w v : Word) : (w + v).deg = w.deg + v.deg := by
  change (w.r + v.r) + (w.s + v.s) + (w.t + v.t) + (w.u + v.u) = _
  unfold deg
  omega

theorem eval_add {R : Type*} [CommMonoid R] (w v : Word) (e a d f : R) :
    (w + v).eval e a d f = w.eval e a d f * v.eval e a d f := by
  change e ^ (w.r + v.r) * a ^ (w.s + v.s) * d ^ (w.t + v.t) * f ^ (w.u + v.u) = _
  simp only [eval, pow_add]
  ac_rfl

theorem eval_zero {R : Type*} [CommMonoid R] (e a d f : R) :
    (0 : Word).eval e a d f = 1 := by
  change e^0 * a^0 * d^0 * f^0 = _
  simp

/-- Replace the fourth variable Δ^B F by F. -/
def clear (w : Word) (B : ℕ) : Word := ⟨w.r, w.s, w.t + B*w.u, w.u⟩

theorem clear_injective (B : ℕ) : Function.Injective (fun w : Word => w.clear B) := by
  rintro ⟨⟩ ⟨⟩
  simp_all (config := { contextual := true }) [clear]
  grind

theorem wt_clear (w : Word) (B : ℕ) : (w.clear B).wt 0 = w.wt B := by
  simp only [wt, clear]
  ring

theorem eval_clear {R : Type*} [CommMonoid R] (w : Word) (B : ℕ) (e a d f : R) :
    (w.clear B).eval e a d f = w.eval e a d (d^B * f) := by
  simp [eval, clear, pow_add, pow_mul, mul_pow, mul_assoc]

abbrev Box (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def ofBox {n} (b : Box n) : Word := ⟨b.1, b.2.1, b.2.2.1, b.2.2.2⟩

lemma ofBox_injective (n) : Function.Injective (ofBox (n := n)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩
  simp [ofBox, Fin.ext_iff]

abbrev Limit (n : ℕ) := {w : Word // w.deg ≤ n}

instance finiteLimit (n : ℕ) : Finite (Limit n) := by
  have h : Set.Finite {w : Word | w.deg ≤ n} := by
    refine (Set.finite_range (ofBox (n := n+1))).subset ?_
    intro w hw
    change w.r + w.s + w.t + w.u ≤ n at hw
    exact ⟨(⟨w.r, by omega⟩, ⟨w.s, by omega⟩, ⟨w.t, by omega⟩, ⟨w.u, by omega⟩), rfl⟩
  exact h

instance (n : ℕ) : Fintype (Limit n) := Fintype.ofFinite _

end Word

/-- Series with integer coefficients. -/
def integral : Subring Series := (PowerSeries.map (Int.castRingHom ℂ)).range

theorem mem_integral {f : Series} :
    f ∈ integral ↔ ∀ n, ∃ z : ℤ, (z : ℂ) = f.coeff n := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact ⟨_, (PowerSeries.coeff_map (Int.castRingHom ℂ) n g).symm⟩
  intro h
  choose z hz using h
  refine ⟨PowerSeries.mk z, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact hz n

theorem eval_integral {e a d f} (he : e ∈ integral) (ha : a ∈ integral)
    (hd : d ∈ integral) (hf : f ∈ integral) (w : Word) : w.eval e a d f ∈ integral :=
  mul_mem (mul_mem (mul_mem (pow_mem he _) (pow_mem ha _)) (pow_mem hd _)) (pow_mem hf _)

def qa : Series := qExpansion 1 E₄

def qd : Series := qExpansion 1 discriminant

def qe : Series := qSeries 1 E2

lemma qa_integral : qa ∈ integral := by
  apply mem_integral.mpr
  exact (Exponential.ME.Modular.QOver.iff_coeff E₄).mp
    (Exponential.ME.Modular.QOver.eisen4 (Int.castRingHom ℂ).range)

lemma qd_integral : qd ∈ integral := by
  apply mem_integral.mpr
  exact (Exponential.ME.Modular.QOver.iff_coeff
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mp
    (Exponential.ME.Modular.QOver.discr (Int.castRingHom ℂ).range)

lemma fromHasQ {f : ℍ → ℂ} {a : ℕ → ℂ} (h : HasQ 1 f a) :
    Width 1 f ∧ ∀ n, (qSeries 1 f).coeff n = a n := by
  rw [← Nat.cast_one] at h
  exact ⟨⟨one_pos, _, h⟩, fun n => (coeff_qSeries ..).trans (Q_eq_of_hasQ h one_pos n)⟩

lemma coeff_qe (n : ℕ) :
    qe.coeff n = if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  have h := (fromHasQ Exponential.ME.Modular.sum_E2).2 n
  simpa [qe, Exponential.ME.eisCoeff] using h

lemma qe_integral : qe ∈ integral := by
  refine mem_integral.mpr fun n => ⟨_, ((fromHasQ Exponential.ME.Modular.sum_E2).2 n).symm⟩

abbrev QFunc := ↥(widthAlgebra 1)

theorem qFunc_mod {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Width 1 f ∧ qSeries 1 f = qExpansion 1 f := by
  obtain ⟨h,e⟩ := fromHasQ (Exponential.ME.Modular.sum_modular f)
  exact ⟨h, PowerSeries.ext e⟩

def anE : QFunc := ⟨E2, width_E2⟩

def anA : QFunc := ⟨E₄, (qFunc_mod _).1⟩

def anD : QFunc :=
  ⟨discriminant, (qFunc_mod (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).1⟩

lemma series_anE : seriesHom 1 anE = qe := rfl

lemma series_anA : seriesHom 1 anA = qa := (qFunc_mod _).2

lemma series_anD : seriesHom 1 anD = qd :=
  (qFunc_mod (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).2

def Word.val (w : Word) (f : Series) : Series := w.eval qe qa qd f

theorem val_integral {f} (hf : f ∈ integral) (w : Word) : w.val f ∈ integral :=
  eval_integral qe_integral qa_integral qd_integral hf _

/-- A weight-tagged series. -/
abbrev Tagged := ℕ → Series

def flag (k : ℕ) (f : Series) : Tagged := fun x => (x : ℂ)^k • f

lemma flag_one (k : ℕ) (f : Series) : flag k f 1 = f := by simp [flag]

lemma flag_integral {f} (hf : f ∈ integral) (k x : ℕ) : flag k f x ∈ integral := by
  rw [flag, Algebra.smul_def, map_pow, map_natCast]
  exact mul_mem (pow_mem (natCast_mem _ _) _) hf

def Word.tag (w : Word) (B : ℕ) (f : Series) : Tagged :=
  flag (w.wt B) (w.val f)

lemma Word.tag_eval (w : Word) (B : ℕ) (f : Series) :
    w.tag B f = w.eval (flag 2 qe) (flag 4 qa) (flag 12 qd) (flag (2+12*B) f) := by
  funext x
  exact (Word.scale_eval w (x : ℂ) B qe qa qd f).symm

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
