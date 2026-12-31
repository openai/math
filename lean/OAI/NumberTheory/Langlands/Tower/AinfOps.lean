module

public import OAI.NumberTheory.Langlands.Tower.TiltOps

/-!
# Analytic operations valued in Ainf
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open Langlands

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)}

local notation "F" => Tilt p (Cp p)

namespace AinfFn

variable {T : Tower (Cp p) S} {f g : T.X → AinfC p}

theorem const (a : AinfC p) : T.AinfFn (fun _ => a) := fun _ => .const _

theorem congr (hf : T.AinfFn f) (h : ∀ x, f x = g x) : T.AinfFn g := funext h ▸ hf

theorem digit (hf : T.AinfFn f) (i : ℕ) : T.TiltFn (fun x => ((f x).digit i).val) := by
  apply TiltFn.of_pow i
  exact (hf i).congr (fun x => congrArg Subtype.val ((f x).digit_pow i).symm)

theorem of_digit (hf : ∀ i, T.TiltFn (fun x => ((f x).digit i).val)) : T.AinfFn f := by
  intro i
  exact ((hf i).pow (p^i)).congr (fun x => congrArg Subtype.val ((f x).digit_pow i))

theorem teichmuller {a : T.X → unitBall F} (ha : T.TiltFn (fun x => a x)) :
    T.AinfFn (fun x => WittVector.teichmuller p (a x)) := by
  apply of_digit
  intro i
  simp only [WittVector.teichmuller_digit]
  cases i
  · simpa using ha
  · simpa using (TiltFn.const (T := T) 0)

private def incl (T : Tower (Cp p) S) (x : T.X) : T.tiltAlgebra →+* F :=
  (Pi.evalRingHom (fun _ => F) x).comp T.tiltAlgebra.val.toRingHom

private theorem analytic_iff :
    T.AinfFn f ↔ ∃ a : WittVector p T.tiltAlgebra,
      ∀ x, WittVector.map (incl T x) a = WittVector.map (unitBall F).subtype (f x) := by
  constructor
  · intro h
    exact ⟨WittVector.mk p (fun i => ⟨_, h i⟩), fun x => WittVector.ext (fun _ => rfl)⟩
  · rintro ⟨a, ha⟩ i
    exact TiltFn.congr (a.coeff i).property (fun x => congrArg (WittVector.coeff · i) (ha x))

theorem add (hf : T.AinfFn f) (hg : T.AinfFn g) : T.AinfFn (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := analytic_iff.mp hf
  obtain ⟨b, hb⟩ := analytic_iff.mp hg
  exact analytic_iff.mpr ⟨a+b, fun x => by rw [map_add, map_add, ha, hb]⟩

theorem mul (hf : T.AinfFn f) (hg : T.AinfFn g) : T.AinfFn (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := analytic_iff.mp hf
  obtain ⟨b, hb⟩ := analytic_iff.mp hg
  exact analytic_iff.mpr ⟨a*b, fun x => by rw [map_mul, map_mul, ha, hb]⟩

theorem neg (hf : T.AinfFn f) : T.AinfFn (fun x => -f x) :=
  ((const (-1)).mul hf).congr (fun _ => neg_one_mul _)

theorem sub (hf : T.AinfFn f) (hg : T.AinfFn g) : T.AinfFn (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end AinfFn

def ainfAlgebra (T : Tower (Cp p) S) : Subalgebra (AinfC p) (T.X → AinfC p) where
  carrier := {f | T.AinfFn f}
  algebraMap_mem' := AinfFn.const
  add_mem' := AinfFn.add
  mul_mem' := AinfFn.mul

namespace AinfFn

variable {T : Tower (Cp p) S} {f : T.X → AinfC p}

theorem pow (hf : T.AinfFn f) (k : ℕ) : T.AinfFn (fun x => f x ^ k) :=
  T.ainfAlgebra.pow_mem hf k

theorem sum {ι : Type*} {s : Finset ι} {f : ι → T.X → AinfC p}
    (h : ∀ i ∈ s, T.AinfFn (f i)) : T.AinfFn (fun x => ∑ i ∈ s, f i x) := by
  have hs : T.AinfFn (∑ i ∈ s, f i) := T.ainfAlgebra.sum_mem h
  exact hs.congr fun _ => Finset.sum_apply ..

open Langlands.AG in
theorem frob (hf : T.AinfFn f) (k : ℤ) : T.AinfFn (fun x => (Witt.frob ^ k) (f x)) := by
  intro i
  rw [Witt.frob_zpow]
  simp only [Witt.coeff_congr]
  cases k with
  | ofNat k =>
    simp_rw [Int.ofNat_eq_natCast, zpow_natCast, Witt.pfrobEquiv_pow_apply]
    exact (hf i).pow _
  | negSucc k =>
    rw [zpow_negSucc]
    apply TiltFn.of_pow (k+1)
    refine (hf i).congr (fun x => ?_)
    have h := (pfrobEquiv (unitBall F) p ^ (k+1)).apply_symm_apply ((f x).coeff i)
    rw [Witt.pfrobEquiv_pow_apply] at h
    exact congrArg Subtype.val h.symm

theorem theta_mem (hf : T.AinfFn f) : (fun x => (Ainf.theta p (Cp p) (f x)).val) ∈ T.R := by
  let t := (unitBall (Cp p)).subtype.comp (Ainf.theta p (Cp p))
  change (fun x => t (f x)) ∈ _
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  apply T.closed
  intro ε he
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he hp
  let d x i := WittVector.teichmuller p ((f x).digit i)
  refine ⟨∑ i ∈ Finset.range k, fun x => t (d x i * (p : AinfC p)^i), T.R.sum_mem ?_, fun x => ?_⟩
  · intro i _
    simp only [d, t, map_mul, map_pow, map_natCast, RingHom.comp_apply, Ainf.theta_teichmuller]
    exact T.R.mul_mem (hf.digit i).sharp (T.const_mem _)
  · obtain ⟨w, hw⟩ := (f x).dvd_sub_sum k
    simp only [Finset.sum_apply, d]
    rw [← map_sum, ← map_sub, hw, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (Ainf.theta p (Cp p) w).property).trans hk.le

theorem thetaIterate_mem (hf : T.AinfFn f) (i : ℤ) :
    (fun x => (Ainf.thetaIterate p (Cp p) i (f x)).val) ∈ T.R :=
  (hf.frob i).theta_mem

end AinfFn

end OAI.NumberTheory.Langlands.Tower
