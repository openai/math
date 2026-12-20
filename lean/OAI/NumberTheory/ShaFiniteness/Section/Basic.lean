module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.RankCircuits.EC.RR
public import OAI.NumberTheory.RankCircuits.EC.Weight

/-!
# Sections as functions on points

Using the theta calculus, a section of degree `m^2*d` is written
as a function after dividing by a reference section
(pullback by multiplication by `m`, to power `d`), using
its leading coefficient at its zeros. Thus arithmetic/Galois
operations on sections can be done pointwise everywhere.

We use this both with `m = 1` and with large `m`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Function Module

variable (E : Geo) (m d : ℕ)

/-- Raise from points to the theta cover. -/
def raiseS : (Pt → ℂ) →ₗ[ℂ] (Z → ℂ) where
  toFun f x := f (pr x) * E.T.lead (m • x) ^ d
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

lemma raiseS_apply (f x) :
    raiseS E m d f x = f (pr x) * E.T.lead (m • x) ^ d := rfl

@[simp] lemma raiseS_eq_zero (f x) :
    raiseS E m d f x = 0 ↔ f (pr x) = 0 := by simp [raiseS_apply]

def Sects : Submodule ℂ (Pt → ℂ) :=
  (E.T.space (m^2*d : ℕ) 0).comap (raiseS E m d)

lemma mem_Sects {E m d f} :
    f ∈ Sects E m d ↔ E.T.Sec (m^2*d : ℕ) 0 (raiseS E m d f) := .rfl

/-- Lower from the theta cover to points. -/
def lowerS : (Z → ℂ) →ₗ[ℂ] (Pt → ℂ) where
  toFun F P := F P.up / E.T.lead (m • P.up) ^ d
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma lowerS_apply (F P) :
    lowerS E m d F P = F P.up / E.T.lead (m • P.up) ^ d := rfl

lemma lowerS_raiseS : LeftInverse (lowerS E m d) (raiseS E m d) :=
  fun f => funext fun P => by simp [lowerS_apply, raiseS_apply]

lemma raiseS_injective : Injective (raiseS E m d) := (lowerS_raiseS E m d).injective

variable {E m d} {F : Z → ℂ} {f g : Pt → ℂ}

lemma lowerS_pr (h : E.T.Sec (m^2*d : ℕ) 0 F) (x : Z) :
    lowerS E m d F (pr x) = F x / E.T.lead (m • x) ^ d := by
  have hp := E.T.period_lead.pull (m : ℤ)
  simp only [mul_one,natCast_zsmul] at hp
  rw [lowerS_apply, h.per.congr (pr_up (pr x)), hp.congr (pr_up (pr x))]
  push_cast
  mon_eq

lemma raiseS_lowerS (h : E.T.Sec (m^2*d : ℕ) 0 F) :
    raiseS E m d (lowerS E m d F) = F :=
  funext fun x => by simp [raiseS_apply, lowerS_pr h]

lemma Sects_lowerS (h : E.T.Sec (m^2*d : ℕ) 0 F) :
    lowerS E m d F ∈ Sects E m d := by
  rwa [mem_Sects, raiseS_lowerS h]

variable (E m d)

def sectsEquiv : (Sects E m d) ≃ₗ[ℂ] E.T.space (m^2*d : ℕ) 0 where
  toFun f := ⟨_, mem_Sects.mp f.property⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)
  invFun F := ⟨_, Sects_lowerS F.property⟩
  left_inv _ := Subtype.ext (lowerS_raiseS ..)
  right_inv F := Subtype.ext (raiseS_lowerS F.property)

instance : FiniteDimensional ℂ (Sects E m d) :=
  (sectsEquiv E m d).symm.finiteDimensional

lemma finrank_Sects (h : 0 < m^2*d) : finrank ℂ (Sects E m d) = m^2*d := by
  rw [(sectsEquiv E m d).finrank_eq, ← Nat.cast_inj (R := ℤ)]
  exact E.T.rr 0 (by exact_mod_cast h)

lemma raiseS_mul (d' f g) :
    raiseS E m (d+d') (f*g) = raiseS E m d f * raiseS E m d' g := by
  funext x
  simp only [raiseS_apply, Pi.mul_apply, pow_add]
  ring

lemma Sects.one : 1 ∈ Sects E m 0 := by
  rw [mem_Sects,mul_zero,Nat.cast_zero]
  exact (E.T.sec_const 1).congr fun x => by simp [raiseS_apply]

variable {E m d}

lemma Sects.mul {d'} (hf : f ∈ Sects E m d) (hg : g ∈ Sects E m d') :
    f*g ∈ Sects E m (d+d') := by
  rw [mem_Sects,raiseS_mul,mul_add,Nat.cast_add]
  exact ((mem_Sects.mp hf).mul (mem_Sects.mp hg)).adjust rfl (zero_add _)

lemma Sects.pow (hf : f ∈ Sects E m d) (n : ℕ) :
    f^n ∈ Sects E m (n*d) := by
  induction n with
  | zero => simpa using Sects.one E m
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact Sects.mul ih hf

lemma Sects.pull (hf : f ∈ Sects E m d) (n : ℕ) :
    (fun P => f (n • P)) ∈ Sects E (m*n) d := by
  rw [mem_Sects]
  refine (((mem_Sects.mp hf).pull_nat n).adjust (by push_cast; ring) (smul_zero n)).congr ?_
  intro x
  simp only [raiseS_apply,map_nsmul,mul_smul]

variable (E m d) (w : World)

/-- Value in the canonical metric. -/
def feeS (f : Pt → ℂ) (P : Pt) :=
  w.v (f P) * green E w (m • P) ^ d

lemma feeS_pr (f x) :
    feeS E m d w f (pr x) =
      w.v (raiseS E m d f x) / E.weight w (m^2*d : ℕ) 0 x := by
  rw [feeS,raiseS_apply,map_mul,map_pow,v_lead,E.weight_zero,map_nsmul,E.logN_nsmul]
  push_cast
  rw [mul_right_comm _ _ (E.logN ..), mul_comm _ (d:ℝ), Real.exp_nat_mul]
  mon_eq

@[mist_rule rhs] lemma feeS_nonneg (f P) : 0 ≤ feeS E m d w f P := by
  exact mul_nonneg (w.v.nonneg _) (pow_nonneg (green_pos ..).le _)

lemma feeS_le_iff (f P r) :
    feeS E m d w f P ≤ r ↔ w.v (f P) ≤ r / green E w (m • P) ^ d :=
  (le_div_iff₀ (pow_pos (green_pos ..) _)).symm

@[simp] lemma feeS_eq_zero (f P) :
    feeS E m d w f P = 0 ↔ f P = 0 := by
  simp [feeS, (green_pos E w _).ne']

lemma feeS_mul (d' f g P) :
    feeS E m (d+d') w (f*g) P = feeS E m d w f P * feeS E m d' w g P := by
  simp only [feeS, Pi.mul_apply, map_mul, pow_add]
  ring

lemma feeS_pow (n : ℕ) (f P) :
    feeS E m (n*d) w (f^n) P = feeS E m d w f P ^ n := by
  simp [feeS, pow_mul', mul_pow]

lemma feeS_pull (n : ℕ) (f P) :
    feeS E (m*n) d w (fun P => f (n • P)) P = feeS E m d w f (n • P) := by
  rw [feeS,feeS,mul_smul]

lemma feeS_smul (c : ℂ) (f P) :
    feeS E m d w (c • f) P = w.v c * feeS E m d w f P := by
  rw [feeS,feeS,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

lemma feeS_sum {ι : Type*} (s : Finset ι) (f : ι → Pt → ℂ) (P : Pt) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, feeS E m d w (f i) P ≤ r) :
    feeS E m d w (∑ i ∈ s, f i) P ≤ w.loss s.card * r := by
  simp only [feeS_le_iff] at *
  rw [Finset.sum_apply,mul_div_assoc]
  exact w.v_sum _ _ (div_nonneg hr (pow_nonneg (green_pos ..).le _)) h

lemma feeS_ultra [Mist.Ultra w.v] (f g P) :
    feeS E m d w f P ≤ max (feeS E m d w g P) (feeS E m d w (f-g) P) ∧
    feeS E m d w g P ≤ max (feeS E m d w f P) (feeS E m d w (f-g) P) ∧
    feeS E m d w (f-g) P ≤ max (feeS E m d w f P) (feeS E m d w g P) := by
  simp only [feeS,Pi.sub_apply]
  mist only [pow_pos (green_pos E w (m • P)) d]

end OAI.NumberTheory.ShaFiniteness
