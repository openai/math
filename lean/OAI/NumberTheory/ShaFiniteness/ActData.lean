module

public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Op.Space
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena

/-!
# Activation parameters

We keep the arithmetic data and the machine parameters fixed throughout the
construction for all switches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Growth

structure ActData (E : Geo) (u : Param) extends Spectator where
  K : Amb
  [nf : NumberField K]
  [gal : IsGalois ℚ K]
  arena : Arena E u K

attribute [instance] ActData.nf ActData.gal

abbrev ActData.script {E : Geo} {u : Param} (a : ActData E u) : Script where
  K := a.K
  S := a.S
  n := a.n

opaque upDySpec (x : ℝ) :
    { k : ℕ // (∃ l : ℕ, k = 2^l) ∧ x ≤ k ∧ k ≤ 2 * max 1 x } := by
  apply Classical.choice
  obtain ⟨l,h₁,h₂⟩ := exists_nat_pow_near (le_max_left 1 x) (show (1:ℝ) < 2 by norm_num)
  refine ⟨2^(l+1), ⟨_, rfl⟩, ?_, ?_⟩
  · push_cast
    exact (le_max_right ..).trans h₂.le
  · push_cast
    rw [pow_succ']
    gcongr

def upDy (x : ℝ) : ℕ := upDySpec x

@[internal] def dyLen (n : ℕˢ) (x : ℝ) : ℕˢ := ★(upDy (n*x))

structure Sized (n k : ℕˢ) (x : ℝ) : Prop where
  precision : 1 ≺ (n : ℝˢ)
  pos : 0 < x
  dyadic : PowTwo k
  lower : (n : ℝˢ) * std x ≤ k
  upper : (k : ℝˢ) ≤ 2 * ((n : ℝˢ) * std x)

section
variable {n k : ℕˢ} {x : ℝ}

lemma Sized.large (h : Sized n k x) : 1 ≺ (k : ℝˢ) := by
  have hp : (0 : ℝˢ) < std x := std_strictMono h.pos
  trop [h.precision, h.lower]

lemma Sized.bdd (h : Sized n k x) : (k : ℝˢ) ≼ (n : ℝˢ) := by
  trop [h.precision, h.upper]

lemma Sized.le_sq (h : Sized n k x) : k ≤ n ^ 2 := by
  exact_mod_cast show (k : ℝˢ) ≤ (n : ℝˢ)^2 by trop [h.precision, h.bdd]

lemma Sized.small (h : Sized n k x) : SmallPort (HFin k) n := by
  constructor <;> rw [hcard_hFin]
  · exact h.dyadic
  · exact ⟨_, h.le_sq⟩

lemma dyLen_powTwo (n : ℕˢ) (x : ℝ) : PowTwo (dyLen n x) := by
  standardize
  exact (upDySpec _).2.1

lemma dyLen_spec (hn : 1 ≺ (n : ℝˢ)) (hx : 0 < x) : Sized n (dyLen n x) x := by
  have h : 1 ≤ (n : ℝˢ) * std x := by trop [show (0 : ℝˢ) < std x from std_strictMono hx]
  refine ⟨hn,hx,dyLen_powTwo ..,?_,?_⟩
  · standardize; exact (upDySpec _).2.2.1
  · standardize with h
    simpa [upDy, max_eq_right h] using (upDySpec (n*x)).2.2.2

end

namespace Param
variable {n : ℕˢ}

@[internal] def k (u : Param) (n : ℕˢ) (s : ℝ) := dyLen n (s * u.L ^ 2)

def jScale (u : Param) (s : ℝ) : u.Index → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ C / (u.D : ℝ) ^ 2

@[internal] def j (u : Param) (n : ℕˢ) (s : ℝ) (i : u.Index) := dyLen n (u.jScale s i)

variable (u : Param) {s : ℝ}

lemma k_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : Sized n (u.k n s) (s * u.L ^ 2) :=
  dyLen_spec hn (mul_pos hs (pow_pos u.L_pos _))

lemma j_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    Sized n (u.j n s i) (u.jScale s i) := by
  apply dyLen_spec hn
  have hL := u.L_pos
  have hP := u.P_pos
  have hD := u.D_pos
  cases i <;> unfold jScale <;> positivity

instance : Nonempty (HFin (u.k n s)) := (dyLen_powTwo ..).hfin_ne

instance (i : u.Index) : Nonempty (HFin (u.j n s i)) := (dyLen_powTwo ..).hfin_ne

end Param
end OAI.NumberTheory.ShaFiniteness
