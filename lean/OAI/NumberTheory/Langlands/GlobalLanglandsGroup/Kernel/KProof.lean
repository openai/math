module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KBreak

/-!
# Kernel argument (loc:kernel)
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class WeilDegree UpperRam

variable {I : Type*} (p : I → PlaceData)

/-- The last field-extension requirement: any rational break can be made an
integer. -/
def Clear : Prop :=
  ∀ i (r : ℚ), 0 ≤ r →
    ∃ j, ∃ f : (p j).W →ₜ* (p i).W, (p j).N.map f = (p i).N ∧
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧
        (∀ t, 0 < t → ram t = (ram (φ t)).comap f.toMonoidHom) ∧
        ∃ n : ℕ, φ n = r

/-- Consequences of conductor comparison, occurrence and the supercuspidal
self-twist lemma. -/
structure Input (q : PlaceData) : Prop where
  line (y : Class q.W) : y.dim = 1 → Kills y q.N
  integral (x : Class q.W) : x.Simple → ¬ Kills x q.N → ∃ n : ℤ, charge x = n
  self (x : Class q.W) (n : ℕ) : x.Simple → ¬ Kills x q.N → 1 < x.dim →
    charge x = n * x.dim →
    (∀ y : Class q.W, y.dim = 1 → charge x ≤ charge (y*x)) →
    ∃ y : Class q.W, y.dim = 1 ∧ y ≠ 1 ∧ y*x = x

variable {p}

namespace Input

variable {q : PlaceData} (D : Input q) {x : Class q.W}
include D

lemma dim (hx : x.Simple) (hk : ¬ Kills x q.N) : 1 < x.dim :=
  lt_of_le_of_ne (dim_pos_of_simple hx) (fun e => hk (D.line _ e.symm))

lemma rational (hx : x.Simple) (hk : ¬ Kills x q.N) :
    ∃ t : ℚ, last x = t := by
  obtain ⟨n,e⟩ := D.integral x hx hk
  rw [charge_simple hx] at e
  use (n : ℚ) / x.dim - 1
  push_cast
  have hd : (x.dim : ℝ) ≠ 0 := by exact_mod_cast (dim_pos_of_simple hx).ne'
  rw [← e, mul_div_cancel_right₀ _ hd, add_sub_cancel_left]

lemma impossible (hx : x.Simple) (hN : (x.comp (inc q.N)).Simple)
    (n : ℕ) (L : Locked q x n) : False := by
  have ch : charge x = ((1+n : ℕ) : ℝ) * x.dim := by
    rw [charge_simple hx, L.last_eq, Nat.cast_add, Nat.cast_one]
  have m (y : Class q.W) (hy : y.dim = 1) : charge x ≤ charge (y*x) := by
    have h := L.lower (Y := y*x) (fun g hg => by
      rw [char_mul, Pi.mul_apply, D.line y hy g hg, hy, Nat.cast_one, one_mul])
    rw [charge_simple hx, charge_simple (twist_simple hx hy), dim_mul, hy, one_mul, L.last_eq]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact h.2) (Nat.cast_nonneg _)
  obtain ⟨y,hy,ne,he⟩ := D.self x _ hx L.detects (D.dim hx L.detects) ch m
  exact ne (no_self _ hx hN hy (D.line y hy) he)

end Input

variable (S : Shrink p) (C : Clear p) (D : ∀ i, Input (p i)) {i : I}
include S C D

lemma no_lock (x : Class (p i).W) (hx : Persistent p x)
    (t : ℝ) (L : Locked (p i) x t) : False := by
  obtain ⟨r,hr⟩ := (D i).rational hx.simple L.detects
  rw [L.last_eq] at hr
  have h0 : 0 ≤ (r : ℝ) := hr ▸ L.nonneg
  obtain ⟨j,f,hf,φ,hφ,hφ0,hm,n,he⟩ := C i r (by exact_mod_cast h0)
  have hy := hx.comp f hf
  apply (D j).impossible hy.simple (hy.simple_kernel S) n
  exact L.transport f hf _ (Nat.cast_nonneg _) φ hφ hφ0 (he.trans hr.symm) hm

/-- No kernel detected in *any* finite dimensional continuous unitary
representation. -/
theorem kills (x : Class (p i).W) : Kills x (p i).N := by
  by_contra hk
  obtain ⟨j,y,ny,py,pa⟩ := optimize hk
  have ys := py.simple_kernel S
  have L : Locked (p j) (ad y) (last (ad y)) := by
    refine ⟨last_nonneg _, fun h => ?_, fun _ h => kills_high h, ?_⟩
    · exact ((D j).dim py.simple ny).ne' (kills_ad_dim ys h)
    · intro r hr rt hk
      apply not_kills_low hr rt
      exact intersection _ _ ys
        (fun _ hz hp => (pa _ hz hp).simple_kernel S) (D j).line hk
  obtain ⟨z,hz,hp,lock⟩ := L.part
  exact no_lock S C D z (pa z hz hp) _ lock

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
