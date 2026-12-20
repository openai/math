module

public import OAI.NumberTheory.ShaAV.MX.Path.Side

/-!
# Changing packet variables

This is the formal operation for the Fekete comparison. The probe
variable is fixed. Modulo positive probe degree the packet variables
are unchanged. Terms involving the probe may change packet index in
either direction, but if the probe has weight at least the weight of
each packet variable then total weight cannot decrease. This gives
both a movement bound on retained terms and an overflow bound on
omitted terms.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries Finsupp

namespace SAV.MX.Path

/-- New packet variables; pointed and the identity at probe zero. -/
structure Shear (K : Amb) (σ : Type) where
  dst : σ → MvPowerSeries (Unit ⊕ σ) ℂ
  cc i : constantCoeff (dst i) = 0
  adm i : Adm K (dst i)
  init i : subst (Sum.elim (fun _ => 0) X) (dst i) = (X i : MvPowerSeries σ ℂ)

namespace Shear

variable {K : Amb} {σ : Type} (G : Type) (s : Shear K σ)

def var : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ :=
  Sum.elim (fun i => X (.inl i)) s.dst

lemma hs [Finite σ] : HasSubst s.var :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp [var, s.cc])

variable (w : σ → ℕ) (e : ℕ)

def load (d : Unit ⊕ σ →₀ ℕ) : ℝ :=
  (packet d).weight w / (e : ℝ) + d (.inl ())

structure Step (b d : Unit ⊕ σ →₀ ℕ) : Prop where
  probe : b (.inl ()) ≤ d (.inl ())
  eq : b (.inl ()) = d (.inl ()) → b = d
  load : load w e b ≤ load w e d

lemma load_add (a b : Unit ⊕ σ →₀ ℕ) :
    load w e (a+b) = load w e a + load w e b := by
  rw [load, load, load, show packet (a+b) = packet a + packet b from Finsupp.ext (fun _ => rfl)]
  rw [map_add, Nat.cast_add, add_div, Finsupp.add_apply, Nat.cast_add, add_add_add_comm]

variable {w e}

lemma Step.refl (b) : Step w e b b := ⟨le_rfl, fun _ => rfl, le_rfl⟩

lemma Step.add {b d b' d'} (h : Step w e b d) (h' : Step w e b' d') :
    Step w e (b+b') (d+d') where
  probe := Nat.add_le_add h.probe h'.probe
  eq he := by
    rw [Finsupp.add_apply, Finsupp.add_apply] at he
    have := h.probe
    have := h'.probe
    rw [h.eq (by omega), h'.eq (by omega)]
  load := by rw [load_add, load_add]; exact add_le_add h.load h'.load

variable [Finite σ]

lemma step_var (he : 0 < e) (hw : ∀ i, w i ≤ e)
    (i : Unit ⊕ σ) (d) (hd : coeff d (s.var i) ≠ 0) :
    Step w e (single i 1) d := by
  classical
  cases i with
  | inl i =>
    rw [eq_of_coeff_monomial_ne_zero hd]
    exact .refl _
  | inr i =>
    change coeff d (s.dst i) ≠ 0 at hd
    by_cases hz : d (.inl ()) = 0
    · rw [show d = sumElim 0 (packet d) by ext (_ | _) <;> simp [hz]] at hd ⊢
      rw [← coeff_subst_zero_inl, s.init] at hd
      rw [eq_of_coeff_monomial_ne_zero hd]
      simpa using Step.refl (w := w) (e := e) (single (.inr i) 1)
    have hp : single (Sum.inr i) (1 : ℕ) (Sum.inl ()) < d (.inl ()) := by
      simpa using Nat.pos_of_ne_zero hz
    refine ⟨hp.le, fun h => (hp.ne h).elim, le_trans (b := 1) ?_ ?_⟩
    · rw [load, show packet (single (.inr i) 1) = single i 1 by ext; simp [single_apply]]
      simpa [weight_single] using
        (div_le_one (Nat.cast_pos.mpr he)).mpr (Nat.cast_le.mpr (hw i) : (_:ℝ) ≤ _)
    unfold load
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)

variable [AdmKit] [NumberField K]

def side : Side K G σ where
  var := s.var
  subst := s.hs
  adm_var := by
    rintro (i | i)
    · exact Adm.X _
    · exact s.adm i
  fac _ := 1
  adm_fac _ := Adm.one

variable {G}

lemma op_apply (g : G) (f) :
    (s.side G).op 0 g f = subst s.var f := by
  rw [Side.op_apply, pow_zero, one_mul]; rfl

variable (he : 0 < e) (hw : ∀ i, w i ≤ e)
include he hw

lemma tracks (g : G) : Tracks (Step w e) ((s.side G).op 0 g) := by
  rw [show (s.side G).op 0 g = (substAlgHom s.hs).toLinearMap by
    apply LinearMap.ext; intro f; simp [op_apply]]
  exact Tracks.subst _ (.refl _) (fun a b => a.add b) (s.step_var he hw)

omit he hw [AdmKit] in
private lemma rev_weight {k : ℕ} {a b : ℝ} {i j : Fin k}
    (h : a + i.rev.val ≤ b + j.rev.val) :
    a + j.val ≤ b + i.val := by
  have hs (x : Fin k) : (x.val : ℝ) + x.rev.val + 1 = k := by
    exact_mod_cast (show x.val + x.rev.val + 1 = k by simp; omega)
  linarith [hs i, hs j]

variable {N k : ℕ}

lemma support (x y : Row G w N k) (h : (s.side G).mat w N k 0 x y ≠ 0) :
    x = y ∨ x.1.1 = y.1.1 ∧ x.2 < y.2 ∧
      y.1.2.val.weight w / (e : ℝ) + x.2.val ≤ x.1.2.val.weight w / (e : ℝ) + y.2.val := by
  obtain ⟨hg, hs⟩ := block_support _ (s.tracks he hw) h
  rcases hs.probe.eq_or_lt with heq | hlt
  · exact .inl (key_ext hg (hs.eq heq).symm)
  rw [key_inl, key_inl] at hlt
  exact .inr ⟨hg, Fin.rev_lt_rev.mp hlt, rev_weight (by
    simpa only [load, key_packet, key_inl] using hs.load)⟩

lemma overflow [Fintype (Row G w N k)] (V : Matrix (Row G w N k) (Row G w N k) ℂ)
    (x y : Row G w N k) (f : MvPowerSeries (Unit ⊕ σ) ℂ)
    (hf : X (.inl ()) ^ y.2.rev.val ∣ f)
    (hv : ∀ z, x.1.1 = z.1.1 → V z y = coeff (key z) f)
    (hne : coeff (key x) (subst s.var f) ≠ ((s.side G).mat w N k 0 * V) x y) :
    x.2 ≤ y.2 ∧
      (N+1 : ℝ) / e + x.2.val ≤ x.1.2.val.weight w / (e : ℝ) + y.2.val := by
  rw [← s.op_apply x.1.1, Matrix.mul_apply] at hne
  obtain ⟨d, hnv, hd, hs⟩ := block_error _ (s.tracks he hw) x (V · y) f hv hne
  have hlow : y.2.rev.val ≤ d (.inl ()) :=
    le_of_not_gt (fun h => hd (X_pow_dvd_iff.mp hf d h))
  have hhigh := hs.probe
  rw [key_inl] at hhigh
  have hp : N+1 ≤ (packet d).weight w :=
    lt_of_not_ge (fun h => hnv ⟨h, hhigh.trans_lt x.2.rev.isLt⟩)
  refine ⟨Fin.rev_le_rev.mp (hlow.trans hhigh), rev_weight ?_⟩
  have hload := hs.load
  rw [load, load, key_packet, key_inl] at hload
  exact le_trans (add_le_add
    (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity))
    (Nat.cast_le.mpr hlow)) hload

end Shear
end SAV.MX.Path
