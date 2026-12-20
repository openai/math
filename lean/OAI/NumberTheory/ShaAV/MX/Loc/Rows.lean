module
public import OAI.NumberTheory.ShaAV.MX.Loc.Packet
public import OAI.NumberTheory.ShaAV.Taylor.Index
public import OAI.NumberTheory.ShaAV.MX.Path.Curry
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
## Reading slots as packet coefficients
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc

open MvPowerSeries

variable {σ : Type} (w : σ → ℕ) (m k : ℕ) (B : Type)

private lemma smaller (i : Taylor.idx w m) {a : σ →₀ ℕ} (ha : a ≤ i.val) :
    a.weight w ≤ m := by
  apply le_trans _ i.property
  obtain ⟨p,h⟩ := exists_add_of_le ha
  rw [h, map_add]
  exact Nat.le_add_right _ _

/-- Rows in a stationary test. -/
def slotRows : Rows (B × Taylor.idx w m) B σ where
  site := Prod.fst
  idx i := i.2.val
  down i a h := by exact ⟨(i.1, ⟨_, smaller w m i.2 h⟩), rfl, rfl⟩

/-- Rows in a moving test. -/
def probeRows : Rows ((B × Taylor.idx w m) × Fin k) B (Unit ⊕ σ) where
  site i := i.1.1
  idx i := (Finsupp.single () i.2.rev.val).sumElim i.1.2.val
  down i a h := by
    let b := Finsupp.comapDomain Sum.inr a Sum.inr_injective.injOn
    have hb : b ≤ i.1.2.val := fun z => by simpa [b] using h (.inr z)
    have hb' := smaller w m i.1.2 hb
    have hl : a (.inl ()) ≤ i.2.rev.val := by simpa using h (.inl ())
    refine ⟨((i.1.1,⟨_,hb'⟩), (⟨_, hl.trans_lt i.2.rev.isLt⟩ : Fin k).rev), rfl, ?_⟩
    rw [Fin.rev_rev]
    ext (_|_)
    · simp
    · simp [b]

variable {w m k B}

lemma slotRows_degree (hw : ∀ i, 0 < w i) (i : B × Taylor.idx w m) :
    ((slotRows w m B).idx i).degree ≤ m :=
  (Taylor.degree_le_weight hw i.2.val).trans i.2.property

lemma probeRows_degree [Finite σ] (hw : ∀ i, 0 < w i) (i : (B × Taylor.idx w m) × Fin k) :
    ((probeRows w m k B).idx i).degree ≤ k + m := by
  letI := Fintype.ofFinite σ
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simpa [probeRows, slotRows, Finsupp.degree_eq_sum] using
    Nat.add_le_add i.2.rev.isLt.le (slotRows_degree hw i.1)

lemma probeRows_rev {i j : (B × Taylor.idx w m) × Fin k}
    (h : (probeRows w m k B).idx i ≤ (probeRows w m k B).idx j) : j.2.val ≤ i.2.val := by
  apply Fin.rev_le_rev.mp
  show i.2.rev.val ≤ _
  simpa [probeRows] using h (.inl ())

/-- Read a matrix coefficient of probe-shifted output. -/
lemma coeff_probe_shift (f : MvPowerSeries (Unit ⊕ σ) ℂ) (i j : Fin k) (a : σ →₀ ℕ) :
    coeff ((Finsupp.single () i.rev.val).sumElim a) (f * X (.inl ()) ^ j.rev.val) =
      if i ≤ j then PowerSeries.coeff (j.val - i.val) (coeff a (curry Unit σ ℂ f)) else 0 := by
  rw [← coeff_coeff_curry, map_mul, map_pow, curry_X_inl, ← map_pow, coeff_mul_C]
  let p : PowerSeries ℂ := coeff a (curry Unit σ ℂ f)
  change PowerSeries.coeff i.rev.val (p * PowerSeries.X ^ j.rev.val) = _
  have h : i.rev.val - j.rev.val = j.val - i.val := by simp [Fin.rev]; omega
  rw [PowerSeries.coeff_mul_X_pow', h]
  simp only [Fin.val_fin_le, Fin.rev_le_rev, p]

end SAV.MX.Loc
