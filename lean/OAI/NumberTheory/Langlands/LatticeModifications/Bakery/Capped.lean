module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Valid.Stretch

/-!
# Fixed-cap application
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Supply Pillar

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}

lemma scarce_const {m X} (h : Small s p m X) (n : ℕ) :
    Scarce s p (fun _ => n) m X := by
  unfold PIT.Small at h
  simpa only [Scarce, mul_zero] using h.const_mul ((n:ℝ)+1)

variable [Receipts]

lemma light_const (b : Aboard s p) (n : ℕ) : Light s p (fun _ => n) :=
  fun w A m mark spare r auth =>
    let v := Receipts.vacant b w A m mark spare r auth
    ⟨scarce_const v.1 n, scarce_const v.2 n⟩

variable {H σ : Type} [AddCommGroup H] {O : Orchard σ} {q : Annual s p O H}

lemma hat_of_const {h a} (b : Aboard s p) (n : ℕ)
    (sq : ∀ w, Squeeze s w w (q.plate h a) (q.plate h a))
    (d : ∀ A m, q.Post h A m → RoleSpare s.U A →
      q.Goes A m (blanket p (fun _ => n)) (q.plate h a)) :
    q.Hat h a (fun _ => n) where
  light := light_const b n
  deep := d
  receipts w A m mark spare _ r t auth other :=
    scarce_const (Receipts.compare b w A m mark spare r t auth other _ (sq w)) n

lemma capped_of_roofed [Subsingleton H]
    (b : Aboard s p) (sq : q.Squeezed) (h : q.Roofed) : q.Capped := by
  intro i a _ va
  rw [Subsingleton.elim i 0]
  obtain ⟨n,d⟩ := h a va
  exact ⟨_,hat_of_const b n (fun w => sq a va w w) (fun _ _ post _ => d _ _ post)⟩

open Wall

theorem Salary.Valid.capped [WageKit] {R : Roster} {S : Wall.Shape R}
    {v : Viewer M} {Q : Counter S s.F} {a : Salary s v Q}
    (h : a.Valid) (b : Aboard s v.lamp) : a.q.Capped :=
  capped_of_roofed b h.squeezed ((WageKit.ledger h.ready).roofed h.whole)

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
