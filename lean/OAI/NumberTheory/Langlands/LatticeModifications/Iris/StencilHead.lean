module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift

/-!
# Adding a toll to a stencil

If a stencil detects a target then adding a toll to the list of requirements
yields detection of the maximum of target and toll. Applies simultaneously
to shifted detections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

variable {Z I : Type} {d : Desk I} {X : Cord d} {p : Tariff (Z × Z) X}

def Stencil.prepend {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | n+1 => f n

namespace Stencil

def prefixFee (s : Stencil Z) (h : Fee Z) : Stencil Z :=
  ⟨prepend h s.fee,prepend 0 s.sat,prepend 0 s.d⟩

lemma admissible_prefix {s : Stencil Z} {h : Fee Z} {safe}
    (k : s.Admissible safe) (hh : Fair h) : (s.prefixFee h).Admissible safe where
  fee
    | 0 => hh
    | n+1 => k.fee n
  sat
    | 0 => ⟨le_rfl,0,fun _ => le_rfl⟩
    | n+1 => k.sat n
  safe
    | 0 => .inl rfl
    | n+1 => k.safe n
  nonneg
    | 0 => le_rfl
    | n+1 => k.nonneg n

lemma test_prefix (s : Stencil Z) (h f : Fee Z) :
    (s.prefixFee h).test f 0 = (f+h) ∘ Prod.fst :=
  funext fun x => add_zero ((f+h) x.1)

end Stencil

private lemma delay_zero (P : X.Cut) : X.delay 0 P = P := by
  funext i; simp [Cord.delay, tau_zero]

private lemma gc (P Q : X.Cut) (t : ℝ) :
    X.Below (X.delay t P) Q ↔ X.Below P (X.peel t Q) := by
  unfold Cord.Below
  rw [Cord.Thrifty.delay_gc]

variable {s : Stencil Z} {a b : Fee (Z × Z)} {f : Fee Z}

lemma prefix_backs (k : X.Thrifty) (h : Fee Z)
    (t : p.Backs s a) (e : X.Below (p.pay b) (p.pay (h ∘ Prod.fst) ⊓ p.pay a)) :
    p.Backs (s.prefixFee h) b := by
  rintro (_|n)
  · rw [Stencil.test_prefix, zero_add]
    change X.Below (X.delay 0 _) _
    rw [delay_zero]
    exact k.chain e (k.below (.of_forall fun _ => inf_le_left))
  · rw [gc]
    exact k.chain (k.chain e (k.below (.of_forall fun _ => inf_le_right)))
      ((gc ..).mp (t n))

lemma prefix_detects (k : X.Thrifty) (h : Fee Z)
    (t : p.Detects s f a) (e : X.Below (p.pay ((f+h) ∘ Prod.fst) ⊓ p.pay a) (p.pay b)) :
    p.Detects (s.prefixFee h) f b := by
  intro B hb
  have h₀ := hb 0
  rw [Stencil.test_prefix] at h₀
  change X.Below (X.delay 0 _) _ at h₀
  rw [delay_zero] at h₀
  have u := k.inf h₀ (t B fun n => hb (n+1))
  rw [inf_idem] at u
  exact k.chain u e

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
