module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.RankCircuits.Place.Inertia
public import OAI.NumberTheory.ShaFiniteness.Op.Integral

/-!
# Inertia-block algebra for activation

For GaugeBridge we work block-by-block and then combine witnesses. On a
single block we certify how to obtain all the necessary gauge rows,
uniformly in branch, starting from gauge rows following a given operator.
This kind of certificate composes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Pas Growth

namespace Op

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {p : Nat.Primes} {w : FinEmb K p}

lemma local_zero : (0 : Op S K G).Local w :=
  ⟨pure_zero.supp, integralAt_zero⟩

lemma Local.sum {ι : Type*} {s : Finset ι} {X : ι → Op S K G}
    (h : ∀ i ∈ s, (X i).Local w) : (∑ i ∈ s, X i).Local w :=
  Finset.sum_induction _ _ (fun _ _ => Local.add) local_zero h

end Op

namespace Gauge

variable (D : Script) {p : Nat.Primes}

abbrev Band := Fin (Module.finrank ℚ D.K + 1)

abbrev Cell (w : FinEmb D.K p) (τ : D.Br) :=
  {σ : D.Br // D.Block w σ τ}

variable {D} (g : Gauge D) (w : FinEmb D.K p) (τ : D.Br)

def RowCert (X : Cell D w τ → D.R) : Prop :=
  ∀ r : Band D, ∃ C : Band D → D.R, ∀ σ : Cell D w τ,
    (∀ t, (C t).Local (D.emb w σ.val)) ∧
    (∑ t, C t * g.G t.val σ.val) * X σ = g.G r.val σ.val

variable {g w τ} {X Y : Cell D w τ → D.R}

lemma RowCert.fixed (A : D.R) (e : ∀ σ, X σ = A) (hu : IsUnit A)
    (hl : ∀ σ : Cell D w τ, (Ring.inverse A).Local (D.emb w σ.val))
    (hc : ∀ r σ, Commute (g.G r σ) A) :
    g.RowCert w τ X := by
  intro r
  refine ⟨fun t => if t = r then Ring.inverse A else 0, fun σ => ⟨fun t => ?_, ?_⟩⟩
  · dsimp only
    split
    · exact hl σ
    · exact Op.local_zero
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e, mul_assoc, (hc _ _).eq, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

private lemma compose {R ι : Type*} [Semiring R] [Fintype ι] {x y : R} {r : ι}
    {C g : ι → R} {B : ι → ι → R}
    (hx : ∀ s, (∑ t, B s t * g t) * x = g s)
    (hy : (∑ s, C s * g s) * y = g r) :
    (∑ t, (∑ s, C s * B s t) * g t) * (x * y) = g r := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, ← hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hx s]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma RowCert.mul (hx : g.RowCert w τ X) (hy : g.RowCert w τ Y) :
    g.RowCert w τ (fun σ => X σ * Y σ) := by
  intro r
  obtain ⟨C,hC⟩ := hy r
  choose B hB using hx
  refine ⟨fun t => ∑ s, C s * B s t, fun σ => ⟨fun t => ?_, ?_⟩⟩
  · exact Op.Local.sum (fun s _ => ((hC σ).1 s).mul ((hB s σ).1 t))
  · exact compose (B := B) (C := C) (r := r) (x := X σ) (y := Y σ)
      (g := fun t => g.G t.val σ.val) (fun s => (hB s σ).2) (hC σ).2

lemma of_cells {P : D.Br → D.R → Prop}
    (h : ∀ τ, ∃ X : Cell D w τ → D.R, (∀ σ, P σ.val (X σ)) ∧ g.RowCert w τ X) :
    ∃ X : D.Bop, (∀ σ, P σ (X σ)) ∧
      ∃ C : ℕ → D.Bop, (∀ r, (C r).Local w ∧ (C r).BlockConst w) ∧
        (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * g.G r) * X = g.G 0 := by
  let s := QuotientGroup.rightRel (padInertia w)
  let rep := fun σ => (Quotient.mk s σ).out
  let mark (σ) : Cell D w (rep σ) := ⟨σ,
    (mem_padInertia ..).mp (QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := s) σ))⟩
  choose X hx hX using h
  choose C hC using (fun τ => hX τ 0)
  refine ⟨fun σ => X _ (mark σ), fun σ => hx _ (mark σ),
    fun r σ => C (rep σ) (Fin.ofNat _ r), fun r => ⟨fun σ => (hC _ (mark σ)).1 _, ?_⟩, ?_⟩
  · intro σ τ he
    have h' : rep τ = rep σ := congrArg Quotient.out (Quotient.sound
      (s := s) (QuotientGroup.rightRel_apply.mpr ((mem_padInertia ..).mpr he)))
    dsimp only
    rw [h']
  · rw [← Fin.sum_univ_eq_sum_range]
    funext σ
    rw [Pi.mul_apply, Finset.sum_apply]
    simp only [Pi.mul_apply, Fin.ofNat_val_eq_self]
    exact (hC _ (mark σ)).2

end Gauge
end OAI.NumberTheory.ShaFiniteness
