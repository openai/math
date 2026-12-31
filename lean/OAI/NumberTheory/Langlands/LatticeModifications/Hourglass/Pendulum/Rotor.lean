module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Choosing uniform multipliers at a balanced lamp
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

open Supply PIT

structure Fan {B : Bench} {κ : Type} (U : κ → B.N) where
  D : B.N
  E : B.N
  hd : B.rank D = 1
  he : B.rank E = 1
  g : ∀ k, Mor D (U k ⊗ₒ E)

variable {B : Bench} {κ : Type} [Fintype κ] {ℓ : Lamp B}

def Fan.Pays {U : κ → B.N} (w : Fan U) (ℓ : Lamp B)
    {X : κ → B.N} {Y : B.N}
    (f : ∀ k, Mor (X k ⊗ₒ U k) Y) (δ : ℝ) :=
  B.rank (bipro fun k => X k ⊗ₒ w.D) -
    ℓ.eye.cost (B.F.map (Insert.row f w.g)) ≤ δ

private theorem loss_eq (hl : ℓ.Balanced) {X Y : B.N} (f : Mor X Y) :
    ℓ.cost.loss f = B.rank X - ℓ.eye.cost (B.F.map f) := by
  have h : (ℓ.deep (ℓ.eval Y)).proj.Monic := by
    rw [Mor.monic_iff_ker, Sb.ker_proj, Lamp.deep, hl.dark]
    simp
  simp only [Cost.loss, Lamp.cost, Lamp.short, Bench.Eye.cost, hl.factor, hl.scale,
    hl.unit, Length.rk_seq_monic _ _ h, one_mul, div_one]

private theorem ok (ℓ : Lamp B) (Z : B.N) : Insert.OK ℓ.cost none (aid Z) :=
  .inl ⟨aid _, Mor.aid_seq _⟩

theorem fan_single (hl : ℓ.Balanced) (hs : Spigot.Supply B.rank) (U : B.N) :
    ∃ w : Fan (fun _ : Unit => U),
      ∀ {X Y : B.N} (f : Mor (X ⊗ₒ U) Y) {δ},
        Insert.Single ℓ.cost f none δ → w.Pays ℓ (fun _ => f) δ := by
  obtain ⟨v, hv⟩ := hs (U ⊗ₒ tUnit B.N)
  let w : Fan (fun _ : Unit => U) :=
    ⟨_, tUnit B.N ⊗ₒ v.carrier, hv.rank,
      by rw [B.rank_tensor, B.rank_unit, one_mul, hv.rank],
      fun _ => Insert.through (aid _) v.val⟩
  refine ⟨w, ?_⟩
  intro X Y f δ t
  let e := bipro.singleton (fun _ : Unit => X ⊗ₒ w.D) ()
  have h : e.inv ≫ₐ Insert.row (fun _ => f) w.g = Insert.one f (w.g ()) :=
    bipro.incl_desc ..
  unfold Fan.Pays
  rw [← ℓ.eye.cost_iso_seq (B.F.map_isIso e.inv_isIso), ← AF.map_seq, h,
      B.rank_eq (B.F.iso e), ← loss_eq hl]
  exact t (aid _) B.rank_unit (ok ..) v hv

theorem fan_row (hl : ℓ.Balanced) (hs : Spigot.Supply B.rank)
    (U : κ → B.N) (c : κ → ℕ) :
    ∃ w : Fan (fun j : (k : κ) × Fin (c k) => U j.1),
      ∀ {X : κ → B.N} {Y : B.N} (f : ∀ k, Mor (X k ⊗ₒ U k) Y) {δ},
        Insert.Row ℓ.cost f c none δ → w.Pays ℓ (fun j => f j.1) δ := by
  obtain ⟨v, hv⟩ := hs (bipro fun j : (k : κ) × Fin (c k) => U j.1 ⊗ₒ tUnit B.N)
  refine ⟨⟨_, tUnit B.N ⊗ₒ v.carrier, hv.rank,
      by rw [B.rank_tensor, B.rank_unit, one_mul, hv.rank],
      fun j => Insert.through (aid _) (Insert.leg v j)⟩, ?_⟩
  intro X Y f δ t
  unfold Fan.Pays
  rw [← loss_eq hl]
  exact t (fun _ => aid _) B.rank_unit (fun _ => ok ..) v hv

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
