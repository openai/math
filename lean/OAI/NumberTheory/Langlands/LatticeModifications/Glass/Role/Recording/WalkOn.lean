module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.SingleFile

/-!
# A walk-on role
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Recording

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

variable {k : ℕ} {N : Stand r.v {k}} {h : Theater N v} {c : Cast {k}}
    {X : Role U r} {b : Audio f C P v}

variable [U.CI] {D : Program}
  {e : Plays X.A k}
  {pitch : BandPitch (N.atSlot (one k))}
  {T : X.Line b (N.atSlot (one k))}

local notation "K₀" => h.hall (one k)
local notation "A₀" => c.lead (one k)

lemma walkon
    (r : Recording (only h.z) e A₀ D (K₀).tier pitch T)
    (d : X.Backer b K₀ A₀)
    (ok : S.OkLie) (live : Live f U _ v.width (only h.z) (h.step (one k)) (K₀).grille) :
    Fire D c (fun i s => singlePitch pitch K₀ i (s (one k))) (singleFile (replay T K₀)) := by
  have m : X.Mint b N := stand_only N ▸ d.mint
  have slot := d.visit.slots
  refine ⟨stand_only N ▸ d.visit.stall, m, r.voted.mono (fun i hi s => hi _), ?_, ?_⟩
  · rw [board_only]
    obtain ⟨_, p, q, g⟩ := r.gilt
    exact ⟨_, p, q, fun ε he => (g ε he).mono fun _ h s => h (s (one k))⟩
  intro w s t floor wt
  rw [batch_single]
  obtain ⟨q, lit, star⟩ := wt (one k)
  obtain ⟨_, rate⟩ := (r.voted.matinee d lit).gross
  have ex := rate.shows_capture
  refine ⟨⟨_, rate⟩, _, ex, ?_, ?_⟩
  · obtain ⟨ch, pr⟩ := r.lands d lit (h.center _) s (floor.low _)

    apply le_inf
    · change _ ≤ X.board b N s h.z D.H
      rw [board_only]
      exact Snapshot.val_le.mp (ex.val.symm.le.trans ch)
    · refine le_trans ?_ ((m.sail floor.le h.center).dear.mono
        (show D.P ≤ _ by simpa using (le_add_of_nonneg_left D.Hpos.le (a := D.P))))
      change _ ≤ X.board b N t h.z D.P
      rw [board_single m slot star h.center]
      exact Snapshot.val_le.mp (ex.val.symm.le.trans pr)
  intro ρ play p u a allows
  unfold Ride
  let fee := (({k} : Finset ℕ).card : ℝ) * D.P
  have fee0 : 0 ≤ fee := mul_nonneg (Nat.cast_nonneg _) D.Ppos.le
  let grid := m.crossing h floor.le
  let W := (stops {k}).sup (wall grid fee p.price)
  let path := p.path (one k)
  have covers (i) :
      X.mark b (N.atSlot (one k)) (Glass.cheap A₀ q)
        (move i (only h.z) (h.step (one k))) (rent path i) ≤ W := by
    rw [show move i (only h.z) (h.step (one k)) =
        only (jog h.step h.z (k, i)) from (jog_here _ _ _ _).symm]
    change boardMark _ _ _ _ _ _ ≤ W
    rw [← board_single m slot star (h.jog _)]
    let y := grid.side (k, i)
    exact (y.dear.mono (p.cover (one k) i)).trans ((y.paid fee0).trans
      (Finset.le_sup (f := wall grid fee p.price)
        (show (k, i) ∈ stops {k} by simp)))

  refine (grid.center.dear.mono (allows.early (one k))).trans ?_
  change X.board b N t h.z _ ≤ _
  rw [board_single m slot star h.center]
  have rise := r.rises d lit (play (one k)) (p.safe (one k)) live ok ex
    (covers none) (fun i => covers (some (some i))) (covers (some none))
  exact rise.trans (sup_le_sup (lower_anti (sub_le_sub_left (allows.late _) _) _) le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Recording
