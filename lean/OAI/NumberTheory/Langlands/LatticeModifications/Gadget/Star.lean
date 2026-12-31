module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Winning multipliers

The star property is the algebraic input to the simultaneous choice and
to the integral and jet tests at raw windows. We construct it via the rotor.

* `Star.of_sharp`: from a sharp ticket price (Hall witness).
* `star_of_rotor`: multiply through a parameter arrow, using an extra
  battery to return to square shape.
* `Star.drop`: if the parameter cut is a cylinder, can remove the extra battery.
* `Ready.exists_star`.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget
universe u v
open scoped Ac
open Depths Palet

variable {N : Ac.{u}} [Tensor N]
variable {C : Ac.{v}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

/-- Hall ticket price for an input witness `U` on a battery `E`. -/
def ticket {E F : N} (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    (U : G.c.Cut (X ⊗ₒ E)) (S : G.c.Cut (Y ⊗ₒ F)) :=
  G.c.size A - G.c.size U + G.c.cost (G.rect U S) (swim f E F) (G.c.wr B (E ⊗ₒ F))

variable {G} {F E : N} {x : Spigot Y} {S : G.c.Cut (Y ⊗ₒ F)}

theorem fee_le_ticket (hx : G.c.Dives F S x)
    (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    {A : G.c.Cut X} {U : G.c.Cut (X ⊗ₒ E)} (hE : G.c.rank E = 1) (hu : U ≤ G.c.wr A E) :
    G.c.fee x A f B ≤ G.ticket A f B U S := by
  obtain ⟨D, hD, e, h⟩ := hx.witness
  let y := x.val ≫ₐ Y ◁ₐ e.hom ≫ₐ (tAssoc ..).inv
  have hy : G.c.Leads ⊤ y (G.c.wr S D) := h
  let p := (X ⊗ₒ E) ◁ₐ y ≫ₐ (tAssoc ..).inv
  let q := p ≫ₐ swim f E F ▷ₐ D
  let B' := G.c.wr (G.c.wr B (E ⊗ₒ F)) D
  have hp : G.c.Leads (G.c.wr U x.carrier) p (G.c.wr (G.rect U S) D) :=
    (leads_rect (G.c.moves_aid U).leads hy).seq (G.assoc_wr U S D).inv.leads
  calc
    _ = G.c.cost (G.c.wr (G.c.wr A E) x.carrier) q B' := by
      have i := ((G.c.assoc_wr_wr A x.carrier E).seq (G.c.wl_wr A (tBraid ..).hom_isIso)).seq
        (G.c.assoc_wr_wr A E x.carrier).inv
      have j := (G.c.assoc_wr_wr B x.carrier E).seq (G.c.wl_wr B (tBraid ..).hom_isIso)
      have k := j.seq (G.c.wl_wr B ((show (E ◁ₐ e.hom).IsIso from (tLeft E).map_isIso e.hom_isIso).seq
        (tAssoc ..).inv_isIso))
      unfold fee
      rw [← mul_one (G.c.cost ..), ← hE, ← G.c.cost_wr]
      apply i.cost (k.seq (G.c.assoc_wr_wr B (E ⊗ₒ F) D).inv)
      unfold q p y swim plug
      strings
    _ ≤ G.c.cost (G.c.wr U x.carrier) q B' + (G.c.size A - G.c.size U) := by
      have low := G.c.cost_loss (B := B') q (G.c.wr_mono hu) le_rfl
      rwa [G.c.size_wr, G.c.size_wr, G.c.size_wr, hx.rank, hE, mul_one, mul_one, mul_one,
        sub_self, add_zero] at low
    _ ≤ _ := by
      rw [ticket, add_comm (G.c.size A - _)]
      refine add_le_add ?_ le_rfl
      unfold q
      rw [G.c.cost_seq, ← mul_one (G.c.cost (G.rect U S) ..), ← hD, ← G.c.cost_wr]
      exact G.c.cost_mono _ hp le_rfl

theorem Star.sharp (h : G.Star F S x)
    (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ E, ∃ U ≤ G.c.wr A E, G.c.rank E = 1 ∧ G.ticket A f B U S ≤ G.c.fee x A f B + ε := by
  obtain ⟨E, U, V, hE, hu, hv, hw, low⟩ := h.hall A f B he
  refine ⟨E, U, hu, hE, le_trans ?_ low⟩
  unfold ticket cost
  rw [size_wr, G.c.isRank.tensor, hE, h.floats.rank, mul_one, mul_one]
  exact add_le_add le_rfl (sub_le_sub (G.c.size_mono (sup_le hw hv)) le_rfl)

theorem Star.of_sharp (hF : G.c.Floats F) (hx : G.c.Dives F S x)
    (hh : ∀ {X Z : N} (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
      {ε : ℝ}, 0 < ε →
      ∃ E, ∃ U ≤ G.c.wr A E, G.c.rank E = 1 ∧ G.ticket A f B U S ≤ G.c.fee x A f B + ε) :
    G.Star F S x where
  toDives := hx
  floats := hF
  beats x' hx' := {
    rank := hx.rank
    rank' := hx'.rank
    le A f B := le_of_forall_pos_le_add fun _ he => by
      obtain ⟨_, _, hu, hE, h⟩ := hh A f B he
      exact (fee_le_ticket hx' f B hE hu).trans h }
  hall A f B _ he := by
    obtain ⟨E, U, hu, hE, h⟩ := hh A f B he
    unfold ticket cost at h
    rw [size_wr, G.c.isRank.tensor, hE, hF.rank, mul_one, mul_one] at h
    exact ⟨E, U,_, hE, hu, le_sup_right, le_sup_left, h⟩

/-! ### Criterion at a single window -/

section
variable [SemiRotorKit.{u, v}] {P : N}

/-- Read a rotor through an arrow `p`, allowing a rank-one spectator
on the rotor. -/
theorem star_of_rotor (hR : ∀ r : ℝ, 0 < r → ∃ M, G.c.rank M = r)
    (hF : G.c.Floats F) {p : Mor P (Y ⊗ₒ F)} (hx : G.c.Reads F p x) :
    G.Star F (G.c.map p ⊤) x := by
  apply Star.of_sharp hF hx.dives
  obtain ⟨w, hw, D, hD, i, j, e⟩ := hx
  intro X Z A f B ε he
  let g := plug p f
  let C0 := G.c.wr B F
  have price : G.c.fee x A f B = G.c.fee w A g C0 := by
    have s := (G.c.wl_wr A i.hom_isIso).seq (G.c.assoc_wr_wr ..).inv
    have t := ((G.c.wl_wr B j.hom_isIso).seq (G.c.assoc_wr_wr ..).inv).seq
      (G.c.assoc_wr_wr ..).inv
    rw [← mul_one (G.c.fee w ..), ← hD]
    unfold fee
    rw [← G.c.cost_wr]
    apply s.cost t
    trans X ◁ₐ (x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ (tAssoc ..).inv ≫ₐ
      ((tAssoc X Y F).inv ≫ₐ f ▷ₐ F) ▷ₐ (w.carrier ⊗ₒ D) ≫ₐ (tAssoc ..).inv
    · unfold plug
      strings
    · rw [e]
      unfold g plug
      strings
  obtain ⟨E, U, V, hE, hu, hv, h, low⟩ := G.rotor_hall hR hw A g C0 he
  -- Carried wire (Z ⊗ F) ⊗ E
  have c : G.c.cost (G.rect U (G.c.map p ⊤)) (swim f E F) (G.c.wr B (E ⊗ₒ F)) =
      G.c.cost (G.c.wr U P) (castAlong g E) (G.c.wr C0 E) := by
    have input : G.rect U (G.c.map p ⊤) = G.c.map (_ ◁ₐ p) (G.c.wr U P) := by
      rw [wr_eq, map_rect, map_aid]
    rw [input, ← cost_seq]
    have s := G.c.moves_aid (G.c.wr U P)
    have t := (G.c.wl_wr B (tBraid E F).hom_isIso).seq (G.c.assoc_wr_wr ..).inv
    apply s.cost t
    unfold g swim castAlong plug
    strings

  refine ⟨E, U, hu, hE, ?_⟩
  rw [ticket, c, price, cost, G.c.size_wr, hE, mul_one]
  exact le_trans (add_le_add le_rfl (sub_le_sub (G.c.size_mono (sup_le h hv)) le_rfl)) low

end

/-! ### Removing a cylindrical extension -/

theorem ticket_swell {D : N} (hD : G.c.rank D = 1)
    (S : G.c.Cut (Y ⊗ₒ F)) (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z)
    (B : G.c.Cut Z) (U : G.c.Cut (X ⊗ₒ E)) :
    G.ticket A f B U (G.c.swell S D) = G.ticket A f B U S := by
  have s := G.c.moves_map (G.c.wr S D) (tAssoc ..).hom_isIso
  unfold ticket
  congr 1
  symm
  rw [← mul_one (G.c.cost (G.rect U S) ..), ← hD, ← G.c.cost_wr]
  apply ((G.assoc_wr ..).seq (moves_rect (G.c.moves_aid U) s)).cost
    ((G.c.assoc_wr_wr ..).seq (G.c.wl_wr B (tAssoc ..).hom_isIso))
  unfold swim plug
  strings

theorem Star.drop {D : N} (hD : G.c.rank D = 1) (hF : G.c.Floats F)
    (hx : G.Star (F ⊗ₒ D) (G.c.swell S D) x) : G.Star F S x := by
  apply Star.of_sharp hF (hx.toDives.drop hD)
  intro X Z A f B ε he
  obtain ⟨E, U, hu, hE, h⟩ := hx.sharp A f B he
  rw [ticket_swell hD] at h
  exact ⟨E, U, hu, hE, h⟩

/-! ### Construction -/

variable {P : N}

variable [SemiRotorKit.{u, v}]

theorem Ready.exists_star_map (r : G.Ready)
    (h : G.c.Floats F) (p : Mor P (Y ⊗ₒ F)) :
    ∃ x : Spigot Y, G.Star F (G.c.map p ⊤) x := by
  obtain ⟨x, hx⟩ := exists_reads h r.rotors p
  exact ⟨x, star_of_rotor r.ranks h hx⟩

theorem Ready.exists_star (r : G.Ready)
    (h : G.c.Floats F) (S : G.c.Cut (Y ⊗ₒ F)) : ∃ x : Spigot Y, G.Star F S x := by
  obtain ⟨D, P, hD, p, hp⟩ := r.covers S
  obtain ⟨x, hx⟩ := r.exists_star_map (h.tensor hD) (p ≫ₐ (tAssoc ..).hom)
  rw [Palet.map_seq, hp] at hx
  exact ⟨x, Star.drop hD.rank h hx⟩

theorem rotor_star (r : G.Ready) {x : Spigot Y} (hx : x.Rotor G.c.rank) :
    G.Star (tUnit N) ⊤ x := by
  obtain ⟨p, hi, h⟩ := reads_unit hx (.refl _)
  rw [← G.c.map_top hi]
  exact star_of_rotor r.ranks (floats_unit _) h

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget
open scoped Ac
open Palet

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {G : Gadget N C} {X Y Z X' Y' Z' F : N}
variable {S : G.c.Cut (Y ⊗ₒ F)} {x : Spigot Y}

/-- A star pushes along any parameter arrow. -/
theorem Star.jet (hx : G.Star F S x) (q : Mor Y Y') :
    G.Star F (G.c.map (q ▷ₐ F) S) (Palet.jet x q) := by
  apply Star.of_sharp hx.floats (hx.toDives.jet q)
  intro X Z A f B ε he
  obtain ⟨E, U, hu, hE, h⟩ := hx.sharp A (X ◁ₐ q ≫ₐ f) B he
  refine ⟨E, U, hu, hE, ?_⟩
  suffices G.ticket A f B U (G.c.map (q ▷ₐ F) S) = G.ticket A (X ◁ₐ q ≫ₐ f) B U S by
    rw [this]
    have k : plug (Palet.jet x q).val f = plug x.val (X ◁ₐ q ≫ₐ f) := by
      simp only [plug, Palet.jet]; strings
    rw [fee,k]
    exact h
  unfold ticket
  congr 1
  have g : G.rect U (G.c.map (q ▷ₐ F) S) =
      G.c.map (_ ◁ₐ (q ▷ₐ F)) (G.rect U S) := by
    rw [map_rect, G.c.map_aid]
  rw [g, ← G.c.cost_seq]
  congr 1
  unfold swim plug
  strings

theorem Star.offer (hx : G.Star F S x) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z) :
    G.c.offer F S f B = G.c.fee x ⊤ f B :=
  le_antisymm
    (G.c.offer_le _ _ _ _ (G.c.cost_nonneg ..) (fun x' h => (hx.beats x' h).le ..))
    (hx.toDives.fee_le f B)

theorem Ready.offer_quotient [SemiRotorKit.{0,0}] (r : G.Ready) (h : G.c.Floats F)
    (S : G.c.Cut (Y ⊗ₒ F)) {f : Mor (X ⊗ₒ Y) Z}
    {f' : Mor (X' ⊗ₒ Y') Z'} {a : Mor X X'} {q : Mor Y Y'}
    {b : Mor Z Z'} (ha : G.c.map a ⊤ = ⊤)
    (sq : f ≫ₐ b = a ⊗ₐ q ≫ₐ f') (B' : G.c.Cut Z') :
    G.c.offer F S f (G.c.comap b B') = G.c.offer F (G.c.map (q ▷ₐ F) S) f' B' := by
  obtain ⟨x, hx⟩ := r.exists_star h S
  rw [hx.offer,(hx.jet q).offer, G.c.fee_quotient _ sq, ha]

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
