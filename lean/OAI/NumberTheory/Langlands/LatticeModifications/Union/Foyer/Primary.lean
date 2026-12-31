module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Recognition
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Payment
import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Team

/-!
# The primary assay

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Pad Bursary Inspector Observance LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer

variable {s : Foyer P I} {A : I → Tokens} {n : I → Marker} {d : ℝ}

omit [Serre.Available] in
private lemma Close.funded {p q : s.opening d} {k} (h : s.Close A n p q)
    (hq : s.Funded A n d k q) : s.Funded A n d k p := by
  have hs := h.add hq
  rw [zero_add] at hs
  apply squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le) _ hs
  intro i
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (s.marker_pos n i).le
  exact (rdist_triangle _ ((s.bill A d i).pull (q i (A i))) _).trans
    (add_le_add (Mor.dist_pull_le ..) le_rfl)

omit [Serre.Available] in
private lemma funded_top : s.Funded A n d ⊥ ⊤ := by
  refine tendsto_const_nhds.congr fun i => ?_
  change 0 = rdist ((s.bill A d i).pull ⊤) (s.wa.tag (s.m i) d (A i) ⊥) / _
  have eq : s.wa.tag (s.m i) d (A i) ⊥ = ⊤ :=
    Capital.voucher_bot (x := s.wa.tailor) _ _
  erw [Mor.pull_top, eq, rdist_self, zero_div]

variable [Fintype ι] {g : Rise P.l Unit}
  {D : Daylight S} {r : Reservoir} {C : Census} {j : ℕ} {a : ι → District g}
  {y : ℚ} {x : Qty}

/-- Paid mail saturations. Fund the horizontal voucher iff pass
the primary assay. -/
lemma Story.primary [Lander.PrintedKit]
    (story : s.Story D r C j a y x A n) (relay : Relay P.out P.l) (pos : 0 < d) :
    s.Primary C j a y A n d := by
  let joint (k : ι → s.Job) := Finset.univ.sup k
  have yaw : 0 ≤ y := by
    obtain ⟨_, h⟩ := story.saturate
    obtain ⟨u⟩ := story.showplay
    exact (story.flares h u d pos).yaw
  have decoded {k q} (h : s.Mails j a y A k) (f : s.Funded A n d (joint k) q)
      {u : Program C a} {v} (gl : s.glow j y A u v) : s.Decoded A n v q :=
    f.decoded story.booked relay (story.flares h u d pos) gl
  have exists_funded {k} (h : s.Mails j a y A k) : ∃ q, s.Funded A n d (joint k) q :=
    story.booked.exists_funded ((story.promoted h).fits yaw) d
  have key {k} (h : s.Mails j a y A k) (q : s.opening d) :
      s.Funded A n d (joint k) q ↔ s.Authentic C j a y A n q := by
    constructor
    · intro f
      obtain ⟨u⟩ := story.showplay
      have gl := story.flares h u d pos
      exact ⟨_, _, gl, decoded h f gl⟩
    · rintro ⟨u, v, gl, dec⟩
      obtain ⟨_, f⟩ := exists_funded h
      exact Close.funded (decoding_unique story.booked dec (decoded h f gl)) f
  obtain ⟨k, h⟩ := story.saturate
  exact {
    exists_authentic := by
      obtain ⟨_, f⟩ := exists_funded h
      exact ⟨_, (key h _).mp f⟩
    close_iff hq := by
      have fq := (key h _).mpr hq
      refine ⟨fun c => (key h _).mp (c.funded fq), ?_⟩
      rintro ⟨u, v, gl, dec⟩
      exact decoding_unique story.booked dec (decoded h fq gl)
    decodes hq _ _ gl := decoded h ((key h _).mpr hq) gl
    quotes_iff q h := key h q
    top zero := by
      apply (key h _).mp
      have e : joint k = ⊥ := bot_unique (Finset.sup_le fun i _ => (h.zero zero i).le)
      rw [e]
      exact funded_top
  }
end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
