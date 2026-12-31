module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Clings
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Unmodified experiment

For sampling on the unmodified base (no vertical model),
here is the valid/loose model for the scale theorem;
special reduction readout independent of the auxiliary parameter,
and no clearance needed beyond selected reduction.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {D : Setting R} {F : FieldOver R.toGround}

/-- Unmodified model — use residual tags and the identity modification. -/
abbrev base (O : Layer S) : Model O 0 := Stage.trivial _

lemma base_iso (O : Layer S) : IsIso (base O).deck.special.map := by
  change IsIso (pb.snd (𝟙 O.space) O.spIncl)
  exact (pb.isPullback ..).isIso_snd_of_isIso

lemma base_valid (h : O.Valid) : (base O).Valid := by
  have := landAPI S
  have p : PQPProper (𝟙 O.space) :=
    ⟨.of_isIso _, .of_mono _, (ClosedImm.of_isIso _).universallyClosed⟩
  refine ⟨h, h.charted, p, .of_isIso (𝟙 _) _, ?_⟩
  change Dense (ptMap (𝟙 O.space) ⁻¹' O.generic)
  simpa [Set.preimage] using h.habit.dense

lemma base_loose (O : Layer S) (N : Precision S) : (base O).Loose N := by
  let T : Trait S := 0
  exact ⟨0, ⟨{
    lift x e a h := O.lift (T.nudge N 0 (O.t.app x) e) a x h (T.allowed_nudge _ _ _ _)
    over _ _ _ _ := rfl
    natural f x _ _ _ := by
      change O.space.map _ _ = _
      erw [O.map_lift]
      apply O.lift_congr _ rfl rfl
      erw [T.map_nudge, ← O.t.naturality]
      rfl
    specialize x e a _ h := by
      apply O.lift_congr _ rfl rfl
      change O.t.app x = _ at h
      change T.nudge _ _ _ _ = T.input.app _
      rw [h, T.nudge_at_zero, T.input_zero]
  }⟩⟩

open PrimeSpectrum in
private lemma crt {A : Type} [CommRing A] {s t : Set (PrimeSpectrum A)}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ a ∈ vanishingIdeal s, ∃ b ∈ vanishingIdeal t, a + b = 1 := by
  rw [← Ideal.add_eq_one_iff]
  rw [Ideal.add_eq_sup, Ideal.one_eq_top]
  rw [← zeroLocus_empty_iff_eq_top, zeroLocus_sup, zeroLocus_vanishingIdeal_eq_closure,
    zeroLocus_vanishingIdeal_eq_closure, hs.closure_eq, ht.closure_eq, hd.inter_eq]

private lemma of_clopen {σ : Type} (Y : Deck O σ)
    (hy : Topology.IsClosedEmbedding (ptMap Y.spIncl))
    (s : Y.special.gd.Pixel) (hs : IsOpen s.set)
    (Z : Set (Y.space F.ring))
    (hz : Y.Clings Z ⊤)
    (red : ∀ z ∈ Z, point (Y.space.map F.red z) ⊥ ∈ ptMap Y.spIncl '' s.set) :
    Y.Clings Z s := by
  intro A y f hf
  have hd : Disjoint (ptMap Y.spIncl '' s.set) (ptMap Y.spIncl '' s.setᶜ) :=
    Set.disjoint_image_of_injective hy.injective disjoint_compl_right
  obtain ⟨a, ha, b, hb, e⟩ := crt
    ((hy.isClosedMap _ s.closed).preimage (continuous_point y))
    ((hy.isClosedMap _ hs.isClosed_compl).preimage (continuous_point y))
    (hd.preimage _)
  rw [PrimeSpectrum.mem_vanishingIdeal] at ha hb
  obtain ⟨c, hc, bound⟩ := hz y (f * b) (by
    rintro p ⟨x, -, hex⟩
    by_cases h : x ∈ s.set
    · exact Ideal.mul_mem_right _ _ (hf p ⟨x, h, hex⟩)
    · exact Ideal.mul_mem_left _ _ (hb p ⟨x, h, hex⟩))
  refine ⟨c, hc, fun g hg => ?_⟩
  have ra : (g ≫ F.red) a = 0 := by
    apply ha (primeMap (g ≫ F.red) ⊥)
    simp only [Set.mem_preimage, primeMap_comp, ← point_map]
    exact red _ hg
  have rb : F.residue (g b : unitBall F.K) = 1 := by
    have he := congrArg (g ≫ F.red) e
    rw [map_add, ra, zero_add, map_one] at he
    exact he
  have gb : ‖(g b : unitBall F.K)‖ = 1 := by
    refine le_antisymm (g b : unitBall F.K).property (not_lt.mp fun h => ?_)
    exact one_ne_zero (rb.symm.trans (F.residue_eq_zero.mpr h))
  have := bound g hg
  rwa [map_mul, norm_mul, gb, mul_one] at this

/-- Uniform clinging to any clopen part of the special fiber. -/
theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.clings_clopen {σ : Type} (Y : Deck O σ)
    (h : O.Valid)
    (s : Y.special.gd.Pixel) (hs : IsOpen s.set)
    {Z : Set (Y.space F.ring)}
    {c : ℝ} (hc : c < 1) (hZ : ∀ x ∈ Z, ‖(Y.parameter x : unitBall F.K)‖ ≤ c)
    (red : ∀ z ∈ Z, point (Y.space.map F.red z) ⊥ ∈ ptMap Y.spIncl '' s.set) :
    Y.Clings Z s := by
  have := landAPI S
  intro A
  exact of_clopen Y (h.habit.closed.base Y.cart.flip).pt s hs Z (Y.clings_top hc hZ) red

private lemma normal_open {k : Type} [CommRing k] {X : AG.Space k}
    (hn : NormalP X)
    {s : Set X.Pt}
    (hs : ∀ x ∈ s, ∃ G ∈ irreducibleComponents _, x ∈ G ∧ G ⊆ s) :
    IsOpen s := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U, o, u, h⟩ := hn.exists_preirreducible x
  obtain ⟨G, ⟨⟨_, g⟩, m⟩, xg, gs⟩ := hs x hx
  have hg := ((isPreirreducible_iff_subset_closure_inter_open _).mp g U o ⟨x, xg, u⟩).trans
    (closure_mono Set.inter_subset_right)
  have le : closure U ⊆ G := m ⟨⟨x, hg xg⟩, h.closure⟩ hg
  exact ⟨U, subset_closure.trans (le.trans gs), o, u⟩

theorem base_tube (h : O.Valid)
    (r : Reading D O)
    (s : (base O).deck.special.gd.Pixel)
    (hs : ∀ x ∈ s.set, ∃ G ∈ irreducibleComponents _, x ∈ G ∧ G ⊆ s.set)
    {c : ℝ} (hc : c < 1) :
    ∃ Z : Set ((base O).deck.space F.ring), (base O).deck.Clings Z s ∧
      ∀ (C : Scene S F) (ct : (base O).deck.Activation r C), ‖ct.t‖ ≤ c →
        ∀ d f, point (ct.root d f 0).pt ⊥ ∈ s.set → ct.pt d f 0 ∈ Z := by
  let Y := (base O).deck
  let Z : Set (Y.space F.ring) := {z | ‖(Y.parameter z : unitBall F.K)‖ ≤ c ∧
    point (Y.space.map F.red z) ⊥ ∈ ptMap Y.spIncl '' s.set}
  have := landAPI S
  have : IsIso Y.special.map := base_iso O
  have hn := NormalP.of_iso (asIso Y.special.map) h.habit.normal_sp
  refine ⟨Z, Y.clings_clopen h s (normal_open hn hs) hc
    (fun _ hz => hz.1) (fun _ hz => hz.2), ?_⟩
  intro C ct t d f selected
  have eq : Y.parameter (ct.pt d f 0) = ct.t := ct.param d f 0
  refine ⟨eq.symm ▸ t, _, selected, ?_⟩
  rw [ptMap_point]
  exact congrArg (point · ⊥) (ct.red d f 0).symm

theorem base_read {r : Reading D O}
    {C : Scene S F} (ct : (base O).deck.Activation r C)
    (d : D.Stone) (f : C.Framed) :
    (ct.root d f 0).badge = f.pilot.badge ∧
      (base O).deck.special.map.app (ct.root d f 0).pt = r.pick f.pilot.badge.inspector d :=
  ⟨ct.badge .., (ct.event ..).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune
