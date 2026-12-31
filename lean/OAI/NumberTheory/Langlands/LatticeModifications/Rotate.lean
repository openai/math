module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps

/-! # Rotation of a suffix -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : E ≃ E} {u v : List (Step n E)} {l m : ℕ∞}
    {A B : CommAlgCat.{0} k} (h : Room v m l) (x : uAtlas p k σ (u++v) l A)

abbrev backwards := (reverse ..).app x.clutch

lemma backwards_src : (src ..).app (backwards x) = x.path.right.tgt := by
  rw [backwards, src_reverse_app, x.finish]; rfl

lemma backwards_tgt : (tgt ..).app (backwards x) = x.base := by
  rw [backwards, tgt_reverse_app, x.start]; rfl

include h

lemma canTurnJet : CanShift m (backwards x) x.path.right.src :=
  ⟨_,by rw [backwards_src]; exact (chain.near x.path.right).symm,h⟩

lemma canTurn : CanTransport (backwards x) x.path.right := by
  have c : CanTransport (backwards x) ((chain.rev ..).app x.path.right) :=
    canTransport (backwards_src x) (by
      simpa [Room] using h.mono (show 0 ≤ m from bot_le) le_rfl)
  intro i
  by_cases hi : v.length ≤ i
  · rw [x.path.right.v_last i hi]
    exact c.src
  have hh := c (v.length-i)
  change CanCarry _ (x.path.right.v (v.length-(v.length-i))) at hh
  simpa only [Nat.sub_sub_self (show i ≤ v.length by omega)] using hh

variable [Finite E]

def turn := transport (backwards x) x.path.right (canTurn h x)
def turnJet := shift _ _ _ (canTurnJet h x)

lemma turn_tgt : (turn h x).tgt = x.base := by
  erw [turn,transport_tgt]
  exact (carry_congr rfl (backwards_src x).symm _ (canCarry_src _)).trans
    ((carry_src _).trans (backwards_tgt x))

lemma turnJet_src : (src ..).app (turnJet h x) = x.path.right.src := src_shift ..

lemma turnJet_tgt : (tgt ..).app (turnJet h x) = (turn h x).src := tgt_shift ..

lemma map_turn (φ : A ⟶ B) :
    (chain ..).map φ (turn h x) = turn h ((uAtlas ..).map φ x) := by
  erw [turn,map_transport]
  simp only [backwards,← Hom.naturality]
  rfl

lemma map_turnJet (φ : A ⟶ B) :
    (isoJet ..).map φ (turnJet h x) = turnJet h ((uAtlas ..).map φ x) := by
  rw [turnJet,map_shift]
  simp only [backwards,← Hom.naturality]
  rfl

def swing : uAtlas p k σ (v.map (Step.map σ) ++ u) m A where
  base := (turn h x).src
  path := ((chain.F p k 1 σ v).app (turn h x)).append x.path.left (by
    rw [chain.F_app_tgt,turn_tgt]
    exact x.src.symm)
  clutch := (reverse ..).app (turnJet h x)
  src := chain.F_app_src ..
  start := (src_reverse_app _).trans (turnJet_tgt h x)
  finish := (tgt_reverse_app _).trans (turnJet_src h x)

lemma map_swing (φ : A ⟶ B) :
    (uAtlas ..).map φ (swing h x) = swing h ((uAtlas ..).map φ x) := by
  apply returnLeg.ext
  · change (latSpace ..).map φ (turn h x).src = (turn h _).src
    rw [← map_turn]; rfl
  · rw [returnLeg.map_path]
    simp only [swing, ← map_turn, Hom.naturality]
    refine Path.map_append _ _ _ _ ?_
    exact fun _ _ _ => latSpace.mapEdge φ
  · rw [returnLeg.map_clutch]
    simp only [swing, ← map_turnJet, Hom.naturality]

variable (p k σ u v) in
def rotate : uAtlas p k σ (u++v) l ⟶ uAtlas p k σ (v.map (Step.map σ) ++ u) m where
  app y := swing h y
  naturality φ x := (map_swing h x φ).symm



lemma rotate_base :
    ((rotate p k σ u v h).app x).base = (turn h x).src := rfl

lemma rotate_clutch :
    ((rotate p k σ u v h).app x).clutch = (reverse ..).app (turnJet h x) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_left :
    ((rotate p k σ u v h).app x).path.left = (chain.F p k 1 σ v).app (turn h x) := by
  simp [rotate,swing]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_right :
    ((rotate p k σ u v h).app x).path.right = x.path.left := by
  simp [rotate,swing]

variable {L : latSpace p k n E A} {g : ghostGauge p k n E A}
    (hb : x.clutch = ofGauge l L g)
include hb

set_option backward.isDefEq.respectTransparency.types false in
lemma turn_ofGauge : turn h x = (chain.ghostAc ..).act g⁻¹ x.path.right := by
  simp only [turn, backwards, hb, reverse_ofGauge, transport_ofGauge]

lemma rotate_base_ofGauge :
    ((rotate p k σ u v h).app x).base =
      (latSpace.ghostAc ..).act g⁻¹ x.path.right.src := by
  rw [rotate_base,turn_ofGauge h x hb]; rfl

lemma rotate_clutch_ofGauge :
    ((rotate p k σ u v h).app x).clutch =
      ofGauge m ((rotate p k σ u v h).app x).base g := by
  rw [rotate_clutch,rotate_base_ofGauge h x hb]
  simp only [turnJet,backwards,hb,reverse_ofGauge,shift_ofGauge,inv_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
