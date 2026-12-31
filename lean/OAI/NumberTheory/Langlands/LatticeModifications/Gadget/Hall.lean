module

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# The Hall test in a window

The module action is exact on objects killed at this width. Apply the rotor
theorem there and transport its cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands

universe u v
open scoped Ac
open Depths Palet

variable {N : Ac.{u}} [Tensor N]
variable {C : Ac.{v}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

/-- Action with spectator `E`. -/
@[expose] public def castAlong (f : Mor (X ⊗ₒ Y) Z) (E : N) :
    Mor ((X ⊗ₒ E) ⊗ₒ Y) (Z ⊗ₒ E) :=
  (tAssoc ..).hom ≫ₐ plug (tBraid ..).hom f

section Killed

def ax (A : C) (X Y : N) :=
  (tAssoc A (G.ev X) (G.ev Y)).trans ((tLeft A).iso (G.ev.mul X Y))

theorem ax_hom (A : C) (X Y : N) :
    (G.ax A X Y).hom = (tAssoc ..).hom ≫ₐ A ◁ₐ (G.ev.mul X Y).hom := rfl

theorem ax_nat {A B : C} {E : N} (f : Mor A B) (g : Mor X Y) (h : Mor Z E) :
    (f ⊗ₐ G.ev.map g) ⊗ₐ G.ev.map h ≫ₐ (G.ax ..).hom =
      (G.ax ..).hom ≫ₐ f ⊗ₐ G.ev.map (g ⊗ₐ h) := by
  rw [ax_hom, ax_hom, Mor.seq_assoc, raₐ% tAssoc_nat, ← tMap_seq, ← tMap_seq,
    Mor.seq_aid, Mor.aid_seq, G.ev.mul_nat]

theorem ax_pent (A : C) (X Y Z : N) :
    (G.ax A X Y).hom ⊗ₐ G.ev.map (aid Z) ≫ₐ (G.ax ..).hom ≫ₐ
      A ◁ₐ G.ev.map (tAssoc ..).hom =
    (G.ax (A ⊗ₒ G.ev X) Y Z).hom ≫ₐ (G.ax ..).hom := by
  simp only [ax_hom, Mor.seq_assoc, G.ev.map_aid, wr_seq]
  rw [raₐ% tAssoc_nat, ← wl_seq, ← wl_seq, G.ev.assoc]
  rw [wl_seq, raₐ% tPentagon]
  have r : (A ⊗ₒ G.ev X) ◁ₐ (G.ev.mul Y Z).hom ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ A ◁ₐ G.ev X ◁ₐ (G.ev.mul Y Z).hom := by
    rw [← tAssoc_nat, tMap_aid]
  rw [raₐ% r, wl_seq]

def slice : FullSub C where
  mem := Killed G.c.W
  zero := killed_zero _
  add := Killed.bip

instance : G.slice.Stable :=
  G.slice.stable_of_chosen (fun _ hx _ => Killed.sub hx _) (fun _ _ hy => Killed.quot hy _)

@[instance_reducible] def small : SemiAct G.slice.cat N where
  obj A X := ⟨_, G.killed_tensor A.val X⟩
  map f g := G.slice.incl.map f ⊗ₐ G.ev.map g
  map_aid := ((tensorBi C).pre G.slice.incl G.ev.toAF).map_aid
  map_seq := ((tensorBi C).pre G.slice.incl G.ev.toAF).map_seq
  add_map := ((tensorBi C).pre G.slice.incl G.ev.toAF).add_map
  map_add := ((tensorBi C).pre G.slice.incl G.ev.toAF).map_add
  assoc A X Y := G.slice.liftIso (G.ax A.val X Y)
  assoc_nat f g h := G.ax_nat (G.slice.incl.map f) g h

def length : Length G.slice.cat ℝ where
  toFun A := len C A.val
  zero := (len C).zero
  add h := (len C).add (G.slice.incl_exact h)
  nonneg _ := (len C).nonneg _

theorem spec : G.small.RotorSpec G.c.rank G.length where
  rank := G.c.isRank
  coherent := ⟨fun A X Y Z => G.ax_pent A.val X Y Z⟩
  len A X := G.len_tensor A.property X
  right_exact X := by
    intro A B D f g h
    apply G.slice.incl_faithful.of_map_shortExact
    change ShortExactA (G.slice.incl.map f ⊗ₐ G.ev.map (aid X))
      (G.slice.incl.map g ⊗ₐ G.ev.map (aid X))
    rw [G.ev.map_aid]
    exact G.whisker_short (G.slice.incl_exact h) B.property X

theorem length_sb {A} (U : Sb A) :
    (len C).sb (G.slice.incl.sub U) = G.length.sb U :=
  (len C).rk_monic (G.slice.incl_exact.map_monic U.incl_monic)

theorem length_rk {A B} (f : Mor A B) :
    (len C).rk (G.slice.incl.map f) = G.length.rk f := by
  rw [Length.rk, ← G.slice.incl_exact.sub_range, G.length_sb]
  rfl

theorem length_whisker {A : G.slice.cat} (U : Sb A) (Y : N) :
    (tRight (G.ev Y)).sub (G.slice.incl.sub U) =
      G.slice.incl.sub ((G.small.right Y).sub U) := by
  rw [← U.range_incl, G.slice.incl_exact.sub_range,
    (G.spec.right_exact Y).sub_range]
  rw [(tRight_rightExact _).sub_range, G.slice.incl_exact.sub_range]
  change _ = (G.slice.incl.map U.incl ⊗ₐ G.ev.map (aid Y)).range
  rw [G.ev.map_aid]
  rfl

variable (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)

abbrev subObj : G.slice.cat := ⟨A.obj, (G.killed X).sub A⟩

abbrev quotObj : G.slice.cat := ⟨B.quot, (G.killed Z).quot B⟩

def i (E : N) : Mor (A.obj ⊗ₒ G.ev E) (G.ev (X ⊗ₒ E)) :=
  A.incl ▷ₐ G.ev E ≫ₐ (G.ev.mul ..).hom

def q (E : N) : Mor (G.ev (Z ⊗ₒ E)) (B.quot ⊗ₒ G.ev E) :=
  (G.ev.mul ..).inv ≫ₐ B.proj ▷ₐ G.ev E

theorem i_monic (E : N) : (G.i A E).Monic :=
  (G.whisker_short A.short (G.killed X) E).monic.seq (G.ev.mul ..).hom_monic

theorem q_epic (E : N) : (G.q B E).Epic :=
  (G.ev.mul ..).inv_epic.seq (G.whisker_short B.short (G.killed Z) E).epic

theorem i_range (E : N) : (G.i A E).range = G.c.wr A E := by
  rw [i, Mor.range_seq, wr_eq, rect, rectangle, Sb.tensor_top]
  rfl

theorem q_ker (E : N) : (G.q B E).ker = G.c.wr B E := by
  rw [q, Mor.ker_seq, ← (G.whisker_short B.short (G.killed Z) E).exact.range,
    ← i_range, i, Mor.range_seq]
  exact (G.ev.mul Z E).symm.pull_eq_push _

def clip : Mor (G.small (G.subObj A) Y) (G.quotObj B) :=
  G.slice.liftMor (G.i A Y ≫ₐ G.ev.map f ≫ₐ B.proj)

theorem i_nat {E F : N} (g : Mor E F) :
    G.i A E ≫ₐ G.ev.map (X ◁ₐ g) =
      A.obj ◁ₐ G.ev.map g ≫ₐ G.i A F := by
  rw [i, Mor.seq_assoc, ← G.ev.mul_nat, G.ev.map_aid, i, raₐ% wr_seq_wl, raₐ% wl_seq_wr]

theorem i_assoc (E F : N) :
    G.i A E ▷ₐ G.ev F ≫ₐ (G.ev.mul ..).hom ≫ₐ G.ev.map (tAssoc ..).hom =
      (G.ax A.obj E F).hom ≫ₐ G.i A (E ⊗ₒ F) := by
  simp only [i, wr_seq, Mor.seq_assoc, ax_hom, G.ev.assoc]
  rw [raₐ% tAssoc_nat, tMap_aid, raₐ% wr_seq_wl, raₐ% wl_seq_wr]

theorem clip_insert {E F : N} (g : Mor E (Y ⊗ₒ F)) :
    G.slice.incl.map (G.small.insert g (G.clip A f B)) =
      G.i A E ≫ₐ G.ev.map (plug g f) ≫ₐ G.q B F := by
  have h : G.i A (Y ⊗ₒ F) ≫ₐ G.ev.map (tAssoc ..).inv =
      (G.ax ..).inv ≫ₐ G.i A Y ▷ₐ G.ev F ≫ₐ (G.ev.mul ..).hom := by
    apply (G.ax A.obj Y F).hom_isIso.cancel_left.mp
    rw [← raₐ% G.i_assoc, ← G.ev.map_seq, IsoA.hom_inv, G.ev.map_aid,
      Mor.seq_aid, IsoA.hom_inv_seq]
  change A.obj ◁ₐ G.ev.map g ≫ₐ (G.ax ..).inv ≫ₐ
    (G.i A Y ≫ₐ G.ev.map f ≫ₐ B.proj) ⊗ₐ G.ev.map (aid F) = _
  simp only [plug, q, G.ev.map_aid, G.ev.map_seq, wr_seq, Mor.seq_assoc]
  rw [raₐ% G.i_nat, raₐ% h, ← raₐ% G.ev.mul_nat, G.ev.map_aid, IsoA.hom_inv_seq]

theorem clip_carried (E : N) :
    G.slice.incl.map (G.small.carried (G.clip A f B) E) =
      G.i A E ▷ₐ G.ev Y ≫ₐ (G.ev.mul ..).hom ≫ₐ
        G.ev.map (castAlong f E) ≫ₐ G.q B E := by
  rw [SemiAct.carried, G.slice.incl.map_seq, clip_insert, castAlong, G.ev.map_seq,
    Mor.seq_assoc, raₐ% G.i_assoc]
  rfl

theorem clip_rk (x : Spigot Y) :
    G.length.rk (G.small.insert x.val (G.clip A f B)) = G.c.fee x A f B := by
  rw [← length_rk, clip_insert, Length.rk, ← Mor.seq_assoc, Mor.range_seq, Mor.range_seq,
    i_range, fee, G.c.cost_map]
  have h := (len C).sb_push_add (G.q B x.carrier)
    (G.c.map (plug x.val f) (G.c.wr A x.carrier))
  rw [q_ker] at h
  exact eq_sub_of_add_eq h

theorem hall_unscaled [SemiRotorKit.{u,v}] {x : Spigot Y} (hx : x.Rotor G.c.rank)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (U : G.c.Cut (X ⊗ₒ E)) (V : G.c.Cut (Z ⊗ₒ E)),
      0 < G.c.rank E ∧ U ≤ G.c.wr A E ∧ G.c.wr B E ≤ V ∧
      G.c.Leads (G.c.wr U Y) (castAlong f E) V ∧
      G.c.size (G.c.wr A E) - G.c.size U + (G.c.size V - G.c.size (G.c.wr B E)) ≤
        (G.c.fee x A f B + ε) * G.c.rank E := by
  obtain ⟨E,U,V,hE,h,low⟩ := (SemiRotorKit.rotor G.spec hx).hall (G.clip A f B) he
  refine ⟨E, (G.i A E).push (G.slice.incl.sub U), (G.q B E).pull (G.slice.incl.sub V),
    hE, by rw [← i_range]; exact Mor.push_le_range ..,
    by rw [← q_ker]; exact Mor.ker_le_pull ..,
    ?_, ?_⟩
  · have h' := G.slice.incl.sub_mono h
    rw [G.slice.incl_exact.sub_push, ← length_whisker, clip_carried] at h'
    rw [Leads, map, ← Mor.push_le_iff, wr_eq, rect, rectangle, Sb.tensor_top, (tRight_rightExact _).sub_push]
    simp only [Mor.seq_push] at h'
    exact h'
  · rw [clip_rk] at low
    simp only [size]
    rw [(len C).sb_push_monic (G.i_monic _ _), (len C).sb_pull, (G.q_epic _ _).range,
      q_ker, length_sb]
    have hi : (len C).sb (G.c.wr A E) = G.length (G.small (G.subObj A) E) := by
      rw [← i_range]
      exact (len C).rk_monic (G.i_monic A E)
    rw [hi, inf_top_eq, add_sub_cancel_right, length_sb]
    exact low

end Killed

/-- Hall test through a rotor before taking any parameter cut. -/
public theorem rotor_hall [SemiRotorKit.{u,v}]
    (ranks : ∀ r : ℝ, 0 < r → ∃ M, G.c.rank M = r)
    {x : Spigot Y} (hx : x.Rotor G.c.rank)
    (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (U : G.c.Cut (X ⊗ₒ E)) (V : G.c.Cut (Z ⊗ₒ E)),
      G.c.rank E = 1 ∧ U ≤ G.c.wr A E ∧ G.c.wr B E ≤ V ∧
      G.c.Leads (G.c.wr U Y) (castAlong f E) V ∧
      G.c.size A - G.c.size U + (G.c.size V - G.c.size B) ≤ G.c.fee x A f B + ε := by
  obtain ⟨E,U,V,hE,hu,hv,h,low⟩ := G.hall_unscaled A f B hx he
  obtain ⟨D,hD⟩ := ranks _ (inv_pos.mpr hE)
  have one : G.c.rank E * G.c.rank D = 1 := by rw [hD, mul_inv_cancel₀ hE.ne']
  have i := G.c.moves_map (G.c.wr U D) (tAssoc ..).hom_isIso
  have j := G.c.moves_map (G.c.wr V D) (tAssoc ..).hom_isIso
  refine ⟨_, _, _, (G.c.isRank.tensor E D).trans one,
    (i.le (G.c.assoc_wr_wr ..)).mpr (G.c.wr_mono hu),
    ((G.c.assoc_wr_wr ..).le j).mpr (G.c.wr_mono hv), ?_, ?_⟩
  · have s := ((G.c.assoc_wr_wr U Y D).seq
      (G.c.wl_wr U (tBraid ..).hom_isIso)).seq
        ((G.c.assoc_wr_wr U D Y).inv.seq (i.wr Y))
    apply s.word j (h.wr D)
    unfold castAlong plug
    strings
  · rw [i.size, j.size, G.c.size_wr, G.c.size_wr]
    have hh := mul_le_mul_of_nonneg_right low (G.c.isRank.nonneg D)
    rw [G.c.size_wr, G.c.size_wr, add_mul, sub_mul, sub_mul] at hh
    rwa [mul_assoc (G.c.size A), mul_assoc (G.c.size B), mul_assoc (_ + ε),
      one, mul_one, mul_one, mul_one] at hh

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
