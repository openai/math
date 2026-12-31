module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd

/-!
# Deriving slot statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Slot

open CategoryTheory.Langlands

variable [Ambient R] (h : SpecializationLaws l m)
include h
variable {B A A' : Box L} {C : R.Bundle} {Y : C.Cut}
variable {a b : Profile G} {w : ℝ}

local notation:max "J" => slotJet l m
local notation:max "P₀" => Port.slot B
local notation:max "D" => den l B w C
local notation:max "F" => l.slotK B w
local notation:max "S" => t.S B w
local notation:max "V" => C.tensor (t.S B w)

omit h [Ambient R] in
private theorem fit : (P₀).Fits w (B.profile (G := G)) := le_rfl

omit [Ambient R] in
theorem gr_eq (hy : m.Core C Y) (le : a ≤ b) (hb : b ≤ B.profile) :
    gr l B w C a b (J B w C Y) = layer l m P₀ w a b C Y :=
  (h.layers le (fit.mono hb)).grade hy hb fit

omit [Ambient R] in
theorem grade (hy : m.Core C Y) (le : a ≤ b) (hb : b ≤ B.profile) :
    Grade l m B w C Y a b := by
  have anti := h.packet.anti (fit (B := B) (G := G) (w := w)).valid le
  refine ⟨anti, AF.sub_mono _ anti, ?_, ?_, ?_⟩
  · rw [Profile.mass_sub_of_le le]
    change rk ((P₀).F l w a) - rk ((P₀).F l w b) = _
    rw [h.packet.rank (fit.mono hb),h.packet.rank (fit.mono (le.trans hb))]
    ring
  · rw [gr_eq h hy le hb,(h.layers le (fit.mono hb)).rank hy]
    exact add_sub_cancel_left ..
  · intro _ s _ x y
    rw [gr_eq h hy le hb]
    exact ((h.places fit hy s).grade le hb x y).symm

omit [Ambient R] in
theorem graded (hy : m.Code C Y) (le : a ≤ b) (hb : b ≤ B.profile)
    (ra : (S).Rational (F a)) (rb : (S).Rational (F b)) :
    GradedRational l m B w C Y a b := by
  have k := h.thick (h.packet.thick B w) hy
  refine ⟨?_,?_,?_,fun _ r => r.left_cyl C⟩ <;> rw [gr_eq h hy.1 le hb]
  · exact k.rational_layer le hb ra rb
  · exact k.degree_layer le hb ra rb
  have rf : (S).Rational (F B.profile) := by rw [h.packet.slotK_bot]; exact (S).rational_bot
  have mono : (V).sat (D b) ≤ (V).sat (D a) :=
    ((rb.left_cyl C).sat_le_sat (ra.left_cyl C)).mpr (grade h hy.1 le hb).den_anti
  have tight : (V).sat (J B w C Y) ⊔ (V).sat (D b) =
      (V).sat (jet l m P₀ w b C Y) :=
    k.restrict hb le_rfl rb rf
  rw [grCut_alt mono,tight]
  exact (k.rational_sub hb rb).sat_inf (ra.left_cyl C)


variable (ht : t.Valid) (hl : l.Valid)
include ht hl

theorem ker (le : A ≤ B) : F A.profile = (t.resG B A w).ker := by
  rw [hl.slot_res_fit ht w le le_rfl, h.packet.slotK_bot, Mor.pull_bot]

theorem splits (a : A ≤ B) (b : A' ≤ B)
    (split : A.profile ⊔ A'.profile = B.profile (G := G))
    (disj : A.profile ⊓ A'.profile = (0 : Profile G)) :
    (t.resG B A w).ker ⊓ (t.resG B A' w).ker = ⊥ ∧
      (t.S A w).rank + (t.S A' w).rank = (S).rank := by
  constructor
  · rw [← ker h ht hl a, ← ker h ht hl b, ← (hl.slot_laws ht B w).sup,
      split, h.packet.slotK_bot]
  · have u := Profile.mass_sup_add_mass_inf (G := G) A.profile A'.profile
    rw [split,disj,Profile.mass_zero,add_zero,Box.mass_profile,Box.mass_profile,Box.mass_profile] at u
    rw [ht.rankS, ht.rankS, ht.rankS, ← mul_add,u]

theorem res (hy : m.Core C Y) (le : A ≤ B) :
    (C.gen ◁ₐ t.resG B A w).push (J B w C Y) = J A w C Y := by
  change ((tLeft C.gen).map (t.resG B A w)).push _ = _
  apply ((tLeft_exact C.gen).map_epic (ht.resG_epic le w)).pull_injective
  rw [Mor.pull_push, ← (tLeft_exact _).sub_ker, ← ker h ht hl le]
  have i := Box.profile_mono (G := G) le
  exact ((h.lift fit).restrict hy i).trans
    ((h.lift (fit.mono i)).res hy (show Port.slot A ≤ P₀ from le) fit).symm

theorem theorem_slot : SlotTheorem l m where
  bottom := h.packet.slotK_bot
  top B w := h.packet.zero («P₀» := .slot B) (w := w) trivial
  rank hy B w := by
    rw [slotJet, (h.lift fit).rank hy,h.slot_den,Sb.rk_bot,zero_add,
      Box.mass_profile,ht.rankS,mul_comm]
  rational hy _ _ := (h.thick (h.packet.thick ..) hy).rational
  grade hy _ _ := grade h hy
  graded hy _ _ := graded h hy
  thin hy ε pos := by
    obtain ⟨_,u,_,c,k⟩ := h.thin hy ε pos
    exact ⟨_,u,_,c,fun B w _ _ _ le hb tn => by
      rw [gr_eq h hy le hb]; exact k le (fit.mono hb) tn⟩
  natural B w := {
    inf := fun x y => h.inf fit x y
    sup := fun x y => h.sup fit x y
    push := fun x y u => (h.push fit x y u).trans (by rw [h.slot_den,sup_bot_eq];rfl)
    pull := fun y x u => h.pull fit y x u
    clear := fun x y => (h.clear fit x y).trans (by rw [h.slot_den,sup_bot_eq];rfl)
    spectator := fun y x => h.cyl fit y x
  }
  restrict hy _ _ le _ := res h ht hl hy le
  splits i j k d _ := splits h ht hl i j k d
  restrict_sat hy _ _ le w := h.slot_res w le hy
  radix {C Y} hy {p u w} hp le B := by
    have iso := ht.radSG_iso hp B le
    have g := ((tLeft_exact C.gen).map_epic iso.epic).push_pull (J B w C Y)
    have eq : ((tLeft C.gen).map (t.radSG p B u w)).pull (J B w C Y) = J B u C Y :=
      (h.lift (fit (B := B))).rad hy hp le
    rw [eq] at g
    exact ⟨iso,g⟩
  cross hy _ _ _ _ _ _ hp cross w := h.slot_cross w hp cross hy

end Slot
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
