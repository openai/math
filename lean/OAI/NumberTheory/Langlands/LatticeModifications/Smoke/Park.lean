module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Cell
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Parking explicit spectators as installable threads -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A

structure Park (b : J → f.A U) where
  d : Cell f U
  t : J → f.cord U
  raw (j) : PYear (b j ⊗ₒ d.val) (f.via U (t j))
  ok (j) : ∀ᶠ i in U.f, (raw j i).IsIso

namespace Park
variable {b : J → f.A U} (p : Park b) {j k : J}

abbrev atPlace (j) := f.via U (p.t j)

def rewire (j) : IsoA (b j ⊗ₒ p.d.val) (p.atPlace j) :=
  ((P).map_isIso _ _ (p.ok j)).iso

def pulse (u : p.d.Charge e) (j) : IsoA (F (b j)) (F (p.atPlace j)) :=
  ((A).addIso u _).trans ((F).iso (p.rewire j))

def shot (u : p.d.Annual) (j) : AYear (b j) (p.atPlace j) :=
  fun i => (f.W.A.addIso (u i) _).hom ≫ₐ f.W.F.map (p.raw j i)

lemma pulse_eq (u : p.d.Annual) (j) :
    (p.pulse e (p.d.paid e u) j).hom = e.toEcho.cue _ _ (p.shot u j) := by
  change _ ≫ₐ (F).map ((P).map _ _ (p.raw j)) = _
  rw [addition,e.toEcho.map,e.toEcho.seq]
  rfl

abbrev net (z : Mor (p.t j) (p.t k)) : PYear (p.atPlace j) (p.atPlace k) :=
  fun i => f.t.contract.map ((fiber U _ i).map z)

lemma net_surj : Function.Surjective (p.net (j := j) (k := k)) :=
  fun a => ⟨U.spoolMor _ _ _ a,rfl⟩

lemma via_map (z : Mor (p.t j) (p.t k)) :
    (f.via U).map z = (P).map _ _ (p.net z) := rfl

def Mirrors (u : p.d.Charge e) (a : Mor (F (b j)) (F (b k))) (z : Mor (p.t j) (p.t k)) :=
  a ≫ₐ (p.pulse e u k).hom =
    (p.pulse e u j).hom ≫ₐ (F).map ((f.via U).map z)

def Matches (g : Mor (b j) (b k)) (z : Mor (p.t j) (p.t k)) :=
  (g ▷ₐ p.d.val) ≫ₐ (p.rewire k).hom = (p.rewire j).hom ≫ₐ (f.via U).map z

lemma matches_iff (u : p.d.Charge e) (g : Mor (b j) (b k)) (z) :
    p.Matches g z ↔ p.Mirrors e u ((F).map g) z := by
  unfold Matches Mirrors
  rw [← Function.Injective.eq_iff
    (show Function.Injective (fun x : Mor _ _ => (F).map x) from
      fun _ _ h => e.toEcho.scales.faithful_one h)]
  simp only [AF.map_seq,← (A).openR_passive u]
  rw [Active.openR,← ((A).addIso u (b j)).hom_isIso.cancel_left]
  simp only [pulse,IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc,IsoA.hom_inv_seq]

def Plays (u : p.d.Annual) (a : AYear (b j) (b k)) (z : Mor (p.t j) (p.t k)) :=
  ∀ᶠ i in U.f, a i ≫ₐ p.shot u k i =
    p.shot u j i ≫ₐ f.W.F.map (p.net z i)

lemma mirrors {u a} {z : Mor (p.t j) (p.t k)} (w : p.Plays u a z) :
    p.Mirrors e (p.d.paid e u) (e.toEcho.cue _ _ a) z := by
  rw [Mirrors,pulse_eq,pulse_eq,p.via_map,e.toEcho.map,e.toEcho.seq,e.toEcho.seq]
  exact (Q).map_congr_ae _ _ w

/-- A passive annual representative can be plugged directly into a given parking. -/
lemma rewired (g : PYear (b j ⊗ₒ p.d.val) (b k ⊗ₒ p.d.val)) :
    ∃ z, ∀ᶠ i in U.f,
      g i ≫ₐ p.raw k i = p.raw j i ≫ₐ p.net z i := by
  classical
  obtain ⟨z,hz⟩ := p.net_surj (j := j) (k := k) (fun i =>
    if h : (p.raw j i).IsIso then h.iso.inv ≫ₐ g i ≫ₐ p.raw k i else 0)
  refine ⟨z, (p.ok j).mono fun i hi => ?_⟩
  rw [congrFun hz i,dite_eq_left hi]
  exact (hi.iso.hom_inv_seq _).symm

lemma plays {u a} {g : PYear (b j ⊗ₒ p.d.val) (b k ⊗ₒ p.d.val)} (w : Opens u a g) :
    ∃ z, p.Plays u a z := by
  obtain ⟨z,hz⟩ := p.rewired g
  refine ⟨z,(w.and hz).mono fun i ⟨wi,hi⟩ => ?_⟩
  unfold shot
  rw [Mor.seq_assoc,← AF.map_seq,← hi,AF.map_seq,wi,Active.openR]
  simp only [Mor.seq_assoc,IsoA.hom_inv_seq]

lemma annual (g : PYear (b j) (b k)) :
    ∃ z, p.Matches ((P).map _ _ g) z ∧
      ∀ᶠ i in U.f, (g i ▷ₐ p.d.val.rep i) ≫ₐ p.raw k i = p.raw j i ≫ₐ p.net z i := by
  obtain ⟨z,h⟩ := p.rewired (fun i => g i ▷ₐ p.d.val.rep i)
  refine ⟨z,?_,h⟩
  rw [Matches,p.via_map,← (P).map_whiskerRight]
  change _ ≫ₐ (P).map _ _ (p.raw k) = (P).map _ _ (p.raw j) ≫ₐ _
  rw [← (P).map_seq,← (P).map_seq]
  exact (P).map_congr_ae _ _ h


lemma shot_supports (u : p.d.Annual) (j i) (r)
    (h : f.W.stored.Supports r (u i).hom) :
    f.W.stored.Supports r (p.shot u j i) :=
  (h.addIso _).seq (f.W.stored.supports_passive _ _)

lemma pulse_supports (u : p.d.Charge e) (j) (r)
    (h : e.toEcho.d.Supports r u.hom) :
    e.toEcho.d.Supports r (p.pulse e u j).hom :=
  (h.addIso _).seq (e.toEcho.d.supports_passive _ _)


end Park

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
