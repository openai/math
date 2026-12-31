module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flood
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedRim
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! Digit coordinates on the stable fiber. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

namespace Bearing

variable {d : pt k ⟶ stand t l f y} (b : Bearing d)

open Wring Depth

variable (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)

variable (A) in
def stone := Gauge.map (Laurent.map (fromBase A).hom.toRingHom) b.x

def roam (h : teich p k n E l A) := b.stone A * float h

lemma rat_roam [PerfectRing A p] (h : teich p k n E l A) :
    ghostGauge.rat (b.roam h) = b.run h := by
  rw [roam,stone,map_mul,ghostGauge.rat_map,rat_float]
  rfl

lemma dive_shot [PerfectRing A p] (h : teich p k n E l A) :
    (dive r hf d ≫ tagKey ..).app h = shot t (b.roam h)⁻¹ := by
  rw [shot,map_inv,rat_roam,b.dive_key]

variable (u) in
abbrev face := front (n := n) (E := E) (p := p) (k := k) t u (Nat.cast_pos.mp (r.pos.trans_le r.le))

variable (u) in
abbrev rear := back (n := n) (E := E) (p := p) (k := k) l u (Nat.cast_pos.mp r.pos)


def cap (u : ℕ) : teich p k n E (l+(u-t)) ⟶ isoJet p k n E u where
  app x := ofGauge _ (latSpace.std p n E _)
    ((b.run ((face u r).app x))⁻¹ * swing.app ((rear u r).app x))
  naturality φ x := by
    rw [map_ofGauge,latSpace.map_std,Gr.base_mul,Gr.base_inv,map_run]
    simp only [← Hom.naturality]

lemma cap_shot [PerfectRing A p] (x : teich p k n E (l+(u-t)) A) :
    (b.cap r u).app x =
      shot u ((b.roam ((face u r).app x))⁻¹ * float ((rear u r).app x)) := by
  rw [shot,map_mul,map_inv,rat_roam,rat_float]; rfl

lemma cap_low : b.cap r u ≫ isoJet.lower e = face u r ≫ dive r hf d ≫ tagKey .. := by
  apply PerfectLocal.hom_ext p
  intro B _ x
  rw [Space.comp_app,Space.comp_app,cap_shot,b.dive_shot]
  apply low_shot
  exact blank _ x

def lip : teich p k n E (l+(u-t)) ⟶ rim r hf d e :=
  pb.lift (b.cap r u) (face u r) (b.cap_low r hf e)

instance : IsIso (b.lip r hf e) := by
  apply PerfectEquiv.isIso (p := p)


  intro A _
  constructor
  · intro x y h
    have i : (face u r).app x = (face u r).app y := congrArg (fun z => z.val.2) h
    have j : (b.cap r u).app x = (b.cap r u).app y := congrArg (fun z => z.val.1) h
    rw [cap_shot,cap_shot,i] at j
    exact split_inj _ _ i (shot_inj _ j)
  · rintro ⟨⟨i,h⟩,z⟩
    obtain ⟨y,hy,hi⟩ := high_shot e (Nat.cast_pos.mp r.pos) (z.trans (b.dive_shot r hf h))
    obtain ⟨x,h₁,h₂⟩ : ∃ x, (face u r).app x = h ∧ (rear u r).app x = y :=
      split_surj _ _ _ _ hy
    refine ⟨x, Subtype.ext (Prod.ext ?_ h₁)⟩
    change (b.cap r u).app x = i
    rw [cap_shot,h₁,h₂,hi]

lemma lip_zero : (teich.origin .. ≫ b.lip r hf e) ≫ pb.snd .. = teich.origin .. :=
  front_zero (Nat.cast_pos.mp (r.pos.trans_le r.le))

end Bearing
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
