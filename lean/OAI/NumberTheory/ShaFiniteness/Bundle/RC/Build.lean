module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

import OAI.NumberTheory.ShaFiniteness.Bundle.Build
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Kit
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Graph
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Deck
import OAI.NumberTheory.RankCircuits.Square.WC.Pole

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


variable {F J : Contour D M}

namespace Seed
variable (s : d.Seed a F) (z : d.Seed b J)

abbrev stamp : d.Stamp F := ⟨_,_,a,s⟩

theorem graph_grade [C.Compact] [R.Graded] [D.Strict]
    (f : X ⟶ₕ Y) (w : d.Seed (a.prod b) J)
    {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    s.deg ⊤ ≤ w.deg (w.cold.cut f.graph) + ↑r := by
  have k := s.grade w ((HX.Hom.id X).pair f) (s.cold.cut ⊤) (w.cold.cut ⊥) (r := r)
    (by rtrop only [h,a.pole_pair a b (HX.Hom.id X) f,a.pole_id])
  have e : ((HX.Hom.id X).pair f).preimage ⊥ = ⊥ := by
    ext; simp +contextual [HX.Obj.El.ext_iff]
  rw [← s.cold.cut_preimage w.cold, ← s.cold.cut_image w.cold,e,
    ← HX.Hom.graphOver_eq_image, HX.Hom.graphOver_top,
    s.cold.cut_bot, w.cold.cut_bot,s.cold.cut_top,
    top_inf_eq,sup_bot_eq,w.deg_bot,s.deg_bot,add_zero,zero_add] at k
  exact k

end Seed

namespace Funds
variable [C.Compact] [R.Graded] [R.IsFree]
  [D.Full] [D.Bounded] [∀ v, (hotStage v).Full] [∀ v, (hotStage v).Bounded]
  (p : d.Funds wt)
  (s : d.Seed a F) (z : d.Seed b J)

theorem fee (f : X ⟶ₕ Y) {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    (p.kit.bundle s.stamp).Fee (p.kit.bundle z.stamp) (s.cold.map z.cold f) r := by
  rw [Bundle.Fee, Kit.deg_bundle, Kit.deg_prod_bundle]
  rw [← s.cold.cut_graph z.cold f]
  exact s.graph_grade f (s.stamp.prod z.stamp).label.s h

theorem sync (v : FinPlace K) {f g} (h : a.Spec b (std v.1) f g) :
    (p.kit.bundle s.stamp).Sync (p.kit.bundle z.stamp) (s.cold.map z.cold f) v
      ((s.hot v).map (z.hot v) g) := by
  intro x y
  rw [Kit.red_prod_bundle]
  rw [← s.cold.cut_graph z.cold f]
  have e : (p.kit.prod s.stamp z.stamp).red v ((s.cold.prod z.cold).cut f.graph)
      = ((s.hot v).map (z.hot v) g).graph := by
    apply Heat.Link.Models.graph
    rw [← h.graph]
    exact (s.stamp.prod z.stamp).label.s.red v f.graph
  rw [e]
  exact Tower.Hom.mem_graph _


def portal : RCPortal V p.kit.build where
  toDeck := d
  weight := p.weight
  contourLaw := d.contourLaw
  coat u := p.kit.coat u.stamp
  bias₀ u := Relax.bias u.cap
  lower₀ u U _ h := (u.lower U h).trans (p.kit.deg_bundle u.stamp _).ge
  attain₀ u _ _ h := u.relax.attain ((p.kit.deg_bundle u.stamp _).symm.trans h)
  fee₀ u w f _ h := p.fee u w f h
  sync₀ u w v _ _ h := p.sync u w v h

end RCPortal.Deck.Funds

public instance [StagePortalTheory] : RCPortalTheory where
  create V wt k deep pays any := by
    obtain ⟨X,Y,_⟩ := id any
    let y := Y (std (⟨2,Nat.prime_two⟩ : Nat.Primes))
    obtain ⟨_,_,_,_,_,_,_,unit,⟨d⟩⟩ := RCPortal.exists_deck X y V deep pays
    have p : d.Funds wt := ⟨fun _ => unit,k,any⟩
    exact ⟨p.kit.build,inferInstance,⟨p.portal⟩⟩

end OAI.NumberTheory.ShaFiniteness
