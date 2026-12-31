module

public import OAI.NumberTheory.Langlands.ViewLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.InputJet
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints

/-!
# Rank one: frames lifted along Teichmüller

For the split restriction, an approximation of the torus at rank-one
level one. To compare chains/pairs in Teichmüller frames we supply a
lattice lifting the torsor *with frames at higher level*.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space Gr

variable {p : ℕ} [Fact p.Prime]

namespace jet

variable {l u : ℕ∞} (h : 0 < l) {k R : Type} [CommRing k] [CommRing R] {E : Type}

/-- Teichmüller of residue. -/
def stampDigit : JetRing p l R →* JetRing p u R :=
  JetRing.of.toMonoidHom.comp ((WittVector.teichmuller p).comp
    (JetRing.residue h).toMonoidHom)

def stampMat :
    Matrix (Fin 1) (Fin 1) (JetRing p l R) →* Matrix (Fin 1) (Fin 1) (JetRing p u R) where
  toFun x := x.map (stampDigit h)
  map_one' := by ext i j; fin_cases i; fin_cases j; simp
  map_mul' _ _ := by ext; simp [Matrix.mul_apply]



lemma stampDigit_map {S : Type} [CommRing S] (f : R →+* S) (x : JetRing p l R) :
    stampDigit (u := u) h (JetRing.map f x) = JetRing.map f (stampDigit h x) := by
  change JetRing.of (WittVector.teichmuller p (JetRing.residue h _)) =
    JetRing.map _ (JetRing.of (WittVector.teichmuller p (JetRing.residue h _)))
  rw [JetRing.map_of,WittVector.map_teichmuller,JetRing.residue_eq,
    JetRing.coeff_map,JetRing.residue_eq]

lemma stampDigit_lower (small : l = 1) (le : l ≤ u) (x : JetRing p l R) :
    JetRing.lower le (stampDigit h x) = x := by
  subst l
  apply JetRing.ext
  intro d hd
  have : d < 1 := by exact_mod_cast hd
  obtain rfl : d = 0 := by omega
  change (JetRing.lower le (JetRing.of (WittVector.teichmuller p
    (JetRing.residue h x)))).coeff _ _ = _
  rw [JetRing.lower_of,JetRing.coeff_of,WittVector.teichmuller_coeff_zero,JetRing.residue_eq]

/-- Teichmüller of residue in rank one. -/
def stamp : jet p k 1 E l ⟶ jet p k 1 E u where
  app g e := Units.map (stampMat h) (g e)
  naturality f g := by
    refine funext fun e => Units.ext (Matrix.ext fun i j => ?_)
    exact stampDigit_map h f.hom.toRingHom ((g e).val i j)


lemma stamp_isHom : IsHom (stamp (p := p) (k := k) (E := E) (u := u) h) :=
  ⟨fun x y => funext fun e => map_mul (Units.map (stampMat h)) (x e) (y e)⟩

lemma stamp_lower (small : l = 1) (le : l ≤ u) :
    stamp (p := p) (k := k) (E := E) h ≫ lower le = 𝟙 _ :=
  hom_ext fun _ x => funext fun e => Units.ext (Matrix.ext fun i j =>
    stampDigit_lower h small le ((x e).val i j))

end jet

namespace View

open isoJet

variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]


lemma LiftAlong.lifts {D : View p k n E} {u : ℕ}
    (le : (D.l : ℕ∞) ≤ u)
    {v : jetPerf p k n E D.l ⟶ jetPerf p k n E u}
    (sec : v ≫ jetPerf.lower le = 𝟙 _) {t}
    (h : D.LiftAlong (D.pos.trans_le le) v t) : D.Lifts t := by
  obtain ⟨a,s,tg,eq⟩ := h
  refine ⟨a ≫ lower le, by rw [Category.assoc,lower_src,s],
    by rw [Category.assoc,lower_tgt,tg], ?_⟩
  intro A g x y es ey
  have e : (jetPerf.lower le).app (v.app g) = g := congrArg (·.app g) sec
  rw [← e,← jetPerf.lower_arrow D.pos]
  obtain ⟨_,ey⟩ := eq g x y es ey
  rw [Space.comp_app,Space.comp_app,ey,lower_follow]
  exact ⟨_,rfl⟩

/-- Rank-one frame lift along Teichmüller. -/
theorem lift_stamp (D : View p k 1 E) (small : D.l = 1) {u : ℕ}
    (pos : 0 < (u : ℕ∞)) :
    ∃ t, D.Lifts t ∧ D.LiftAlong pos ((jet.stamp D.pos).perfection p) t := by
  have le : (D.l : ℕ∞) ≤ u := by rw [small]; norm_cast at *
  obtain ⟨t,h⟩ := D.liftAlong pos ((jet.stamp_isHom D.pos).perfection p)
  refine ⟨t,h.lifts le ?_,h⟩
  rw [jetPerf.lower,← Hom.perfection_comp,jet.stamp_lower _ (by simp [small])]
  exact Hom.perfection_id ..

end View


/-! ## Concrete compatibility of the frames -/

variable {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {l : ℕ∞} {w : List (Step n E)}
  {A : CommAlgCat.{0} k} [PerfectRing A p]

open isoJet

lemma chain.jetAction_pt (h : JetReaches l w)
    (L : Lats p n E A) (g : Gauge n E (Ghost p A)) (x : Chain p w A) (e) :
    (jetAction p k h).act (isoJet.pt l L g) x.pt e = (x.gauge g).pt := by
  change transport _ _ _ = _
  simp only [← ofGauge_pt,transport_ofGauge]
  exact ghost_pt ..

namespace Fix

/-- Direct-sum jet transport of a fixed chain. -/
lemma jetAction_fixed (hl : 0 < l) (h : JetReaches l w)
    (a : isoJet p k 1 (E × Fin n) l A) (i : Step.Idxs w) (e) :
    (chain.jetAction p k h).act ((inputGD p k n E l).arr.app a)
      ((fixedChain p k i).app ((src ..).app a)) e =
    (fixedChain p k i).app ((tgt ..).app a) := by
  obtain ⟨L,g,rfl⟩ := exists_pt hl a
  obtain ⟨b,-,eq,m⟩ := inputGD_pt p k n E l L g
  revert e
  rw [eq,src_pt,tgt_pt,fixedChain_pt,fixedChain_pt]
  intro _
  rw [chain.jetAction_pt]
  refine chain.ext fun j => ?_
  exact congrArg Lats.pt (m (i.depth j))

end Fix
end OAI.NumberTheory.Langlands.LatticeModifications
