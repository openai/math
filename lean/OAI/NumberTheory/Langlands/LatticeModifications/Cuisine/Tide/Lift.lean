module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.TotalFlare
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Fraction
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Lifting tape arrows across arbitrary shadows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Projector
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}

omit [Serre.Available] in
abbrev Holds (x : Lot K I) (p : Batch x.M.N) := (Heart.plan x.U x.H).ok (x.v.obj p)
abbrev G (x : Lot K I) (p : Batch x.M.N) := (Heart.plan x.U x.H).totalObj (x.v.obj p)
abbrev gm (x : Lot K I) {p q} (f : MX x.M p q) : Mor (G x p) (G x q) :=
  (Heart.plan x.U x.H).totalMap _ _ (x.v.map f)

theorem gm_seq {r} (w : Holds x q) (f : MX x.M p q) (g : MX x.M q r) :
    gm x (f.seq g) = gm x f ≫ₐ gm x g := by
  rw [gm, gm, gm, ULPlan.totalMap_seq _ _ _ _ _ _ (fun _ _ => w)]
  exact ULPlan.totalMap_congr _ (.of_forall (x.v.map_seq f g))

theorem gm_id (x : Lot K I) (p) : gm x (MX.id _ p) = aid _ := by
  rw [gm, ← ULPlan.totalMap_aid]
  exact ULPlan.totalMap_congr _ (.of_forall (x.v.map_id _))

omit [Serre.Available] in
private theorem map_ev {f g : MX x.M p q} (h : f.Same x.U g) :
    ∀ᶠ i in x.U.f, x.v.map f i = x.v.map g i := by
  filter_upwards [h] with i h
  unfold Viewer.map MX.glow MX.fire
  rw [h]

theorem gm_same {f g : MX x.M p q} (h : f.Same x.U g) : gm x f = gm x g :=
  ULPlan.totalMap_congr _ (map_ev h)

namespace Shadow
variable (s : Shadow u p p') (t : Shadow u q q')

lemma core_holds (w : Holds x p) : Holds x s.core := by
  obtain ⟨c,h⟩ := w
  refine ⟨c, ?_⟩
  filter_upwards [h,map_ev s.fst,map_ev s.snd] with i hi h₁ h₂
  rw [Viewer.map_seq, Viewer.map_id] at h₁ h₂
  rwa [← (len _).iso ⟨_,_,h₁,h₂⟩]

def iso (w : Holds x p) : IsoA (G x p) (G x s.core) where
  hom := gm x s.go
  inv := gm x s.back
  hom_inv := (gm_seq (s.core_holds w) s.go s.back).symm.trans
    ((gm_same s.fst).trans (gm_id ..))
  inv_hom := (gm_seq w s.back s.go).symm.trans
    ((gm_same s.snd).trans (gm_id ..))

include s in
theorem holds (h : P.Plugged) (w : Holds x p) : Holds y p' :=
  (s.strip.place h).ok' (s.core_holds w)

variable (h : P.Plugged)
local notation "L" => h.flash.left
local notation "R" => Flash.right b y.H

def compare (w : Holds x p) : IsoA (L (G x p)) (R (G y p')) :=
  ((L).iso (s.iso w)).trans ((s.strip.place h).total (s.core_holds w))

theorem compare_shadow (s : Strip u p p') (w : Holds x p) :
    ((shadow s).compare h w).hom = ((s.place h).total w).hom := by
  change (L).map (gm x (MX.id _ _)) ≫ₐ _ = _
  erw [gm_id, AF.map_aid, Mor.aid_seq]
  rfl

/-- Every tape arrow lifts through a fraction between prescribed shadows. -/
theorem fraction (w : Holds x p) (v : Holds x q) (he : ∀ j, (y.rod j).eye.Rich)
    (f : MX x.M p q) :
    ∃ (d : MX y.M p' p') (g : MX y.M p' q'), (gm y d).IsIso ∧
      (R).map (gm y d) ≫ₐ (s.compare h w).inv ≫ₐ (L).map (gm x f) ≫ₐ
          (t.compare h v).hom =
        (R).map (gm y g) := by
  obtain ⟨d,g,hg⟩ := has_tolls he s.strip t.strip (s.back.seq (f.seq t.go))
  obtain ⟨hd,eq⟩ := (hg.sail h).total (s.core_holds w) (t.core_holds v)
  refine ⟨d,g,(Flash.right_scales _ _).faithful_one.of_map_isIso hd, ?_⟩
  change _ ≫ₐ _ ≫ₐ (L).map (gm x (s.back.seq (f.seq t.go))) ≫ₐ _ = _ at eq
  rw [gm_seq w, gm_seq v, AF.map_seq, AF.map_seq] at eq
  simp only [Mor.seq_assoc] at eq
  change _ ≫ₐ (_ ≫ₐ (L).map (gm x s.back)) ≫ₐ _ = _
  rw [Mor.seq_assoc]
  exact eq

theorem cross_edge (w : Holds x p) (v : Holds x q) (he : ∀ j, (y.rod j).eye.Rich)
    (f : MX x.M p q) :
    ∃ (d : MX y.M p' p') (g : MX y.M p' q') (ed : IsoA (G y p') (G y p')),
      gm y d = ed.hom ∧
      Clinks L R (s.compare h w) (t.compare h v) (gm x f) (ed.inv ≫ₐ gm y g) ∧
      ((gm x f).IsIso → (gm y g).IsIso) := by
  obtain ⟨d,g,hd,eq⟩ := s.fraction t h w v he f
  refine ⟨d,g,hd.iso,rfl,?_,?_⟩
  · unfold Clinks
    rw [AF.map_seq, ← eq]
    rw [← Mor.seq_assoc ((R).map hd.iso.inv), ← AF.map_seq]
    rw [show hd.iso.inv ≫ₐ gm y d = _ from hd.iso.inv_hom, AF.map_aid,
      Mor.aid_seq, ← Mor.seq_assoc _ (_ : Mor _ _), IsoA.hom_inv, Mor.aid_seq]
  · intro hf
    apply (Flash.right_scales _ _).faithful_one.of_map_isIso
    rw [← eq]
    exact ((R).iso hd.iso).hom_isIso.seq ((IsoA.inv_isIso _).seq
      (((L).iso hf.iso).hom_isIso.seq (IsoA.hom_isIso _)))

end Shadow

def Edge (x : Lot K I) (p q) (g : Mor (G x p) (G x q)) : Prop :=
  ∃ f : MX x.M p q, gm x f = g

abbrev PassageAt (x : Lot K I) :=
  Route (G x) (Edge x)

theorem lift_passage (h : P.Plugged)
    {A : Batch x.M.N → Prop} {B : Batch y.M.N → Prop}
    (holds : ∀ a, A a → Holds x a)
    (cover : Spans x) (he : ∀ j, (y.rod j).eye.Rich)
    (matches_ : ∀ {a c}, Shadow u a c → A a → B c)
    {i} (r : PassageAt x A p q i)
    (s : Shadow u p p') (t : Shadow u q q') :
    ∃ j, PassageAt y B p' q' j ∧
      Clinks h.flash.left (Flash.right b y.H)
        (s.compare h (holds p r.ends.1)) (t.compare h (holds q r.ends.2)) i.hom j.hom := by
  refine r.cross _ _ (fun a c w => ∃ (v : Shadow u a c) (ha : Holds x a),
    w = v.compare h ha) ?_ ?_
      ⟨s,_,rfl⟩ ⟨t,_,rfl⟩
  · intro a ha
    obtain ⟨_,⟨s⟩⟩ := exists_shadow u cover a
    exact ⟨_,_,s,holds _ ha,rfl⟩
  · rintro a c ha hc i ⟨f,fi⟩ _ _ _ _ ⟨s,w,rfl⟩ ⟨t,v,rfl⟩
    obtain ⟨d,g,e,hd,hc',hv⟩ := s.cross_edge t h w v he f
    rw [fi] at hc' hv
    have bA := matches_ s ha
    have bC := matches_ t hc
    exact ⟨e.symm.trans (hv i.hom_isIso).iso,
      (.trans (.symm (.edge bA bA ⟨d,hd⟩)) (.edge bA bC ⟨g,rfl⟩)), hc'⟩
theorem send_pull (h : P.Plugged) (he : ∀ j, (y.rod j).eye.Rich)
    (wp : Holds x p) (wq : Holds x q) (s : Shadow u p p') (t : Shadow u q q')
    {A : Sb (G x p)} {A' : Sb (G y p')} {B : Sb (G x q)} {B' : Sb (G y q')}
    (pa : Paints h.flash.left (Flash.right b y.H) (s.compare h wp) A A')
    (pb : Paints h.flash.left (Flash.right b y.H) (t.compare h wq) B B')
    (stable : ∀ d, (gm y (p := p') (q := p') d).IsIso → (gm y d).push A' = A')
    (send : ∀ g, (gm y g).push A' ≤ B')
    (f) : (gm x f).push A ≤ B := by
  obtain ⟨d,g,e,hd,c,_⟩ := s.cross_edge t h wp wq he f
  apply (pa.push h.flash.left_scales.exact (Flash.right_scales _ _).exact c).le_of_le
    h.flash.left_scales.faithful_one pb
  rw [Mor.seq_push]
  have eq : e.hom.push A' = A' := by rw [← hd]; apply stable; rw [hd]; exact e.hom_isIso
  rw [← eq, ← Mor.seq_push e.hom, e.hom_inv, Mor.aid_push]
  exact send g

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
