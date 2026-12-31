module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Bandstand.Lines

/-!
# Catching fees through the gate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {H : Heart} {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}
variable {θ : (venue x U F m).C ⟶ Z} {a : Flute x U F m s.high H} (A : Tour B θ a)
variable {θ' : (venue x' U' F' m').C ⟶ Z} {b : Flute x' U' F' m' s.high H} (D : Tour B θ' b)
variable {v : (net x U F m).Obj} {w : (net x' U' F' m').Obj}
open Bandstand

open Limits

set_option backward.isDefEq.respectTransparency.types false in
lemma line_exists (v) :
    ∃ c : B.Line (A.obj v) (a.tube.rate v.val),
      ∀ᶠ t in s.high, ∀ h, Germs.rep c.hom t = (A.calib (v := v) t h).hom := by
  classical
  let f : Germs.Family ((gaze s).obj (A.obj v)) (B.song.obj (a.tube.rate v.val)) :=
    fun t => if h : (bill x U F m).roll.live (vertex v) (a.tick t) then
      (A.calib t h).hom else 0
  have : IsIso (Germs.of f) :=
    (Germs.isIso f).2 ((A.live v).mono fun t h => by
      simp only [f, dite_eq_left h]
      exact (A.calib t h).isIso_hom)
  refine ⟨asIso (Germs.of f), (Germs.rep_of f).mono fun t e h => e.trans (dite_eq_left h)⟩


def line (v) : B.Line (A.obj v) (a.tube.rate v.val) := (A.line_exists v).choose

lemma rep_line (v) :
    ∀ᶠ t in s.high, ∀ h, Germs.rep (A.line v).hom t = (A.calib (v := v) t h).hom :=
  (A.line_exists v).choose_spec

attribute [local irreducible] DGCat.instCategoryObj

lemma reads_iff {f : A.obj v ⟶ D.obj w} {g : a.tube.rate v.val ⟶ b.tube.rate w.val} :
    A.Reads D f g ↔ (A.line v).Matches (D.line w) f g := by
  rw [Reads, Line.matches_iff]
  refine eventually_congr ?_
  filter_upwards [A.live v,D.live w,A.rep_line v,D.rep_line w] with t h k u z
  rw [u h,z k]
  exact ⟨fun e => e h k,fun e _ _ => e⟩

lemma lifts_iff {i : a.tube.rate v.val ≅ b.tube.rate w.val} :
    A.Lifts D v w i.hom ↔ (A.line v).Catches (D.line w) i := by
  rw [Line.catches_iff]
  exact exists_congr (fun _ => reads_iff ..)

variable {A D}


lemma Sound.raft (h : A.Sound) {i j} {f : a.tube.rate i ≅ a.tube.rate j}
    (r : a.tube.Raft f) :
    ∃ p q, (A.line ⟨i,p⟩).Catches (A.line ⟨j,q⟩) f := by
  induction r with
  | atom p q e ok f eq =>
    rename_i i j
    refine ⟨p,q,(lifts_iff A A (v := ⟨i,p⟩) (w := ⟨j,q⟩) (i := f)).1 ?_⟩
    rw [← eq]
    exact h ⟨i,p⟩ ⟨j,q⟩ e ok
  | refl p => exact ⟨p,p,Line.catches_refl _⟩
  | symm _ ih =>
    obtain ⟨p,q,h⟩ := ih
    exact ⟨q,p,h.symm⟩
  | trans _ _ ix iy =>
    obtain ⟨p,_,h⟩ := ix
    obtain ⟨_,q,k⟩ := iy
    exact ⟨p,q,h.trans k⟩

lemma Bridge.can {g : Tube.Gate a.tube b.tube} (h : A.Bridge D g)
    {i : a.tube.rate v.val ≅ b.tube.rate w.val} (r : g.Can i) :
    (A.line v).Catches (D.line w) i := by
  obtain ⟨j,k,p,f,d,u,l,r,e⟩ := r
  obtain ⟨u',_,m⟩ := h.left.raft u
  obtain ⟨r',_,n⟩ := h.right.raft r
  have : f.symm ≪≫ p ≪≫ d = i := Iso.ext (by
    simp only [Iso.trans_hom, Iso.symm_hom, e, Iso.inv_hom_id_assoc])
  rw [← this]
  exact m.symm.trans (Line.Catches.trans ((lifts_iff A D (v := ⟨j,u'⟩) (w := ⟨k,r'⟩) (i := p)).1 (h.lifts ⟨j,u'⟩ ⟨k,r'⟩ p l)) n)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
