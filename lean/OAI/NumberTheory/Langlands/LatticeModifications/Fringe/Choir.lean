module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Organ
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.PatchVote
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Quiet.ForceStill

/-!
# Team by a quiet universal flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  [PerfectRing k p]

def SpanGap (L M : s.Lat) (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)), (L.atPt x).mass - (M.atPt x).mass = d

namespace Organ

variable [PerfectLocal p X] [PerfectLocal p G.arr] [PerfectLocal p Y]

attribute [local instance] action_perfect

namespace InTune

variable {O : Organ L M d f} {P : G.Action f} (h : O.InTune P)

lemma good (hg : SpanGap L M d) {a : EPic G}
    (ha : EPic.pull P.map a = pay h.stave) : Good L M a := by
  intro Z H _ _ g v _ hw
  obtain ⟨e,w,start,tip,rfl⟩ := hw
  by_cases hd : d = e
  swap
  · have : IsEmpty Z.Pt := ⟨by
      intro t
      obtain ⟨K,_,_,_,_,z,_⟩ := pointPerfect p t
      have k := (w.atPt z).gap
      simp only [Ribbon.atPt_v, start, tip] at k
      exact hd (by exact_mod_cast (hg K (g.app z)).symm.trans k)⟩
    exact empty_epic _ _
  subst e
  obtain ⟨u, q, rfl, e, read⟩ := h.factor v w start tip
  have vv : q.trans P.map = v := by
    have : ∀ x y : H.Map G (u ≫ f), x.arr = y.arr → x = y := by
      rintro ⟨⟩ ⟨⟩ e'; cases e'; rfl
    exact this _ _ e
  subst v
  have pull : h.stave.pull q = w := by
    apply Ribbon.ext
    funext i
    apply GhostSystem.Lat.ext
    intro A _ z
    exact congrArg (fun t => t.v i) (read z)
  rw [EPic.pull_comp, ha, pay_pull, pull]
  rfl

end InTune

theorem team [ProperDescent k] (O : Organ L M d f)
    (hg : SpanGap L M d) (q : Quiet p f)
    (give : ∀ (P : G.Action f) (h : O.InTune P),
      ∃ (c : Pic X), Pic.pull f c = EPic.forget _ (pay h.stave)) :
    Team L M := by
  obtain ⟨P,h⟩ := O.plays
  obtain ⟨c,e⟩ := give P h
  obtain ⟨b,hb⟩ := q.force.epic_lift (fun _ => P) (fun _ => _) c (fun _ => e)
  have inj : Function.Injective (EPic.pull P.map) :=
    fun _ _ e => q.force.epic_inj (fun _ => P) (fun _ => e)
  exact {
    coin := ⟨b,h.good hg (hb ())⟩
    solves := fun _ _ eq => inj (eq P.map (h.start ▸ h.tip ▸ wage h.stave))
    solvesQ := fun _ _ eq => pullQ_inj P.map inj (eq P.map (h.start ▸ h.tip ▸ wage h.stave))
  }

end Organ

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
