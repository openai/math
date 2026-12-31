module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Tray
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict

/-! # From Filling to Bake -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion

variable {R : Roster} {S : Shape R} {σ : Type}
  {B : Battalion S σ} [B.Rich] [Finite σ] {i : B.I}
  {x y : (B.q i).desk.Script}

lemma later_taste {U}
    (h : ∀ ⦃d e P Q⦄, (d,P) ∈ x → (e,Q) ∈ y →
      Fades i ((B.q i).extent d ∩ (B.q i).extent e) (P - (Q+U))) :
    Later i (fun j a => (B.q j).desk.Blend (a.script x) (a.script y) 1
      ((B.q j).desk.whole (a.poly U))) := by
  have p : Later i (fun j a => ∀ s ∈ x, ∀ t ∈ y,
      (B.q j).desk.ZeroOn [a.depth s.1,a.depth t.1] (a.poly (s.2 - (t.2 + U)))) :=
    .list _ fun _ hs => .list _ fun _ ht => (h hs ht).pair (by rfl)
  refine p.mono ?_
  intro _ a l d e _ _ _ _ hs ht k
  rw [one_smul,(Desk.mem_whole.mp k).2]
  refine Desk.ZeroOn.larger (r := [d,e]) ?_ (by simp)
  obtain ⟨_,_,ms,rfl,rfl⟩ := a.hom.mem_script.mp hs
  obtain ⟨_,_,mt,rfl,rfl⟩ := a.hom.mem_script.mp ht
  simpa using l _ ms _ mt

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

open _root_.CategoryTheory AG Space Node Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

variable [Finite σ] [C.Flourishes]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [EAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k]
  [Ovens C]

variable {n : ℕ}

lemma Road.filling (f : C.Road i j) {δ P} (h : i.w.Filling n δ P) :
    j.w.Filling n (f.eye.kPull δ) (f.poly P) := by
  obtain ⟨v,t,e,b,m⟩ := h.serves
  refine ⟨f.hom.vertical h.vertical,f.eye.kPull v, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x,rfl⟩ := (Site.fromTotal _).mp t
    exact (Site.fromTotal _).mpr ⟨_,f.heats x⟩
  · rw [← map_sub, ← Node.Map.pull_charge,← Node.Map.pull_part,e,map_zero]
  · rw [← map_sub]; exact b.pull _
  · exact (m.pull f.eye).remap _ _ f.H (hom_exp f.hom n)

variable [C.Detects] [GD.FloorAPI R.k]

lemma taste {x y v w P} (f : C.Road i j)
    (left : i.w.Matches x n v) (right : i.w.Matches y n w)
    (h : j.w.Filling n (f.eye.kPull (i.w.gaze.kPull (v - w))) P) :
    ∃ k, ∃ g : C.Road i k, ∃ p,
      C.Bake k.2 n (g.script x) (g.script y) (g.step.kPull v) (g.step.kPull w) p := by
  have go : ∃ k, ∃ a : C.Road j k,
      k.Q.desk.Blend (a.script (f.script x)) (a.script (f.script y)) 1
        (k.Q.desk.whole (a.poly P)) := by
    refine (later_taste ?_).some
    intro d e p q x y
    obtain ⟨u,_,_,b,m⟩ := h.serves
    apply Site.snap b (j.healthy.pixel d ⊓ j.healthy.pixel e)
    intro z hz
    rw [f.through,map_sub f.step.kPull, map_sub j.w.gaze.kPull, sub_sub, map_sub, map_add,
      ← Node.Map.kPull_trans, ← Node.Map.kPull_trans (j.near z)]
    exact (Site.entry (f.eye_matches left) x (fun _ t => (hz t).1)).sub
      ((Site.entry (f.eye_matches right) y (fun _ t => (hz t).2)).add (m.pull (j.near z)))
  obtain ⟨k,a,t⟩ := go
  let g : C.Road i k := a.comp f
  rw [← a.comp_script,← a.comp_script] at t
  refine ⟨_,g,_,?_,g.eye_matches left,g.eye_matches right,t⟩
  change k.w.Filling _ (k.w.gaze.kPull _) _
  rw [← map_sub, ← g.through]
  change k.w.Filling _ ((a.eye.trans f.eye).kPull _) _
  rw [Node.Map.kPull_trans]
  exact a.filling h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
