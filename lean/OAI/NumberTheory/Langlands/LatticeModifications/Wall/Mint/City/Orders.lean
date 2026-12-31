module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.InvoiceAsk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Draft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.OrderAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.FadesBlend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict

/-! # Answering orders for prescribed weak K expressions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
section
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}

namespace Road
variable {k : C.Site} (f : C.Road i j) (g : C.Road j k)

omit [Finite σ] in
lemma sends_far (z) (x) : f.send z ((i.far z).kPull x) =
    (j.far _).kPull (f.step.kPull x) := by
  rw [send,← Node.Map.kPull_trans,← Node.Map.kPull_trans,(f.focus_far _).kPull_eq]

omit [Finite σ] in
lemma gaze_k (x) : j.w.gaze.kPull (f.step.kPull x) =
    f.eye.kPull (i.w.gaze.kPull x) := by
  rw [← Node.Map.kPull_trans,← Node.Map.kPull_trans,f.square.kPull_eq]

lemma prolong {s n x} (m : j.w.Matches s n (f.step.kPull x)) :
    k.w.Matches (g.script s) n ((f.follow g).step.kPull x) := by
  have e : k.w.gaze.kPull ((f.follow g).step.kPull x) =
      k.w.gaze.kPull (g.step.kPull (f.step.kPull x)) := by
    rw [gaze_k,gaze_k,gaze_k,← Node.Map.kPull_trans g.eye]; rfl
  intro d p a
  rw [e]
  exact g.eye_matches m a

end Road

lemma approved [C.Detects] {s n x} (m : i.w.Matches s n x)
    (h : Bound i s n i.Q.desk.top) :
    ∃ j, ∃ f : C.Road i j, Priced j.Q (f.script s) n := by
  have a : Later i (fun j (f : C.Road _ _) =>
      (Site.Q j).desk.Agree (f.script s) (f.script s)) := by
    apply later_agree
    intro d e _ _ p q
    apply Detects.detect (z:=i.healthy.pixel d ⊓ i.healthy.pixel e) (n:=n)
    simpa using (Site.entry (z:=i.healthy.pixel d ⊓ i.healthy.pixel e)
      m p (fun _ g => g.1)).sub (Site.entry m q (fun _ g => g.2))
  obtain ⟨j,f,t⟩ := a.some
  have k : Bound j _ n (Site.Q j).desk.top := (h.pull f).mono f.hom.top
  exact ⟨j,f,k.priced ⟨k.cover,fun a b => t a b⟩⟩

lemma honor [C.Detects] [GD.FloorAPI R.k]
    (x : i.X.K) (a : Ask True ⊤ ((i.far ⊤).kPull x)) (n : ℕ) :
    ∃ j, ∃ f : C.Road i j, ∃ s, Priced j.Q s n ∧ j.w.Matches s n (f.step.kPull x) := by
  obtain ⟨_,f,p⟩ := a.some
  obtain ⟨k,g,d⟩ := (p.draw n).some
  change C.Site at k
  obtain ⟨s,m,e,v,b⟩ := d ((f.follow g).step.kPull x) (by
    unfold Road.send; rw [← Node.Map.kPull_trans]
    exact (f.follow g).sends_far ⊤ x)

  obtain ⟨_,u,r⟩ := approved m (b.mono (dom.mpr
    (show _ ⊆ k.Q.extent e from fun _ _ => v.subset trivial)))
  exact ⟨_,_,_,r,(f.follow g).prolong u m⟩

end

open Dormant
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Wealthy] [C.Detects]
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [ChartDimAPI R.k] [GD.FloorAPI R.k] [StampAPI] [AmpleAPI]
  [MistSprayAPI R.k] [WK.StackAPI R.k]

theorem honors_of (g : C.Gates) : C.Honors := by
  intro a x n
  obtain ⟨i,L,b,y,e⟩ := g a
  let j : C.Site := ⟨a,i⟩
  have s : Seed True j L :=
    ⟨b,j.Q.hor y, by rw [pocket,ite_eq_left trivial]; exact ⟨_,rfl⟩,
      (j.Q.H_hor _).trans e⟩
  obtain ⟨k,f,w,l,m⟩ := honor (i:=j) x (s.ask _) n
  exact ⟨_,f.le,k.2,w,l,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
