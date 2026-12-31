module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WallTest.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
public import OAI.NumberTheory.Langlands.LatticeModifications.SamplingBooth

/-! # Converting a secant sampler into a solution -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WallTest
open Set Filter Topology

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
         {P : Plaques J D} {X : Type}

/-- Conditions on a Booth for extracting solutions. -/
structure Compatible (T : WallTest P X) (B : Booth P X) : Prop where
  ball : T.ball = B.ball
  ne (x s) : (B.ball x s).Nonempty
  anti (x) : Antitone (B.ball x)
  safe : T.safe = B.safe
  tape {a b u} (h : T.admissible a b u) (m : ℝ) (hm : ↑m < b) : B.tape a m (clip m ∘ u)
  ray {a b u} (h : T.admissible a b u) {x c} (hc : 0 < c) (hx : T.safe a x c) (m : ℝ) :
    ConcaveOn ℝ (Ici c) (fun s => sInf ((clip m ∘ u) '' B.ball x s))

variable {T : WallTest P X} {B : Booth P X} {ξ ε c d j : ℝ}

lemma Compatible.works [SMul J X] (h : T.Compatible B)
    (hξ : 0 < ξ) (hc : 0 < c) (hd : c < d) {L : Patrol P X}
    (cost : j ^ T.dim * L.total T.wt ≤ (1 + ε)*T.I)
    (hs : B.Served (ξ/2) c d j L) : T.Works ξ ε c d j L := by
  refine ⟨cost,h.safe.symm ▸ hs.safe,?_⟩
  intro ι a b u F hu hf hb
  rw [h.ball]
  obtain ⟨i,w⟩ := hs.hit_family (half_pos hξ) hd
    (fun x => (h.anti x).antitoneOn _) h.ne a b u
    (fun m hm i => h.tape (hu i) m hm)
    (fun i x hx => h.ray (hu i) hc (h.safe ▸ hx)) hf (half_lt_self hξ) hb
  refine ⟨i,fun e he => ?_⟩
  obtain ⟨r,g,hg,hg',x,hx,-,hv⟩ := w e he
  exact ⟨r,g,hg,hg',x,hx,hv⟩

lemma Compatible.hasList [SMul J X] (h : T.Compatible B)
    (hξ : 0 < ξ) (hc : 0 < c) (hd : c < d)
    (s : B.Sold T.wt T.dim T.I (ξ/2) ε c d j) : T.HasList ξ ε c d j := by
  obtain ⟨L,cost,hs⟩ := s
  exact ⟨_,h.works hξ hc hd cost hs⟩

lemma Compatible.samples [SMul J X] (h : T.Compatible B)
    {V} (s : B.Sellable V T.wt T.dim T.I) : T.Samples := by
  intro ξ hξ ε hε
  obtain ⟨c,d,hc,hd,-,-,ev⟩ := s _ (half_pos hξ) ε hε 0
  exact ⟨c,d,hc,hd,ev.mono (fun _ => h.hasList hξ hc hd)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WallTest

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
open Set Sampling

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F}


lemma ray (box : BoxChordAPI)
    {x : C.Strings} {c} (hc : 0 < c) {u : C.Strings → ℝ}
    (hl : BddBelow (Set.range u)) (hu : C.FlatWS u (C.ball x c)) :
    ConcaveOn ℝ (Ici c) (fun s => sInf (u '' C.ball x s)) := by
  let h s := sInf (u '' C.ball x s)
  have low (s) : ∀ y ∈ C.ball x s, h s ≤ u y :=
    fun y hy => csInf_le (hl.mono (image_subset_range _ _)) ⟨y,hy,rfl⟩
  have aux (p q : ℝ) (hp : c ≤ p) (pq : p ≤ q) (a b : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
      a*h p + b*h q ≤ h (a*p+b*q) := by
    apply le_csInf (((nonempty_of_mem (C.mem_ball x _))).image _)
    rintro _ ⟨y,hy,rfl⟩
    obtain rfl : a = 1 - b := by linarith
    exact box.full (.const (hc.trans_le hp)) (.const ((hc.trans_le hp).trans_le pq))
      (Shape.Depths.const_mono pq)
      (fun hv g hg => hu hv g (fun z => C.antitone_ball x hp (hg z)))
      (low p) (low q) ⟨hb,by linarith⟩ y hy
  refine ⟨convex_Ici _,?_⟩
  intro p hp q hq a b ha hb hab
  rcases le_total p q with hpq|hpq
  · exact aux p q hp hpq a b ha hb hab
  rw [add_comm,add_comm (a • p)]
  exact aux q p hq hpq b a hb ha ((add_comm ..).trans hab)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
