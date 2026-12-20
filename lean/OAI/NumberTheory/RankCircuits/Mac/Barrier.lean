/- Changed for OAI.NumberTheory.EllipticRank (sparse legality). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Epi
public import OAI.NumberTheory.RankCircuits.Rich.Metric
public import OAI.NumberTheory.RankCircuits.Hearth.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo Tally StableMin
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable {D : Instrument E V} {p : Permit} {S Y : V.Pt}

theorem Trail.barrier
    {α : Type*} {U : Space} [Law α U]
    (h : D.Trail p S Y)
    (b : V.Pt → α → topS.R) (lb : Legal b)
    (min : ∀ (I : Probe) (x : I → V.Pt), Legal x → Minimum (fun i => b (x i)))
    (step : ∀ d w X Z, D.Charged p S d w X Z → ∀ t : Pin → α,
      ∃ u, b Z u ≤ w.E (fun i => b (X i) (t i))) (s : α) :
    ∃ y, b Y y ≤ b S s := by
  have low (Z : V.Pt) : ∃ t, ∀ u, b Z t ≤ b Z u := by
    obtain ⟨t,_,ht⟩ := min Probe.solo (fun _ => Z) (by legal)
    exact ⟨_,ht (std .unit)⟩
  choose m hm using low
  let f Z := b Z (m Z)
  have lf : Legal f := by
    legal_intro I X hX
    obtain ⟨t,lt,ht⟩ := min I X (by legal)
    have e : (fun i => f (X i)) = (fun i => b (X i) (t i)) :=
      funext fun i => (hm _ _).antisymm (ht _ _)
    rw [e]; legal
  refine ⟨m Y,(h.principle (by trop) f (by legal) ?_).trans (hm _ _)⟩
  intro d w X Z hZ
  obtain ⟨u,hu⟩ := step d w X Z hZ (fun i => m (X i))
  exact (hm _ _).trans hu

private theorem shrink {x y z t c : topS.R}
    (h : z ≤ (1-t)*x + t*y) : z-c ≤ (1-t)*(x-c)+t*(y-c) := by linarith

/-- Two passengers can retrace the trail, with no increase to their
specified losses, distances to the base trajectory, or mutual distance/tail. -/
theorem Trail.passengers (h : D.Trail p S Y)
    (L M : Loss V)
    (stay : ∀ d, p.Allows d → ∀ w u,
      L ((D.cost d).prox w u) ≤ w.E (fun i => L (u i)) ∧
      M ((D.cost d).prox w u) ≤ w.E (fun i => M (u i)))
    (X₀ Z₀ : V.Pt) (a : topS.R) :
    ∃ X Z : V.Pt,
      L X ≤ L X₀ ∧ X.d Y ≤ X₀.d S ∧ M Z ≤ M Z₀ ∧ Z.d Y ≤ Z₀.d S ∧
      X.d Z ≤ X₀.d Z₀ ∧ X.tail Z a ≤ X₀.tail Z₀ a := by
  obtain ⟨l,hl,bl⟩ := X₀.exists_box
  obtain ⟨m,hm,bm⟩ := Z₀.exists_box
  let α := {X : V.Pt // X.box l} × {X : V.Pt // X.box m}
  let b (U : V.Pt) (t : α) :=
    let X := t.1.val; let Z := t.2.val
    max (L X - L X₀) (max (X.d U - X₀.d S)
      (max (M Z - M Z₀) (max (Z.d U - Z₀.d S)
      (max (X.d Z - X₀.d Z₀) (X.tail Z a - X₀.tail Z₀ a)))))
  have min (I : Probe) (u : I → V.Pt) (lu : Legal u) : Minimum (fun i => b (u i)) := by
    have := lu.petit
    let w t (x y : α) : α := (bseg t x.1 y.1,bseg t x.2 y.2)
    dsimp only [b]
    refine StableMin.Stable.minimum (w:=w) ?_ (by unfold w bseg; legal)
      ((stocked_box _ _ (by legal) (by legal) (fun _ => hl)).prod
        (stocked_box _ _ (by legal) (by legal) (fun _ => hm)))
    refine Cost.join ?_ (Cost.join ?_ (Cost.join ?_ (Cost.join ?_ (Cost.join ?_ (Cost.stable ?_)))))
    all_goals
      refine ⟨⟨fun i t p q x y => shrink ?_, by legal⟩,by rich⟩
    · exact L.convex x.1.val y.1.val p q
    · exact x.1.val.d_seg y.1.val _ p q
    · exact M.convex x.2.val y.2.val p q
    · exact x.2.val.d_seg y.2.val _ p q
    · exact x.1.val.d_seg_diag y.1.val x.2.val y.2.val p q
    · exact x.1.val.tail_seg x.2.val y.1.val y.2.val a p q
  refine (h.barrier b (by unfold b; legal) min ?_ ⟨⟨_,bl⟩,_,bm⟩).elim (fun t ht => ⟨t.1.val,t.2.val,by simpa [b] using ht⟩)
  intro d w U R hR u
  let x i := (u i).1.val
  let z i := (u i).2.val
  have g := (D.cost d).stable w
  refine ⟨⟨⟨_,g.box x (fun i => (u i).1.property)⟩,
    _,g.box z (fun i => (u i).2.property)⟩,?_⟩
  rw [hR.eq]
  unfold b
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (sub_le_sub (stay d hR.allows w x).1 le_rfl).trans
    focus_sum
    intro i; exact le_max_left ..
  · apply (sub_le_sub (g.d x U) le_rfl).trans
    focus_sum
    intro i
    apply LE.le.trans _ (le_max_right ..)
    exact le_max_left ..
  · apply (sub_le_sub ((stay d hR.allows w z).2) le_rfl).trans
    focus_sum
    intro i
    iterate 2 apply LE.le.trans _ (le_max_right ..)
    exact le_max_left ..
  · apply (sub_le_sub (g.d z U) le_rfl).trans
    focus_sum
    intro i
    iterate 3 apply LE.le.trans _ (le_max_right ..)
    exact le_max_left ..
  · apply (sub_le_sub (g.d x z) le_rfl).trans
    focus_sum
    intro i
    iterate 4 apply LE.le.trans _ (le_max_right ..)
    exact le_max_left ..
  · apply (sub_le_sub (g.tail x z a) le_rfl).trans
    focus_sum
    intro i
    iterate 4 apply LE.le.trans _ (le_max_right ..)
    exact le_max_right ..

end OAI.NumberTheory.RankCircuits.Harp.Instrument
