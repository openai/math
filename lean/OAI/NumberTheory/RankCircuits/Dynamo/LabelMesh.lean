/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.FirstPick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


def PrimaryNear (i : ℕ) (x y : Solo) : Prop :=
  |x.time - y.time| ≤ delta i ∧
  (x.site = y.site ∨ ¬ On x.site ∧ ¬ On y.site)

def ChordNear (i : ℕ) (x y : Duo) : Prop :=
  PrimaryNear i x.a y.a ∧ PrimaryNear i x.b y.b ∧ |x.ratio - y.ratio| ≤ delta i

theorem primaryMesh {i} (p : 200 < i) : Mesh i (PrimaryNear i) := by
  have m : Mesh i (fun v w => v = w ∨ ¬ On v ∧ ¬ On w) := by
    refine ⟨footprint, by xrtrop +cash [footprint_card,chip_gap (show 2 < i+1 by omega)], ?_⟩
    intro v
    by_cases t : On v
    · exact ⟨v,Zoom.final_good.mem t,Or.inl rfl⟩
    exact ⟨inlet, by standardize; exact Spec.inlet_mem .., Or.inr ⟨t,Zoom.final.inlet_off⟩⟩
  let f : (fixed ℝ ×ᵢ fixed Spec.Site) ⟶ᵢ fixed Spec.Solo := ★(fun x => ⟨x.1,x.2⟩)
  refine ((timeMesh i).prod m).lift f ?_
  intro (x : Solo)
  refine ⟨ipair x.time x.site,?_⟩
  intro y
  rw [show f y = Solo.mk (ifst y) (isnd y) by unfold f; standardize; rfl]
  simp [PrimaryNear,clipTime_eq x.time_le]

theorem chordMesh {i} (p : 200 < i) : Mesh i (ChordNear i) := by

  let f : (fixed Spec.Solo ×ᵢ fixed Spec.Solo ×ᵢ fixed ℝ) ⟶ᵢ fixed Spec.Duo :=
    ★(fun x => ⟨x.1,x.2.1,x.2.2⟩)
  refine ((primaryMesh p).prod ((primaryMesh p).prod (timeMesh i))).lift f ?_
  intro (x : Duo)
  refine ⟨ipair x.a (ipair x.b x.ratio),?_⟩
  intro y h
  simp only [ifst_ipair,isnd_ipair] at h
  obtain ⟨a,b,c⟩ := h
  rw [show f y = Duo.mk (ifst y) (ifst (isnd y)) (isnd (isnd y)) by
    unfold f; standardize; rfl,ChordNear,Duo.a_mk,Duo.b_mk]
  refine ⟨a,b,?_⟩
  have e u v t : (Duo.mk u v t).ratio = min 1 (max 0 t) := by standardize; rfl
  rw [e]
  xtrop unfold [clipTime]

namespace Engine

variable {D} {S : V.Pt} (p : D.Engine S) {h : Hist} {r} (o : h.OK) (z : h.Fresh r)
include p o z

private theorem bound (x) : (D.primary S h r x).d (D.start S h) ≤ ρ (J^6) :=
  (p.unary o z x.time_le damp_zero).root_d x.site

theorem primary_bound (x y) :
    (D.primary S h r x).d (D.primary S h r y) ≤ rQ 201 := by
  refine (Pt.d_triangle _ (D.start S h) _).trans ?_
  rw [Pt.d_comm (D.start S h)]
  xrtrop [p.bound o z x,p.bound o z y] unfold [rQ]


omit p o z in
theorem ratio (x : Duo) : 0 ≤ ρ x.ratio ∧ ρ x.ratio ≤ 1 := by rtrop

omit p o z in
theorem chord_eq (x) : D.chord S h r x =
    (D.primary S h r x.a).seg (D.primary S h r x.b) (ρ x.ratio) := rfl

theorem chord_bound (x y) :
    (D.chord S h r x).d (D.chord S h r y) ≤ rQ 201 := by
  have b (k : Duo) : (D.chord S h r k).d (D.start S h) ≤ ρ (J^6) := by
    rw [chord_eq]
    refine (Pt.d_seg _ _ _ (ratio k).1 (ratio k).2).trans ?_
    cash [ratio k,p.bound o z k.a,p.bound o z k.b]
  refine (Pt.d_triangle _ (D.start S h) _).trans ?_
  rw [Pt.d_comm (D.start S h)]
  xrtrop [b x,b y] unfold [rQ]

variable {i : ℕ} (g : 201 < i)
include g

theorem primary_near {x y} (k : PrimaryNear i x y) :
    Close (rQ i) (D.primary S h r x) (D.primary S h r y) := by
  unfold primary single
  rcases k.2 with e | ⟨a,b⟩
  · rw [e]
    have v := (p.unary o z x.time_le damp_zero).clock_d
      (p.unary o z y.time_le damp_zero) (.one r k.1 (delta_small _).2.2) y.site
    xrtrop [chip_gap g,(delta_small i).1] unfold [rQ]
  rw [D.run_off _ _ _ a,D.run_off _ _ _ b]; exact Close.refl _


theorem chord_near {x y} (k : ChordNear i x y) :
    Close (rQ i) (D.chord S h r x) (D.chord S h r y) := by
  rw [chord_eq,chord_eq]
  refine ((p.primary_near o z g k.1).seg (p.primary_near o z g k.2.1)
    (ratio x).1 (ratio x).2).trans ?_
  unfold Close
  rw [Pt.d_seg_same _ _ (ratio x).1 (ratio x).2 (ratio y).1 (ratio y).2]
  xrtrop [k.2.2,delta_small i,rQ_gap g,p.primary_bound o z y.a y.b]

end Engine
end OAI.NumberTheory.RankCircuits.Harp.Instrument
