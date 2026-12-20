module
public import OAI.NumberTheory.RankCircuits.Dynamo.Cable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

/-- Selected anchor. Closed under recentering within Bay radius:
we can externally stay at offsets standard-polynomial in that radius. -/
def Anchor (S : V.Pt) (b : Bay) : Prop :=
  ∃ a, D.Cable S a ∧ b.ht = a.ht + 2 ∧ a.root.Prefix b.root ∧
    a.span b ≼ₐ[Q 100] 1

/-- Four neighbors (two down, two up). -/
structure Clamps (a : Bay) (h : Hist) (d : Duet) : Prop where
  center : a.At 180 h d
  down : ∃ d₁ d₂, a.At 180 h d₁ ∧ a.At 180 h d₂ ∧ Adjacent d₂ d₁ ∧ Adjacent d₁ d
  up : ∃ d₁ d₂, a.At 180 h d₁ ∧ a.At 180 h d₂ ∧ Adjacent d d₁ ∧ Adjacent d₁ d₂

variable {D} {S : V.Pt} {a b : Bay} {h : Hist} {d : Duet}

private theorem Cable.rung (p : D.Cable S a) (n : ℕˢ) (k : n ≤ 4) :
    ∃ i : Level, hval i = a.ht + n := by
  have low := p.low a (a.basin_self _)
  have t : a.ht + n < levelCount := by xrtrop +cash
  standardize with t
  exact ⟨⟨_,t⟩,rfl⟩

theorem Coupling.anchor (p : D.Coupling S) : ∃ b, D.Anchor S b := by
  obtain ⟨a,k⟩ := p.deployed

  obtain ⟨i,e⟩ := k.rung 2 (by xrtrop +cash)
  refine ⟨.mk a.root i,a,k,by simpa,by simp,?_⟩
  simp only [Bay.span,Bay.mass,Bay.root_mk,Bay.ht_mk]
  xrtrop +cash

namespace Anchor

variable (p : D.Anchor S b)
include p

theorem coupling : D.Coupling S := let ⟨_,k,_⟩ := p; k.coupling

theorem engine : D.Engine S := p.coupling.toEngine

theorem recenter (w : b.Within h) : D.Anchor S (.mk h b.level) := by
  obtain ⟨a,k,e,x,f⟩ := p
  refine ⟨a,k,by simpa [Bay.ht] using e,by simpa using x.trans w.1,?_⟩
  simp only [Bay.span,Bay.mass,Bay.ht,Bay.root_mk,Bay.level_mk] at f ⊢
  xrtrop +cash [w.1.len_le,w.2]

theorem snoc (w : b.Within h) (c) : D.Anchor S (.mk (h.snoc c) b.level) := by
  have t : (Bay.mk h b.level).Within (h.snoc c) := by
    simp only [Bay.Within,Bay.root_mk,Hist.len_snoc]
    exact ⟨h.snoc_prefix _,by xrtrop +cash⟩
  simpa using (p.recenter w).recenter t

private theorem zone : ∃ k, D.EchoZone S k ∧ k.Zone 260 b.root := by
  obtain ⟨a,s,e,x,f⟩ := p
  obtain ⟨_,y,z⟩ := s.echo
  exact ⟨_,y,z b ⟨⟨x,by xrtrop +cash⟩,by trop⟩⟩

theorem ok (w : b.Within h) : h.OK := by

  obtain ⟨_,y,z⟩ := (p.recenter w).zone
  simpa using y.safe (z.weaken (by decide))

theorem good : b.Good := by
  let t := b.root
  let n := Bay.radius
  let c := Cmd.tap Tag.baseRow 0
  let h : Hist := ★(t ++ List.replicate n c)
  have x : t.Prefix h := by unfold h; standardize; simp
  have e : h.len = t.len + n := by unfold h; standardize; simp
  exact e.ge.trans (p.ok ⟨x,e.le⟩)

theorem echo (w : b.Within h) {c r} (x : (h.snoc c).Fresh r) :
    D.Echo r (D.start S h) (D.stepMap h c) := by
  obtain ⟨_,y,z⟩ := (p.recenter w).zone
  exact y.step (by simpa using z) x

theorem plate (v : b.Has h d) : D.Plate S (D.start S h) (duetRow d 0) (duetRow d 1) := by
  obtain ⟨_,y,z⟩ := (p.recenter v.1).zone
  exact y.plate (by simpa using z) v.hor.2.2 v.ver.2.2 (duet_ne d)

theorem clamps (v : b.Has h d) : ∃ a, D.Cable S a ∧ Clamps a h d := by
  obtain ⟨a,k,e,x,f⟩ := p.recenter v.1
  rw [Bay.root_mk] at x
  rw [Bay.ht_mk,← v.2.1] at e
  simp only [Bay.span,Bay.mass,Bay.root_mk,Bay.ht_mk,← v.2.1] at f
  have basin (i : Level) (l : a.ht ≤ hval i) (t : hval i ≤ a.ht + 4) :
      a.Basin 180 (.mk h i) := by

    refine ⟨⟨by simpa,by simpa⟩,?_⟩
    simp only [Bay.span,Bay.mass,Bay.root_mk,Bay.ht_mk]
    xrtrop +cash
  have row (n : ℕˢ) (l : n ≤ 4) :
      ∃ d', a.At 180 h d' ∧ hval (ifst d') = a.ht + n := by
    obtain ⟨i,g⟩ := k.rung n l
    obtain ⟨d',rfl,u⟩ := (p.ok v.1).fits i
    exact ⟨d',⟨basin _ (by xrtrop +cash) (by xrtrop +cash),u⟩,g⟩

  refine ⟨a,k,⟨basin _ (by xrtrop +cash) (by xrtrop +cash),v.2.2⟩,?_,?_⟩
  · obtain ⟨_,u,t⟩ := row 1 (by xrtrop +cash)
    obtain ⟨_,z,r⟩ := row 0 (by xrtrop +cash)
    exact ⟨_,_,u,z,by xrtrop +cash unfold [Adjacent]⟩
  · obtain ⟨_,u,t⟩ := row 3 (by xrtrop +cash)
    obtain ⟨_,z,r⟩ := row 4 le_rfl
    exact ⟨_,_,u,z,by xrtrop +cash unfold [Adjacent]⟩

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
