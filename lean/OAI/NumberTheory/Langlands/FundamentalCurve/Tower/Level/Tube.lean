module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Porthole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# The porthole correspondence through moves and cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable {K : Type} [Group K] [TopologicalSpace K]
variable {L : T.Level} [L.CoreScores]
variable {ρ : K →ₜ* T.K}
variable [MetricSpace B.model.R] {ω : L.Sea K}

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M]

abbrev hatch (w : B.pool.Word) : B.R.N := w.baseObj

namespace Beam

variable {u v : B.pool.Word} {d : Dial B.model.R M}
variable {m : (Moon T).sys.Label (hatch u) M}

theorem move (ω : L.Sea K) (h : Beam u m d) (p) :
    Beam (u.move p) m (ω.slide p d) := by
  intro s hs
  obtain ⟨f,t,r⟩ := h hs
  refine ⟨f,(L.put_move ..).symm.trans ?_,r⟩
  rw [t]; rfl


omit [SecondCountableTopology T.K] in
private theorem congr_slots (h : Beam u m d)
    (slot : u.ctx.pos → B.pool.I) (inj lab)
    (eq : ∀ i, slot i = u.slot i) :
    Beam (B:=B) ⟨u.ctx,slot,inj,lab⟩ m d := by
  have := funext eq
  subst slot
  exact h

theorem pair (ω : L.Sea K) {du}
    {m : (Moon T).sys.Label (hatch u ⊗ₒ hatch v) M}
    (h : Beam (u.pair v du) m d) (p) (dv) :
    Beam ((u.move p).pair (v.move p) dv) m (ω.slide p d) := by
  let w := (u.move p).pair (v.move p) dv
  exact (h.move ω p).congr_slots w.slot w.injective w.label (by rintro (_|_) <;> rfl)

theorem skip (ω : L.Sea K) {du}
    {m : (Moon T).sys.Label (hatch u ⊗ₒ hatch v) M}
    (h : Beam (u.pair v du) m d) (p q : B.pool.Move)
    (hl : ∀ i ∈ u.rows, q i = i) (hr : ∀ i ∈ v.rows, q i = p i) (dv) :
    Beam (u.pair (v.move p) dv) m (ω.slide q d) := by
  let w := u.pair (v.move p) dv
  exact (h.move ω q).congr_slots w.slot w.injective w.label (by
    rintro (_|_)
    · exact (hl _ (u.slot_mem_rows _)).symm
    · exact (hr _ (v.slot_mem_rows _)).symm)

variable (L)
include L


theorem cyl (h : Beam u m d) (v : B.pool.Word) (du) :
    Beam (u.pair v du) (m.cyl (hatch v)) d := by
  intro s hs
  obtain ⟨f,t,r⟩ := h hs
  refine ⟨_,(L.put_pad u v du f).trans t, (icePanel_cyl f _).trans ?_⟩
  rw [r]; rfl

omit L [SecondCountableTopology T.K] [MetricSpace B.model.R] in
private theorem left (f : Mor u.baseObj u.baseObj) (X : B.R.NG) :
    icePanel (X ◁ₐ f) = B.R.wires.ten.lcyl X (icePanel f) := by
  show ((B.R.ng X) ◁ₐ (B.R.ng.map f)).range = _
  erw [Mor.range_tensor,Mor.range_aid,Sb.top_tensor,B.R.wires_lcyl]
  rfl

theorem lcyl (h : Beam u m d) (v : B.pool.Word) (du) :
    Beam (v.pair u du) (m.lcyl (hatch v)) d := by
  intro s hs
  obtain ⟨f,t,r⟩ := h hs
  refine ⟨_,?_, (left f v.baseObj).trans ?_⟩
  · rw [L.put_pair,L.put_aid,one_mul,t]
  · rw [r]; rfl


omit [L.CoreScores] in
private theorem shuffle (stable : L.frame.screen.Stable)
    (h : Beam u m d) (v : B.pool.Word)
    (e : IsoA (hatch u) (hatch v))
    (i : IsoA u.baseObj v.baseObj)
    (hi : Screen.Reorder (C:=B.R.NG) (label:=Subtype.val) u v i)
    (compat : B.R.nWeak.map e.hom = i.hom) :
    Beam v (m.iso e) d := by
  intro s hs
  obtain ⟨f,t,r⟩ := h hs
  refine ⟨_,(stable.reorder hi f).trans t,?_⟩
  let j := B.R.ng.iso i
  have ep : j.inv.Epic := j.inv_epic
  show (j.inv ≫ₐ B.R.ng.map f ≫ₐ j.hom).range = _
  rw [← Mor.seq_assoc,Mor.range_seq,Mor.range_seq,ep.range,Mor.push_top]
  show (B.R.ng.map i.hom).push (icePanel f) = _
  rw [r,← compat]
  rfl


theorem cyl12 (stable : L.frame.screen.Stable)
    {du} {m : (Moon T).sys.Label (hatch u ⊗ₒ hatch v) M}
    (h : Beam (u.pair v du) m d) (w : B.pool.Word) (dv dw) :
    Beam (u.pair (v.pair w dv) dw) (m.cyl12 (hatch w)) d := by
  have b : Disjoint (u.pair v du).rows w.rows := by
    simp at dw ⊢
    exact ⟨dw.2,dv⟩
  intro s hs
  exact ((h.cyl L w b).shuffle L stable (u.pair (v.pair w dv) dw)
    (tAssoc (hatch u) (hatch v) (hatch w))
    (tAssoc u.baseObj v.baseObj w.baseObj)
    (.assoc u v w du b dv dw)
    (B.R.gen_map_tAssoc_hom (B.R.nIncl (hatch u)) (B.R.nIncl (hatch v))
      (B.R.nIncl (hatch w)))) hs

omit L [SecondCountableTopology T.K] [MetricSpace B.model.R] in
private theorem tail (u v w : B.pool.Word) :
    B.R.nWeak.map (((IsoA.refl (hatch u)).tensor (tBraid (hatch v) (hatch w))).hom) =
      ((IsoA.refl u.baseObj).tensor (tBraid v.baseObj w.baseObj)).hom := by
  show B.R.gen.map (aid (B.R.nIncl (hatch u)) ⊗ₐ
    (tBraid (B.R.nIncl (hatch v)) (B.R.nIncl (hatch w))).hom) = _
  rw [gen_map_tMap,AF.map_aid,gen_map_tBraid_hom]
  rfl


theorem cyl13 (stable : L.frame.screen.Stable)
    {du} {m : (Moon T).sys.Label (hatch u ⊗ₒ hatch v) M}
    (h : Beam (u.pair v du) m d) (w : B.pool.Word) (dv dw) :
    Beam (u.pair (w.pair v dv) dw) (m.cyl13 (hatch w)) d := by
  have b : Disjoint u.rows (v.pair w dv.symm).rows := by
    simpa [Finset.union_comm w.rows] using dw
  intro s hs
  exact ((h.cyl12 L stable w dv.symm b).shuffle L stable
    (u.pair (w.pair v dv) dw)
    ((IsoA.refl (hatch u)).tensor (tBraid (hatch v) (hatch w)))
    ((IsoA.refl u.baseObj).tensor (tBraid v.baseObj w.baseObj))
    (.pair b dw (.refl u) (.braid v w dv.symm dv))
    (tail u v w)) hs

end Beam

/-- The input compact-target splitting theorem, on the unary full system. -/
def PolarNight (T : Tower B) : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    (X : B.R.N), 0 < (Moon T).sys.mass X →
    ∀ (m : (Moon T).sys.Label (X ⊗ₒ X) G)
    (j : (Moon T).sys.Label (X ⊗ₒ X ⊗ₒ X) (G × G)),
    j.fst = m.cyl12 X → j.snd = m.lcyl X →
    j.map _ (continuous_fst.mul continuous_snd).measurable = m.cyl13 X →
    ∃ (e : (Moon T).sys.Label X G)
      (l : (Moon T).sys.Label (X ⊗ₒ X) (G × G)),
      l.fst = e.cyl X ∧ l.snd = e.lcyl X ∧
      l.map _ (continuous_fst.mul continuous_snd.inv).measurable = m

theorem Arctic.rooted [ResolutionAPI false]
    (cold : L.Arctic ρ ω) (stable : L.frame.screen.Stable)
    (split : PolarNight T) :
    ω.Rooted := by
  intro G _ _ _ _ _ y z t p q dy dz yz zt ql qr f hf j hj fst snd mul
  borelize G
  obtain ⟨u,rfl⟩ := B.pool.exists_word y
  let v := u.move p
  let w := v.move p
  have vz : v.rows = z := by simpa only [v,Pool.Word.rows_move]

  clear yz
  subst z
  have wt : w.rows = t := (Pool.Word.rows_move ..).trans zt
  clear zt
  subst t
  obtain ⟨du,dv⟩ := Finset.disjoint_union_left.mp dz
  have dw : Disjoint u.rows (v.pair w dv).rows := by
    simpa only [Pool.Word.rows_pair,Finset.disjoint_union_right] using And.intro dy du
  let U := u.pair v dy
  let W := u.pair (v.pair w dv) dw
  obtain ⟨m,hm⟩ := cold.meter (w:=U) (d:=f) (by
    intro s h; simpa only [U,Pool.Word.rows_pair] using hf h)
  obtain ⟨n,hn⟩ := cold.meter (w:=W) (d:=j) (by
    intro s h; simpa only [W,Pool.Word.rows_pair,Finset.union_assoc] using hj h)
  have pos : 0 < (Moon T).sys.mass (hatch u) := by
    erw [WireSys.Sub.mass_sys,L.mass_size]
    exact inv_pos.mp (L.put_pres u).pos
  have front := hn.post continuous_fst
  rw [fst] at front
  have back := hn.post continuous_snd
  rw [snd] at back
  have side := hn.post (continuous_fst.mul continuous_snd)
  rw [mul] at side
  obtain ⟨e,l,ll,lr,ld⟩ := split _ pos m n
    (front.meter L (hm.cyl12 L stable w dv dw))
    (back.meter L ((hm.pair ω p dv).lcyl L u dw))
    (side.meter L ((hm.skip ω p q ql qr du).cyl13 L stable v dv dw))

  obtain ⟨d,hd,id⟩ := cold.dial (w:=u) e
  obtain ⟨a,ha,ia⟩ := cold.dial (w:=U) l
  refine ⟨d,id,a,?_,?_,?_,?_⟩
  · intro s h
    simpa only [U,Pool.Word.rows_pair] using ia h
  · refine (ha.post continuous_fst).dial L ?_
    unfold Meter.fst at ll
    erw [ll]
    exact hd.cyl L v dy
  · refine (ha.post continuous_snd).dial L ?_
    unfold Meter.snd at lr
    erw [lr]
    exact (hd.move ω p).lcyl L u dy
  · refine (ha.post (continuous_fst.mul continuous_snd.inv)).dial L ?_
    erw [ld]
    exact hm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
