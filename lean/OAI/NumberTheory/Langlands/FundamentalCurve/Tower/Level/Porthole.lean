module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Snow
public import OAI.NumberTheory.Langlands.WireLabel
import OAI.NumberTheory.Langlands.WireSys.LabelSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Table

/-!
# The porthole: horizontal meters correspond to ice dials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : Type} [Group K] [TopologicalSpace K]
variable {L : T.Level} [SecondCountableTopology T.K] [L.CoreScores]
variable {ρ : K →ₜ* T.K}
variable [MetricSpace B.model.R] {ω : L.Sea K}

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M]

abbrev Moon (T : Tower B) := (full (T:=T)).D.sub

set_option backward.isDefEq.respectTransparency.types false in
/-- Meter-dial correspondence at a row word. -/
def Beam (w : B.pool.Word) (m : (Moon T).sys.Label w.baseObj M)
    (d : Dial B.model.R M) : Prop :=
  ∀ ⦃s⦄ (h : Event s), ∃ f, B.put w f = d.ev h ∧ icePanel f = (Moon T).incl (m.cell s)


private theorem change_event [BorelSpace M] {s : Set M} :
    Event s ↔ MeasurableSet s := by
  unfold Event; rw [← BorelSpace.measurable_eq]

variable {w : B.pool.Word} {m m' : (Moon T).sys.Label w.baseObj M}
variable {d d' : Dial B.model.R M}

set_option backward.isDefEq.respectTransparency.types false in
omit [SecondCountableTopology T.K] in
theorem Beam.post [BorelSpace M] {N : Type} [TopologicalSpace N] [MeasurableSpace N]
    [T2Space N] [BorelSpace N] {f : M → N} (c : Continuous f)
    (h : Beam w m d) :
    Beam w (m.map f c.measurable) (d.post c) := by
  intro s hs
  rw [Meter.cell_map _ (change_event.mp hs)]
  exact h (Dial.pre c hs)

section
variable (L)
include L

set_option backward.isDefEq.respectTransparency.types false in
theorem Beam.meter [BorelSpace M] (h : Beam w m d) (k : Beam w m' d) : m = m' := by
  ext s hs
  obtain ⟨f,r,p⟩ := h (change_event.mpr hs)
  obtain ⟨g,t,q⟩ := k (change_event.mpr hs)
  cases L.put_inj _ (r.trans t.symm)
  exact (Moon T).incl.injective (p.symm.trans q)


set_option backward.isDefEq.respectTransparency.types false in
private theorem complement (h : Beam w m d) {s : Set M} (hs : Event s) :
    ∃ f, B.put w f = d.ev hs ∧ icePanel f = (Moon T).incl (m.cell s) ∧
      icePanel (aid _ - f) = (Moon T).incl (m.cell sᶜ) ∧ f ≫ₐ f = f := by
  obtain ⟨f,t,r⟩ := h hs
  obtain ⟨g,u,p⟩ := h hs.compl
  have : g = aid _ - f := L.put_inj _ (by rw [L.put_sub,u,t,d.compl hs,L.put_aid])
  exact ⟨_,t,r,this ▸ p,L.put_inj _ (by rw [L.put_seq,t]; exact d.idem hs)⟩

theorem Beam.dial (h : Beam w m d) (k : Beam w m d') : d = d' := by
  refine Dial.ext (fun hs => ?_)
  obtain ⟨f,t,r,p,_⟩ := L.complement h hs
  obtain ⟨g,u,r',p',ig⟩ := L.complement k hs
  have eq : f = g := Plate.id_unique (B.R.ng.map f) (B.R.ng.map g) ig
    (r.trans r'.symm) (p.trans p'.symm)
  rw [← t,← u,eq]

end


private theorem put_limit (ω : L.Sea K) {X : B.pool.Word}
    (f : ℕ → Mor (B.R.ng X.baseObj) (B.R.ng X.baseObj)) (g) :
    Tendsto f atTop (𝓝 g) ↔ Tendsto (fun i => B.put X (f i)) atTop (𝓝 (B.put X g)) := by
  let c := (L.wires.size X.baseObj)⁻¹
  have pos : c ≠ 0 := (L.put_pres X).pos.ne'
  have eq i : dist (B.put X (f i)) (B.put X g) = dist (f i) g * c := by
    erw [ω.dist_eq, ← L.put_sub,(L.put_pres X).rank,Mor.dist_eq]
    rfl
  simp only [tendsto_iff_dist_tendsto_zero (f:=f)]
  conv => rhs; rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [eq]
  exact ⟨fun h => by simpa using h.mul_const c,fun h => by simpa [pos] using h.div_const c⟩

variable [BorelSpace M] [ResolutionAPI false]

theorem Arctic.meter (cold : L.Arctic ρ ω)
    (mem : d.In (ω.ice w.rows)) :
    ∃ m : (Moon T).sys.Label w.baseObj M, Beam w m d := by
  let X := B.R.ng w.baseObj
  have h {s} (hs : MeasurableSet s) :
      ∃ f : Mor X X, B.put w f = d.ev (change_event.mpr hs) :=
    L.put_of w (ω.supp (mem _))
  choose e he using @h
  have Tm : Plate.Table (X:=X) e :=
    ⟨L.put_inj w (by erw [he,L.put_aid,d.univ]),

      fun h => L.put_inj w (by
        erw [he,L.put_sub,he,L.put_aid]; exact d.compl (change_event.mpr h)),
      fun h k => L.put_inj w (by
        erw [he,L.put_seq,he,he]; exact d.inter (change_event.mpr h) (change_event.mpr k))⟩
  have fin : Plate.Table.Fine e := by
    intro s hs mono
    apply (put_limit ω _ _).mpr
    simp_rw [he]
    exact d.union_limit _ mono
  obtain ⟨m,hm⟩ := Tm.meter fin
  have has : (Moon T).HasLabel (X:=(show B.R.N from w.baseObj)) m := by
    apply WireSys.Sub.hasLabel_of_measurable
    intro s hs
    rw [hm hs]
    exact icePanel_horizontal (full (T:=T)) (f:=e hs) ((cold.ice w _).mp
      (by rw [he]; exact mem _))
  obtain ⟨n,rfl⟩ := has.exists_lift
  exact ⟨n,fun _ h => ⟨_,he (change_event.mp h),(hm (change_event.mp h)).symm⟩⟩


set_option backward.isDefEq.respectTransparency.types false in
theorem Arctic.dial [CompactSpace M] (cold : L.Arctic ρ ω)
    (m : (Moon T).sys.Label w.baseObj M) :
    ∃ d : Dial B.model.R M, Beam w m d ∧ d.In (ω.ice w.rows) := by
  let X := B.R.ng w.baseObj
  let n : Meter (Sb X) M := (Moon T).incl.label m
  obtain ⟨e,t,fine,he⟩ := Plate.of_meter n
  let d : Dial B.model.R M :=
    { ev h := B.put w (e (change_event.mp h))
      univ := by rw [t.univ]; exact L.put_aid _
      compl h := by erw [t.compl (change_event.mp h),L.put_sub,L.put_aid]
      inter h k := by rw [t.inter (change_event.mp h) (change_event.mp k)]; exact L.put_seq ..
      bounded := ⟨_, MeasurableSet.univ,isCompact_univ,by rw [t.univ]; exact L.put_aid _⟩
      union_limit h mono := (put_limit ω _ _).mp
        (fine (fun i => change_event.mp (h i)) mono) }
  refine ⟨d, fun _ h => ⟨_,rfl,(he (change_event.mp h)).1.symm⟩,?_⟩
  intro s hs
  refine (cold.ice w _).mpr (snow_iff.mpr ?_)
  let Y : B.R.N := w.baseObj
  show (Moon T).mem (X:=bip Y Y) (e (change_event.mp hs)).graph
  rw [(he _).2]
  let Z := B.R.nIncl Y
  have snd : B.R.gen.map (bip.snd : Mor (bip Z Z) Z) = bip.snd := B.R.gen_map_snd ..
  have diff : B.R.gen.map (bip.fst - bip.snd : Mor (bip Z Z) Z) = bip.fst - bip.snd := by
    rw [AF.map_sub,snd,B.R.gen_map_fst]
  apply (Moon T).inf
  · erw [← snd]
    exact (Moon T).pre (bip.snd : Mor (bip Y Y) Y) ((Moon T).incl_mem (m.cell s))
  · erw [← diff]
    exact (Moon T).pre (bip.fst - bip.snd : Mor (bip Y Y) Y) ((Moon T).incl_mem (m.cell sᶜ))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
