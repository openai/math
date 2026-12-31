module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Run
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Market
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MixerBasic

/-!
# Campaign interface on a routed atlas

A run fixes the high labels D. Given also late target labels Z (typically a
coarse kernel), build a campaign (`Expo` properties):

* early access for **any** not-too-small label set;
* reassembly for **any** packet of useful places of sufficient mass.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Panel Incidence
open scoped Classical

variable {V L : Type} {C : Ac.{0}} [Abel C] [Measured C]

@[expose] public section

/-- Tagging a layout at some labels. -/
structure Parade (X : C) (A : Finset L) where
  I : Type
  [f : Fintype I]
  out : Layout X I
  tag : I → A

attribute [instance] Parade.f

structure Expo (p : Pace) (P : Route V L) (D Z : Finset L) (X : C) where
  c : Campaign X
  low : c.Lo → Z
  high : c.Hi → D
  good : c.Good
  fee : c.fee = 200*p.gauge.ε
  tax : c.tax = (p.J+1 : ℝ)^2
  size : |len C X - 1| ≤ p.gauge.ε
  early (A : Finset L) (many : Many p A) :
    ∃ l : Parade X A, c.Access l.out fun i h =>
      ∃ v ∈ P.active, p.t ≤ P.logP v ∧ P.logP v ≤ 3*p.t ∧
        P.frob v (l.tag i) = high h
  option (s : Finset V)
      (hs : ∀ v ∈ s, Live p P v ∧ ∀ g ∈ Z, P.frob v g ∈ D)
      (hm : 10 / p.R ≤ ∑ v ∈ s, mass P v) :
    ∃ M, c.Option M ∧ ∀ i : c.Edge, 0 < len C (M.split.block i).obj →
      ∃ v ∈ s, P.frob v (low i.1) = high i.2

end

variable [Finite L] [Fintype V] {p : Pace} {P : Route V L} {D : Finset L}
    {reg : Finset L → Prop} {X : C}

namespace Run

private def partners (p : Pace) (P : Route V L) (D : Finset L) (a : Atlas L (Sb X)) :
    Partners X (Fin p.J) (p.Hi D) where
  ε := P.ε * P.vol
  slice := Sigma.fst
  high j := groupSup (Sigma.mk j) (a.high (p.hi D j))

private def booth (p : Pace) (P : Route V L) (D : Finset L) (a : Atlas L (Sb X)) (Q : Side L) :
    Market (partners p P D a) (p.lo Q).Vert where
  low := a.low (p.lo Q)
  quota := (p.lo Q).lowMass P.vol
  goods i h := a.edge (p.lo Q) (p.hi D h.1) i h.2
  weight i h := P.weight (p.lo Q) (p.hi D h.1) i h.2

variable (r : Run p P reg D) {a : Atlas L (Sb X)}
    (law : IncidenceLaw P (len C).sb a reg)

include r law

set_option backward.isDefEq.respectTransparency.types false in
private theorem certify {Q : Side L} (l : p.gauge.Low Q) :
    (booth p P D a Q).Good := by
  have vol : P.vol = 1 := by rw [r.scale,p.vol]
  have ε : (partners p P D a).ε = P.ε := by simp [partners,vol]
  have sq (j) := law.square (r.loChart l) (r.hiChart j) r.labels (r.cut Q j)
  refine ⟨⟨ε ▸ r.toValid.ε_pos.le, fun j => ⟨_,(sq j).right.group (Sigma.mk j)⟩⟩,
    (sq 0).left, ((r.thin l 0).low.sum_lowMass _).trans vol, ?_, ?_,
    fun i h => (sq _).le_left i h.2, ?_, fun i h => (sq _).capped i h.2, ?_⟩
  · intro i j
    rw [ε]
    have add :
        ∑ h : p.Hi D with h.1 = j, P.weight (p.lo Q) (p.hi D h.1) i h.2 =
        ∑ h, P.weight (p.lo Q) (p.hi D j) i h := by
      rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro k _ h
        simp [h]
      · simp
    simpa only [Market.stock,booth,partners,add] using (r.light l j i).total
  · intro i h
    rw [ε]
    exact (r.light l _ i).small h.2
  · rintro i ⟨j,k⟩
    exact ((sq j).le_right i k).trans (le_groupSup (Sigma.mk j : _ → p.Hi D) (a.high _) k)
  · intro B
    obtain ⟨M,m⟩ := law.mixer_low (r.loChart l)
    refine (Mixer.Compatible.sigma (fun j => m (r.hiChart j) (r.cut Q j)) ?_).estimate B
    intro j k ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact ne (p.partition.unique ⟨x.1,hx.1,hy.1⟩)

public theorem expo {Z : Finset L} (z : Many p Z) :
    Nonempty (Expo p P D Z X) := by
  let Q : Side L := ⟨p.late, Z⟩
  have l : p.gauge.Low Q := r.toFair.low (.inr rfl) z
  obtain ⟨f⟩ := (certify r law l).factory
  have eq : (partners p P D a).ε = p.gauge.ε := by
    change P.ε * P.vol = _
    rw [r.scale,p.vol,mul_one]
  let : LinearOrder (p.lo Q).Vert := WellOrderingRel.isWellOrder.linearOrder _
  refine ⟨⟨f.campaign, Prod.snd, fun h => h.2.2, f.valid,
    ?_,?_, f.good.length.trans eq.le,?_,?_⟩⟩
  · rw [← eq]
    rfl
  · change (Fintype.card (Fin p.J) + 1 : ℝ)^2 = _
    rw [Fintype.card_fin]
  · intro A many
    let Y : Side L := ⟨p.early,A⟩
    have b : p.gauge.Low Y := r.toFair.low (.inl rfl) many
    obtain ⟨g⟩ := (certify r law b).factory
    refine ⟨⟨_,g.target,Prod.snd⟩, f.access g ?_⟩
    rintro i ⟨j,h⟩ pos
    have t := r.thin b j
    obtain ⟨v,hv⟩ := t.toOpen.weight_pos.mp pos
    let seg := (p.lo Y).seg i
    have h₁ : seg.lo ∈ p.early :=
      Seg.mem_mono (t.low.seg_le i) (t.low.seg_pos i).lo_mem
    have star := Route.mem_lowStar.mp (hv.mem_lowStar t.high (t.low.seg_pos i).lo_mem)
    have h₂ : seg.lo - P.logP v ∈ p.strip := Seg.mem_mono (p.partition.le j) star.2.1
    change p.t ≤ seg.lo ∧ seg.lo < p.t+1 at h₁
    change -p.t-3 ≤ seg.lo - P.logP v ∧ seg.lo - P.logP v < -p.t+2 at h₂
    exact ⟨v,hv.active,by linarith [r.toFair.t],by linarith [r.toFair.t],hv.label⟩
  · intro s hs hm
    let Wish (i : (p.lo Q).Vert) (h : p.Hi D) :=
      ∃ v ∈ s, P.frob v i.2 = h.2.2
    have rich : (booth p P D a Q).Rich Wish := by
      intro i
      obtain ⟨W,hw,add⟩ := r.amplify l rfl i s (fun v hv =>
        ⟨(hs v hv).1,(hs v hv).2 _ i.2.2⟩) hm
      refine ⟨W,fun h hh => ?_, add⟩
      obtain ⟨v,hv,link⟩ := hw h hh
      exact ⟨v,hv,link.label⟩
    have nt : Nontrivial (Fin p.J) := by
      have : 1 < (p.J : ℝ) := by linarith [p.Jlo,r.toFair.large]
      exact Fin.nontrivial_iff_two_le.mpr (by exact_mod_cast this)
    obtain ⟨M,op,b⟩ := f.option nt rich
    exact ⟨M,op,fun i => b i.1 i.2⟩

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
