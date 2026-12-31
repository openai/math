module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Through
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shell
public import OAI.NumberTheory.Langlands.Pt
public import OAI.NumberTheory.Langlands.Profile.Thin
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.Linarith

/-!
# Band responses

For sample `s` on its full horizontal stage, all wires, the band reading at
a point through a slot grade has weight equal to the mass increment.
We give an API for its support, budget and relation to point values.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve Filter Topology

variable {R : Arith}
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

namespace ArithmeticIntersections.Sample

variable [R.NeutralTensor] (s : Sample P G) (l : t.Label G)

/-- Full uncompleted stage for this sample. -/
abbrev plate : HStage R := s.D.sub.stage false

/-- Band reading. -/
abbrev band (x : s.D.Spec) (a b : Profile G) : s.plate.H.C → ℝ :=
  s.plate.through s.plate l s x a b

/-- Band support. -/
def bandSet (x : s.D.Spec) (a b : Profile G) :=
  translates s.D.actPoint (tsupport (b - a)) x

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem compact_bandSet (x : s.D.Spec) (a b : Profile G) : IsCompact (s.bandSet x a b) :=
  (b - a).hasCompactSupport.image (by fun_prop)

end ArithmeticIntersections.Sample

namespace FundamentalCurve

variable [R.NeutralTensor] in
/-- Laws of band readings. -/
structure BandTheory (l : t.Label G) (s : Sample P G) : Prop where
  mult_pos : 0 < t.mult
  zero (w) : l.SlotOK w 0
  probe {w a b} : l.slots.GOK w a b →
    ∀ x, IsProbe (s.band l x a b) (b.mass - a.mass)
  spectator {w a b} : l.slots.GOK w a b → ∀ x, Spectator (s.band l x a b)
  width {w a b} : l.slots.GOK w a b → ∀ x X,
    t.mult * s.band l x a b X = x ((s.plate.jet s.plate l s w a b).c X)
  thin (X) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ {w a b}, l.slots.GOK w a b → ∀ z, (b - a).Thin U c z → ∀ x,
        |s.band l x a b X - (b.mass - a.mass) * s.D.actPoint z x X| ≤
          (b.mass - a.mass) * ε
  supported {w a b} : l.slots.GOK w a b → a.mass < b.mass → ∀ x,
    (PointTest.booster _).Supported (fun t => t.via (s.band l x a b)) (s.bandSet x a b)
  paid {w b} : l.SlotOK w b → ∀ x M, ∀ [IsTorsion M], s.band l x 0 b M ≤ s.plate.H.deg M
  small (w : ℝ) (U : Set (TimeGroup G)) (hu : U ∈ 𝓝 1) (c : ℝ) (hc : 0 < c) :
    ∃ b, l.SlotOK w b ∧ 0 < b.mass ∧ tsupport b ⊆ U ∧ b.Thin U c 1

/-- Main API, for setups in which all regular profiles are firm. -/
class BandAPI : Prop where
  band {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} :
    SlotSetup l s → (∀ f, l.Regular f → Jet.Firm l f) → BandTheory l s

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.band [Ambient R] [T2Space G] [SecondCountableTopology G]
    [BandAPI] [Jet.SetupAPI] {l : t.Label G} {m : PrimeMotion P G}
    (ph : l.Phase m) (full : t.Full) :
    BandTheory l m.sample :=
  BandAPI.band (ph.slotSetup full) fun _ => ph.firm

namespace BandTheory

variable [R.NeutralTensor] {l : t.Label G} {s : Sample P G}
variable (h : BandTheory l s) {w : ℝ} {a b : Profile G}

include h

theorem zeroGrade (ok : l.SlotOK w b) : l.slots.GOK w 0 b :=
  ⟨h.zero w,ok,bot_le⟩

theorem probe_zero (ok : l.SlotOK w b) (x) :
    IsProbe (s.band l x 0 b) b.mass := by
  simpa using h.probe (h.zeroGrade ok) x

theorem shell (ok : l.SlotOK w b) (pos : 0 < b.mass) :
    IsShell s.D.actPoint (tsupport b) (fun x => s.band l x 0 b) where
  backing x := by
    have g := h.zeroGrade ok
    have u : s.bandSet x 0 b = translates s.D.actPoint (tsupport b) x := by
      simp [Sample.bandSet]
    rw [← u]
    exact ⟨⟨(h.probe g x).read,h.spectator g x,h.paid ok x⟩,s.compact_bandSet ..,
      h.supported g (by simpa) x⟩
  mono _ _ le X := div_le_div_of_nonneg_right (le _) h.mult_pos.le
  cont M := HStage.continuous_through s.plate s.plate l s 0 b M

theorem upper (g : l.slots.GOK w a b) (x : s.D.Spec) (Y) {r : ℝ}
    (hr : ∀ y ∈ s.bandSet x a b, y Y ≤ r) :
    s.band l x a b Y ≤ (b.mass - a.mass) * r := by
  have p := h.probe g x
  rcases p.weight_nonneg.eq_or_lt with m|m
  · rw [p.vanish m.symm, ← m, zero_mul]
  obtain ⟨u,f,e⟩ := PointTest.exists_short Y
  let k := s.plate.H.rk u.tgt.obj
  have hk : 0 < k := u.pos
  have bound : 1-r/k ≤ u.via (s.band l x a b) := by
    refine (h.supported g (sub_pos.mp m) x).high u _ ?_
    intro y hy
    rw [sub_le_comm, le_div_iff₀ hk]
    exact (u.point_coker y e.exact e.epic).symm.trans_le (hr y hy)
  rw [sub_le_comm, le_div_iff₀ hk] at bound
  rw [u.coker_eq p.read e.exact e.epic, p.bundle, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound m.le

theorem jet_zero (g : l.slots.GOK w a b) (x : s.D.Spec) (Y)
    (zero : ∀ z ∈ tsupport (b-a), s.D.actPoint z x Y = 0) :
    x ((s.plate.jet s.plate l s w a b).c Y) = 0 := by
  have u := h.upper g x Y (r := 0) (by rintro _ ⟨z,hz,rfl⟩; exact (zero z hz).le)
  rw [mul_zero] at u
  rw [← h.width g, le_antisymm u ((h.probe g x).read.nonneg _), mul_zero]

theorem small_pos (x : s.D.Spec) (X) (hx : 0 < x X)
    (w : ℝ) (U : Set (TimeGroup G)) (hu : U ∈ 𝓝 1) :
    ∃ b, l.SlotOK w b ∧ 0 < b.mass ∧ tsupport b ⊆ U ∧ 0 < s.band l x 0 b X := by
  obtain ⟨V,hV,c,hc,hf⟩ := h.thin X (x X / 2) (half_pos hx)
  obtain ⟨b,ok,p,q,t⟩ := h.small w _ (inter_mem hu hV) c hc
  refine ⟨b,ok,p,q.trans Set.inter_subset_left,?_⟩
  have v := (abs_le.mp (hf (h.zeroGrade ok) 1
    (by simpa using t.mono Set.inter_subset_right (le_refl c)) x)).1
  simp only [Profile.mass_zero, sub_zero, s.D.actPoint_one] at v
  linarith only [v,mul_pos p hx]

theorem shells : Shells s.D.actPoint where
  one := s.D.actPoint_one
  mul := s.D.actPoint_mul
  fixed := s.D.actPoint_generic
  orbit x := by fun_prop
  small x hx U hu := by
    obtain ⟨M,ht,p⟩ := Point.seesTorsion hx
    obtain ⟨b,ok,pos,k,pb⟩ := h.small_pos x M p 0 U hu
    exact ⟨_,k,_,h.shell ok pos,M,ht,pb⟩

end BandTheory
end FundamentalCurve
end OAI.NumberTheory.Langlands
