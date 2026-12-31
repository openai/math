module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Gamut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Refrain.Chorus
import OAI.NumberTheory.Langlands.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Canticle
Finite subgroup shells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open Refrain WireSys SubRightAct

variable (J : Subgroup G) {W : WireClass R}

include h

theorem sup_ok (B : Box L) {a b} (ha : l.SlotOK 0 a) (hb : l.SlotOK 0 b)
    (le : a ⊔ b ≤ B.profile) : l.SlotOK 0 (a ⊔ b) where
  toFirm := h.firm _ (ha.regular.sup h.label h.tape hb.regular)
  fits := .inr ⟨B,le⟩

theorem chorus_ok [Finite (K J)] {a} (ha : l.SlotOK 0 a) :
    l.SlotOK 0 (chorus (K J) a) := by
  obtain m|⟨B,le⟩ := ha.fits
  · exact (m.not_ge a.mass_nonneg).elim
  refine (chorus_induction (K J) a (fun b ↦ l.SlotOK 0 b ∧ b ≤ B.profile) ?_ ?_).1
  · intro z hz
    refine ⟨(h.theory h.hasTape).right ha z, ?_⟩
    intro x
    apply (le (x*z⁻¹)).trans
    simp [Box.profile,Box.bar,Profile.coe_bar,Set.indicator,TimeGroup.mem_rect,
      ((mem_K J).mp hz).1]
  · rintro x ⟨ox,lx⟩ y ⟨oy,ly⟩
    exact ⟨h.sup_ok B ox oy (sup_le lx ly),sup_le lx ly⟩

variable (r : (fixed J s.D).sub.Regular)

include r

theorem fixedSpin (W : WireClass R) : W.Spin (fixed J s.D) :=
  h.rotate W _ r (scales J _ h.opt.D_scales) (Refrain.continuous J _ h.opt.D_continuous)

omit r in
theorem fixedKernel {a : Profile G} (i : ∀ z ∈ K J, a.right z = a)
    {w} (hw : 0 ≤ w) (n : (t.T w).Neutral) :
    (fixed J s.D).sub.mem (X := n.inN) (l.kernel w a) := by
  rw [sub_fixed]
  exact h.gamut a i hw n

theorem fixedScope (W : WireClass R) {a : Profile G} (i : ∀ z ∈ K J, a.right z = a) :
    (W.deck (fixed J s.D).sub).SlotScope l a := by
  intro w _ mass n
  have has := h.fixedKernel J i (a.mass_nonneg.trans mass.le) (W.neutral n)
  exact ⟨_,(h.body W r).show_own (X := n.inN) has⟩

section
variable [Finite (K J)]

theorem chorusFixed (W : WireClass R) {a} (ha : l.SlotOK 0 a) :
    ((W.deck (fixed J s.D).sub).slots l).OK 0 (chorus (K J) a) :=
  ⟨h.chorus_ok J ha,h.fixedScope J r W (fun _ ↦ chorus_inv _ a)⟩

omit r in
theorem chorusTurns {z : TimeGroup G} (hz : z.2 ∈ J) :
    Turns s (fixed J s.D) (project z) ((z * ·) '' (K J : Set (TimeGroup G))) := by
  refine ⟨(Set.toFinite _).image _, ?_⟩
  rintro _ ⟨u,hu,rfl⟩ X p hp
  obtain ⟨t,g⟩ := (mem_K J).mp hu
  rw [← h.opt.D_eval _ (X := X) p, Refrain.eval J s.D hp (J.mul_mem hz g),
    show project (z*u) = project z from Prod.ext (show z.1*u.1 = z.1 by rw [t,mul_one]) rfl]

theorem chorusLit {a b} (g : l.slots.GOK 0 a b)
    (supp : ∀ z ∈ tsupport (b-a), z.2 ∈ J)
    (x : W.space (fixed J s.D).sub) :
    Lit l s 0 (chorus (K J) a) (chorus (K J) b) x
      (translates (h.fixedSpin J r W).act (project '' tsupport (b - a)) x) := by
  apply lit_of_splits (h.slot_splits h.firm 0) (chorus (K J)) (chorus_mono _)
    (h.chorusFixed J r W) g.left g.right g.le
  intro z hz
  refine ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,_,(h.chorusTurns J (supp z hz)).sighting (h.fixedSpin J r W) x,?_⟩
  intro U hu k hk
  have him : (· * z⁻¹) ⁻¹' U ∈ 𝓝 z :=
    (continuous_id'.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hu)
  exact ⟨_,him,k,hk,fun _ _ _ s b ↦ chorus_skein _ ⟨s,b⟩⟩

end

variable [Finite G] [T2Space G] [SecondCountableTopology G]
  [CampBudget] [IntervalAPI] [TotalKit R]

theorem fixedShells (wt : W.HasTape t) :
    Shells (h.fixedSpin J r W).act := by
  have : Finite (K J) := finite_K J
  refine (h.camp wt r (sub_le J _)).shells (h.fixedSpin J r W) ?_
  intro U hu V hv k hk
  have p : project ⁻¹' U ∈ 𝓝 (1 : TimeGroup G) :=
    continuous_project.continuousAt.preimage_mem_nhds hu
  have q : {z : TimeGroup G | z.2 ∈ J} ∈ 𝓝 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds J.one_mem)
  obtain ⟨b,o,pos,sb,t⟩ := h.small 0 _ (inter_mem (inter_mem p q) hv) k hk
  have g := h.here.lamp.est.valid.gzero o
  refine ⟨project '' tsupport b, ?_, b.hasCompactSupport.image continuous_project,
    _, 0, chorus (K J) b, h.chorusTurns J (z := 1) J.one_mem,
    (h.camp wt r (sub_le J _)).lamp.valid.gzero (h.chorusFixed J r W o),
    pos.trans_le (Profile.mass_le_mass (le_chorus _ b)), ?_, ?_⟩
  · rintro _ ⟨_,hz,rfl⟩; exact (sb hz).1.1
  · have t' : (b-0).Thin V k 1 := by
      rw [tsub_zero]
      exact t.mono Set.inter_subset_right le_rfl
    have := chorus_skein (K J) t'
    rwa [chorus_zero,tsub_zero] at this
  · intro x
    have := h.chorusLit J r g (by rw [tsub_zero]; exact fun _ hz ↦ (sb hz).1.2) x
    rwa [chorus_zero,tsub_zero] at this

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
