module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Launch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Rimming

/-!
# Assemble workshops
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Angular Tiles FundamentalCurve LieQuotient Real _root_.Filter

variable {B : Base} {Ω : Tower B}
  {S : Song Ω.K} {q : LieQuotient Ω.K} {h : Nat.Primes → Ω.K}
  {c : Backdrop Ω}

open scoped Meridian
variable [B.Valid] [Ω.Valid] [HaveLeaf]
variable {C : Score S} {m : ℕ} {T : ℝ}

variable [PeriodRings] {U : S.M.Book C.d} {E : GField}
variable {Q : Pitch.Geo → Prop}
variable {J : Static}

variable (L : Level q h C U T c E)
variable {r : Ribbon c.sky} {P : Sheet Ω.K r}

namespace Level

private lemma coset (hm : (mirror c).Masked S r.D) (s : Side) :
    ∃ D, Winding.Coset S.border E D ∧
      r.carrier = rimLabel s L.tag ⁻¹' D := by
  obtain ⟨g, hg⟩ := (mirror c).surj r.g
  refine ⟨_, ⟨L.border, GField.res L.border (rimLabel s L.tag r.g), rfl⟩, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := (mirror c).surj x
  rw [hm.carrier rfl hg, ← S.mem_border, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [← hg]
  have he (x) : GField.res L.border (L.tag ((mirror c).proj x)) =
      GalCompact.artin Ω.K S.border x := by
    rw [← L.proj, GField.res_proj]; rfl
  cases s <;> simp [rimLabel, Rim.label, he]

variable {L}

private lemma raster (hf : L.Fine P m)
    (hm : Meter C m T) (p : (C.tempo m T).Plan)
    (s : Side) {b : Band} (hb : b.Good) :
    (P.paint (mirror c) hm p).Raster s b U.rep (digits T) E (rimLabel s L.tag) := by
  obtain ⟨bit, hbit⟩ := C.β_read (hm.cover p) P.g U (decide (s = .low))
  refine ⟨bit, fun i => ?_⟩
  obtain ⟨f, hf'⟩ := hbit i
  refine ⟨f, fun σ j z he hz => ?_⟩
  have htag := hf.location hb j z hz
  rw [L.reads (σ := σ⁻¹) ?_]
  · exact hf' _ (hf.sharp.masked hb j)
  · rw [map_inv, ← he, rimLabel]
    cases s <;> simp [Rim.label, htag]

end Level

variable {L} {F : Surface c.sky J} {W : Climate J} {v pnt : ℝ}

namespace Launch

variable (a : Launch Q L F W v pnt m)
include a

private lemma wind (hm : (mirror c).Masked S r.D) (hf : L.Fine P m)
    (p : (C.tempo m T).Plan)
    (s : Side) {b : Band} (hb : b.Good) :
    (P.paint (mirror c) a.meter p).Wind F W s b := by
  obtain ⟨_, hc, he⟩ := L.coset hm s
  exact Frame.Paint.wind_of_rim a.sound.toSlotLaw a.climate (fun _ => rfl)
    a.law (toArtin_surjective _) hc he
    (show 0 < digits T by unfold digits; positivity)
    (a.meter.cover p) (Level.raster hf a.meter p s hb)
    a.afford a.meter.huge a.valid.sung.pos a.meter.n
    (one_pos.trans_le a.meter.one) hb
    (a.canopy.energy (L.toCenter.based hm) s hb).1

variable [B.R.NeutralTensor]

private lemma leaf (hm : (mirror c).Masked S r.D) (hf : L.Fine P m)
    (p : (C.tempo m T).Plan)
    (s : Side) {b : Band} (hb : Stage.FitsBand T b) :
    (P.paint (mirror c) a.meter p).Leaf F s b := by
  have := L.genuine
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := a.deck
  exact Zones.leaf a.sound.toSlotLaw (le_trans (by decide) a.meter.large)
    (Leaf.realizable L.fine (precision T))
    (a.canopy.pays (L.toCenter.based hm) a.sound.toSlotLaw h1 h4 s hb.toGood a.meter.p_large)
    (hf.sharp.mobile a.meter p a.damped a.valid.sung (grounded ..) s b hb)

lemma frame (hm : (mirror c).Masked S r.D) (hp : Band.PrimeLaw pnt r.D)
    (hf : L.Fine P m) :
    (P.frame (mirror c) C m T).Good F W := by
  have hb := L.toCenter.based hm
  exact {
    pooled := a.ribbon r hp
    primes := a.primes
    energy := fun s _ => a.canopy.energy hb s
    budget := hf.budget
    paint := fun p => ⟨P.paint (mirror c) a.meter p,
      a.meter.tone, hf.sharp.bounded a.meter p,
      hf.matching a.valid a.drums a.meter a.damped p,
      fun s _ => a.leaf hm hf p s,
      fun s _ hb => a.wind hm hf p s hb.toGood⟩
    slope := fun s _ => a.canopy.slope hb a.excess s
  }

lemma prepared :
    Prepared Q q (good q) h C pnt m T F W (mirror c) := by
  refine ⟨fun p hp => ?_, a.ready,
    ⟨a.meter, a.damped, L.toCenter.reflects, a.sound, a.sampling, a.climate, ?_⟩,
    fun N hn => ?_⟩
  · change c.good p
    rwa [L.primes]
  · obtain ⟨D, hm, hp⟩ := L.toCenter.district a.pntLaw
    refine ⟨D, hm, hp, ?_⟩
    rintro r rfl g hg he
    obtain ⟨P, hf⟩ := L.sheet a.canopy a.meter.p_large hm hg he
    exact ⟨P, hf.sharp, a.frame hm hp hf⟩
  · obtain ⟨px, hpx⟩ := a.px N hn
    exact ⟨px, hpx, a.kind px hpx.span⟩

end Launch

theorem workshop [B.R.NeutralTensor]
    (hch : PNT.ChebotarevLaw .sharp) (hr : Ribbon.Theorem)
    (hS : S.Valid) (hq : Heard S q) (hd : Drums h)
    (hl : HasLevels S q h) (hf : Facilities Q S q h) :
    Workshop Q S q (good q) h := by
  refine ⟨hS.sung, hq, good_many q, fun C => ?_⟩
  obtain ⟨pnt, hp⟩ := launch hch hr hS hq hd hl hf C
  refine ⟨pnt, ?_⟩
  filter_upwards [hp] with m hm
  filter_upwards [hm] with T ht
  obtain ⟨_, _, _, _, _, _, _, _, a⟩ := ht
  exact ⟨_, _, _, _, _, a.prepared⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
