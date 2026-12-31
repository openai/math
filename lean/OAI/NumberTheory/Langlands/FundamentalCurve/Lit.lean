module

public import OAI.NumberTheory.Langlands.Profile.Splits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sighting
import all OAI.NumberTheory.Langlands.FundamentalCurve.Booster.BoostGrade -- unfold Refines
public import OAI.NumberTheory.Langlands.PointCost
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Regions lighting up a probe

Pass costs through grade extensions. When the profiles admit arbitrarily
fine subdivisions, the set of sightings supporting the grade supports the
cost (as needed for amplification).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
variable [Ambient R] {W : WireClass R} {S : HStage R W}

open Filter Topology Jet

/-- Ability to split the grade into pieces each sufficiently thin within a sighting.
Inductive style. -/
def Lit (l : t.Label G) (s : Sample P G) (w : ℝ) (a b : Profile G)
    (x : Point S.H) (K : Set (Point S.H)) : Prop :=
  ∀ (P : Profile G → Profile G → Prop)
    (_ : ∀ a b c, (S.slots l).GOK w a b → (S.slots l).GOK w b c →
      P a b → P b c → P a c)
    (_ : ∀ a, (S.slots l).OK w a → P a a)
    (U) (_ : U ∈ 𝓝 1) (k : ℝ) (_ : 0 < k)
    (_ : ∀ a b, (S.slots l).GOK w a b → ∀ y ∈ K, ∀ Z, Sighting s x y Z →
      Skein (b-a) U k Z → P a b), P a b

namespace Lantern
variable (h : Lantern l s S)
    [IntervalAPI] [TotalKit R] {a b c : Profile G} {w : ℝ}
include h

theorem blend (ab : (S.slots l).GOK w a b) (bc : (S.slots l).GOK w b c)
    (x : Point S.H) :
    Blend (S.through S l s x a c) (S.through S l s x a b) (S.through S l s x b c) := by
  rw [h.through_eq (ab.trans bc), h.through_eq ab, h.through_eq bc]
  simp_rw [← x.len_rep]
  let F d e := (S.jet S l s w d e).c.seq x.rep.F.toAF
  have ex d e : (F d e).RightExact :=
    (S.jet S l s w d e).exactC.rightExact.seq x.rep.rightExact
  let i := (S.jetRes S l s w b c a c).post x.rep.F.toAF
  let p := (S.jetRes S l s w a c a b).post x.rep.F.toAF
  have short (X : S.H.C) [IsBundle X] : ShortExactA (i.app X) (p.app X) :=
    x.rep.short (h.exact ab bc X)
  exact (Blend.of_short _ (ex ..) (ex ..) (ex ..) short).div h.mult_pos.le

omit h [IntervalAPI] in
private theorem via_close {A : Arith} {f : A.C → ℝ} {r : ℝ} (hf : IsProbe f r)
    (pos : 0 < r) (t : PointTest A) (y : Point A) (ε : ℝ)
    (h : |f t.f.range.quot - r * y t.f.range.quot| ≤ r * (A.rk t.tgt.obj * ε)) :
    |t.via f - t.resp y| ≤ ε := by
  apply le_of_mul_le_mul_left _ (mul_pos pos t.pos)
  rw [← abs_of_pos (mul_pos pos t.pos), ← abs_mul, abs_of_pos (mul_pos pos t.pos),
    PointTest.resp, PointTest.via, PointTest.via, hf.bundle, y.apply_bundle, mul_sub,
    mul_div_cancel₀ _ (mul_pos pos t.pos).ne', mul_assoc r _ (_ / _), mul_div_cancel₀ _ t.pos.ne']
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).2], by linarith only [(abs_le.mp h).1]⟩

theorem supported (ok : (S.slots l).GOK w a b) (pos : a.mass < b.mass)
    {x : Point S.H} {K : Set (Point S.H)} (lit : Lit l s w a b x K) :
    (PointTest.booster _).Supported (fun t => t.via (S.through S l s x a b)) K := by
  apply Booster.Refines.supported _ (PointTest.goodCost (h.probe ok x).read
    (h.spectator_through ok x))
  intro test ε he pred leaf glue
  obtain ⟨U,hu,k,hk,H⟩ := h.thin test.f.range.quot _ (mul_pos test.pos he)
  refine lit (fun a b => 0 < b.mass - a.mass →
    pred (fun t => t.via (S.through S l s x a b))) ?_ ?_ U hu k hk ?_ (sub_pos.mpr pos)
  · intro a b c ab bc ia ic p
    have ac := ab.trans bc
    have m := h.blend ab bc x
    have i := h.probe ab x
    have j := h.probe bc x
    have k := h.probe ac x
    rcases i.weight_nonneg.eq_or_lt with e | l
    · rw [m.eq_right k.read j.read (i.vanish e.symm)]
      exact ic (by linarith only [p,e])
    rcases j.weight_nonneg.eq_or_lt with e | l'
    · rw [m.eq_left k.read i.read (j.vanish e.symm)]
      exact ia l
    exact glue _ _ _ (m.merge k.read (h.spectator_through ac x)
      i.read (h.spectator_through ab x) j.read (h.spectator_through bc x)
      (by rwa [k.unit])) (ia l) (ic l')
  · intro a _ p; simp at p
  · intro a b ab y hy Z sight sk p
    have i := h.probe ab x
    exact leaf _ (PointTest.goodCost i.read (h.spectator_through ab x))
      ⟨y,hy,via_close i p test y ε (H sight ab sk)⟩

end Lantern

variable {H : Type} [TopologicalSpace H] [MeasurableSpace H]

/-- Verify the subdivision hypothesis using profile calculus on a parameter region. -/
theorem lit_of_splits {w} {x : Point S.H} {K : Set (Point S.H)}
    {D : Profile H → Prop} (split : Profile.Splits D)
    (r : Profile H → Profile G) (mono : Monotone r)
    (ok : ∀ {a}, D a → (S.slots l).OK w (r a))
    {a b} (ha : D a) (hb : D b) (ab : a ≤ b)
    (sight : ∀ z ∈ tsupport (b - a), ∃ y ∈ K, ∃ Z, Sighting s x y Z ∧
      ∀ U ∈ 𝓝 (1 : TimeGroup G), ∀ k : ℝ, 0 < k →
        ∃ V ∈ 𝓝 z, ∃ δ : ℝ, 0 < δ ∧ ∀ c d : Profile H, c ≤ d →
          Function.support (d-c) ⊆ V → (∀ t, (d-c) t ≤ δ) → Skein (r d - r c) U k Z) :
    Lit l s w (r a) (r b) x K := by
  intro P trans refl U hu k hk small
  refine split.step ha hb ab (fun c => P (r a) (r c)) (refl _ (ok ha)) ?_
  intro z hz
  obtain ⟨y,hy,Z,sit,q⟩ := sight z hz
  obtain ⟨V,hv,δ,hδ,H⟩ := q U hu k hk
  refine ⟨V,hv,δ,hδ,?_⟩
  intro c d hc hd ac cd _ supp low pc
  have g : (S.slots l).GOK w (r c) (r d) := ⟨ok hc,ok hd,mono cd⟩
  exact trans _ _ _ ⟨ok ha,ok hc,mono ac⟩ g pc
    (small _ _ g y hy Z sit (H _ _ cd supp low))

theorem lit_standard {w} {x : Point S.H} {K : Set (Point S.H)}
    (split : Profile.Splits ((S.slots l).OK w))
    {a b} (ok : (S.slots l).GOK w a b)
    (sight : ∀ z ∈ tsupport (b - a), ∃ y ∈ K, Sighting s x y {z}) :
    Lit l s w a b x K := by
  refine lit_of_splits split id monotone_id (fun h => h) ok.left ok.right ok.le ?_
  intro z hz
  obtain ⟨y,hy,sit⟩ := sight z hz
  refine ⟨y,hy,{z},sit,?_⟩
  intro U hu k hk
  exact ⟨_,(continuous_id'.mul continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (z * z⁻¹) by simpa using hu),
    k,hk, fun _ _ _ s p => skein_singleton ⟨s,p⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
