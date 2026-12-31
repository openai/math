module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.AnchorExists
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Reservoir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SpotNear
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortBasic
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.Param.Sp

/-!
# Testing stable blocks
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open LieTheory.Langlands
open GlobalLanglandsGroup LocalWeil
open scoped ComplexConjugate

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {z : Spot F}

namespace ProbeData
variable {d : ProbeData ι (fieldMask e)}
    {X : d.I ⊕ d.J → FRep (QpBar ℓ) (AbsGal F)}

variable (d X) in
structure Steady (a : Anchor e ℓ z) : Prop extends d.Seed X where
  stable i : Stable K ι a (X i)
  short i : (X i).dim ≤ a.t.l
  tall j : Tall K e ι z.prime a.t.l (X (.inr j))
  fixed : ∀ g ∈ a.t.U, d.Invar g
  match_hit {g} : a.t.Hit g →
    ∑ i, conj (d.x 1 i) * d.x g i * z.geo ι (X (.inl i)) =
    ∑ j, conj (d.y 1 j) * d.y g j * z.geo ι (X (.inr j))

namespace Steady
variable {K} {a : Anchor e ℓ z} (h : d.Steady K X a)
include h


lemma size (i) : (d.V i).dim = (X i).dim := by rw [h.rep]; rfl

lemma ramp (α i) : Ramp a.time (fun w => a.t.split.loc α w) (d.V i) := by
  rw [h.rep]
  have r := (h.stable i).ramp α
  exact ⟨r.curve,r.zero,r.char⟩

lemma width (α) : d.Width (fun w : a.t.J => a.t.split.loc α w) a.t.l :=
  Curve.width (t := a.time) (Curve.pi fun i => (h.ramp α i).curve.mono
    (by rw [h.size i]; exact h.short i))

private lemma read_geo [Glass]
    {g} (hg : a.t.Hit g) (v : FinPlace F) (hp : v.p = z.prime) (w)
    (hd : WeilDegree.deg w = -(a.t.n : ℤ))
    (hc : IsConj (fieldMask.toAbs e g) (placeGal v w)) (i) :
    ι ((d.V i).char g) / (d.V i).dim = z.geo ι (X i) ∧
    ι ((d.V i).char g⁻¹) / (d.V i).dim = conj (z.geo ι (X i)) := by
  have hit := ((h.stable i).hit hg v hp w hd hc).1
  have inv := (Glass.glass (h.cool i) (v := v) (hp.symm ▸ a.away)).inv w
  rw [← hit, ← inv, gRead,gRead, h.rep i]
  obtain ⟨s,hs⟩ := isConj_iff.mp hc.symm
  change ι ((X i).char (fieldMask.toAbs e g)) / _ = _ ∧
    ι ((X i).char (fieldMask.toAbs e g⁻¹)) / _ = _
  rw [map_inv, ← hs, FRep.char_conj]
  simp [placeGal, ← mul_assoc,FRep.char_conj]


variable (L : ∀ q, Port K q) [Locator L]

include L in
lemma viable [Glass] (nc : ∀ g : fieldMask e, ¬Chord g) : d.Viable a.t where
  away := a.away
  no_chord := nc
  fixed := h.fixed
  wild α w hw wild i := (h.ramp α i).zero ⟨w,hw⟩ (a.zero _ wild)
  char_J α w hw i := (h.ramp α i).char ⟨w,hw⟩
  width := h.width
  hit α w hd hh := by
    obtain ⟨w,rfl,hd'⟩ := hd.lift
    obtain ⟨u,rfl⟩ := (L _).exists_place α
    obtain ⟨v,⟨b⟩⟩ := (Locator.find (L := L) a.t.split).1 u
    have hit := h.match_hit hh
    have eq := h.read_geo hh v b.prime (b.f w) ((b.degree w).trans hd') (b.gal w)
    rw [Transition, mul_one]
    constructor
    · simp only [Incidence, (eq _).1]; exact hit
    · simp only [Incidence, (eq _).2]
      simpa [mul_comm] using congrArg conj hit


variable [LiftAPI K] (g : Ground K e ι)
include g

lemma shape :
    d.Shape (d.face fun i => aut K e ι (X i)) (L _) a.t (fun i => z.spectral K e ι (X i)) where
  short i := by
    simp only [face,fieldMask.compact,Param.dim_comp,g.dim (h.cool _)]
    exact h.short _
  long j u := by
    obtain ⟨v,⟨b⟩⟩ := (Locator.find (L := L) a.t.split).1 u
    obtain ⟨A,hA⟩ := h.tall j v b.prime
    refine ⟨A.comp b.f, ?_⟩
    rw [face,b.loc _ (g.flat (h.cool _)), hA]
    simp
  hit u w hd hh := by
    obtain ⟨v,⟨b⟩⟩ := (Locator.find (L := L) a.t.split).1 u
    funext i
    have hit := (h.stable i).hit hh v b.prime (b.f w) ((b.degree w).trans hd) (b.gal w)
    rw [full,face,b.loc _ (g.flat (h.cool _)),Param.weilPart_comp _ _ b.compatible,
      ProbeData.size,h.size]
    exact hit.2


variable [Glass] [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [Plant K] [ArchPressure L]

lemma bound (nc : ∀ g : fieldMask e, ¬Chord g) {δ : ℝ}
    (le : ∀ i j, rate d.k d.sharp - δ ≤ pairScore K e ι (X (.inl i)) (X (.inr j)))
    {ε : ℝ} (he : 0 < ε) :
    -(chime z.prime a.t.n * (L _).gain a.t * glint ε *
      d.flash a.t (fun i => z.spectral K e ι (X i))) ≤
      δ + Real.log z.prime.val * z.prime.val ^ a.t.n * faint ε := by
  let P i := aut K e ι (X i)
  let b := rate d.k d.sharp - δ
  have lo i j : b ≤ d.price P i j := by
    simp_rw [price,ProbeData.size,h.size]
    exact le ..
  have hm x : b ≤ d.mix x (d.price P) := calc
    _ = d.mix x (fun _ _ => b) := by
      simp [mix, ← Finset.sum_mul, ← Finset.mul_sum, h.unit_y, h.unit_x]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (lo ..) (by positivity)
  have up := ArchPressure.pressed (L := L) (Plant.primed g h.toSeed) hm
  have r := up.marked (h.viable L nc) (h.shape L g) ε he
  unfold b at r
  linarith only [r]

end ProbeData.Steady


variable {K} [GeoAPI] [LiftAPI K] [SatakeAPI K]

lemma Stable.tensor (g : Ground K e ι) {a : Anchor e ℓ z} {X Y}
    (hx : Stable K ι a X) (hy : Stable K ι a Y) : Stable K ι a (X.tensor Y) where
  cool := hx.cool.tensor hy.cool
  ramp α := (hx.ramp α).tensor (hy.ramp α)
  hit h v hp w hd hc := by
    obtain ⟨hxg,hxa⟩ := hx.hit h v hp w hd hc
    obtain ⟨hyg,hya⟩ := hy.hit h v hp w hd hc
    rw [Spot.geo, Spot.spectral, gRead_tensor,gRead_tensor,
      g.aRead_tensor hx.cool hy.cool,g.aRead_tensor hx.cool hy.cool,
      hxg,hyg,hxa,hya]
    exact ⟨rfl,rfl⟩

omit [LiftAPI K] in
lemma Stable.one {a : Anchor e ℓ z} : Stable K ι a 1 where
  cool := Cool.one
  ramp _ := Ramp.exp (N := 0) IsNilpotent.zero (by intro w; rw [smul_zero,endExp_zero]; rfl)
  hit _ v _ w _ _ := by simp [Spot.geo, Spot.spectral,gRead_one,aRead_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
