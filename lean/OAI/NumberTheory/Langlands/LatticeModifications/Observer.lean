module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI

/-!
# Observing the summit from a crown

The peak estate is independent of the crown. The crown contributes the
associated ordinary province, over which the summit portal spreads
fees. Plain counters on ordinary charts serve as the inputs to chamber
construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall Supply Peak

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  (σ : Summit t Ω) (k : Crown t.D)

abbrev Summit.eagle : Eagle s Ω :=
  ⟨t.air,t.rent,k.province,σ.O,σ.site,σ.portal k.on⟩

lemma Summit.bill_dock (valid : t.Valid)
    {b Y i} (u : σ.Deck b Y i) (d) :
    k.bill Y d ∘ (σ.eagle k).portal b =
      σ.F.bunker.fee i (u.transplant.fee d) := by
  rw [k.bill_on Y (k.ordinary valid.ordinary Y)]
  exact σ.portal_fee_dock k.on b ⟨_,_⟩ u d

variable {F G : Face} (paint : (G → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ)

namespace EaglePath

variable (t)

abbrev dial := s.q.dial t.neutral G paint

abbrev crate (Y : t.D.Rig) : Crate t G :=
  ⟨Y,(t.D.A.alcove (t.dial paint)).price Y,paint⟩

lemma dial_width (x) :
    (t.dial paint).width x = t.air.rows (S.clock.bleed (paint x)) :=
  funext fun j => s.q.dial_width t.neutral G paint x j

lemma packed {Y} (h : (t.crate paint Y).Q.Healthy) :
    (t.crate paint Y).Packed := by
  refine ⟨h, fun x => ?_⟩
  rw [show (t.crate paint Y).pigment = paint from rfl,← dial_width]
  rfl

end EaglePath

variable (t) in
abbrev EaglePath.prices (k : Crown t.D) (paint : (G → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ)
    (Y) : k.province.O.Prices (t.crate paint Y).Q :=
  ((k.table t.stamps).plain G paint).price Y

lemma Summit.Sound.ventures {f : Feather s F} {d : F → ℚ} {σ : Summit t Ω} (h : σ.Sound)
    (good : f.Good t.rent d) {Y} (hx : (t.crate paint Y).Q.Healthy)
    (fc : f.Shows (t.crate paint Y))
    {b i} (u : σ.Deck b Y i) :
    (σ.eagle k).Ventures (σ.mount f d i)
      (σ.prices f d i) (t.prices k paint Y) (σ.ramp f d (t.crate paint Y) u) b := by
  have r := h.isRamp good (t.packed paint hx) fc u
  have color v :
      (σ.prices f d i).pigment ((σ.ramp f d (t.crate paint Y) u).wd v) =
        f.paint (G.extendTo F v,0) := by
    rw [r.wd]; exact f.pigment_inlet (σ.mount f d i) v
  refine ⟨r, rfl, ?_, ?_, ?_, ?_⟩
  · intro d; exact (σ.bill_dock k h.valid u d).symm
  · intro v; rw [color,f.paint_total]; exact fc.hue v
  · intro v; rw [color,f.paint_ap]
  · intro v vp
    rw [color,f.paint_mx,f.paint_my]
    exact ⟨good.x (Face.extendTo_nonneg vp),good.y (Face.extendTo_nonneg vp)⟩

namespace Summit.Sound

variable [Bunker.EstateAPI l.ground] {σ : Summit t Ω} (h : σ.Sound)
include h

lemma tiler {ν} (b : σ.A.D.Balanced ν) (f : Feather s F) (d i) :
    ((σ.prices f d i).reprice (σ.sale ν)).Tiler :=
  h.policy.tiler (h.paid b) i (f.pigment d)

lemma barometric {f : Feather s F} {d} (g : f.Good t.rent d) (i) :
    (σ.eagle k).Barometric (σ.mount f d i) f (σ.prices f d i) := by
  refine ⟨h.good g i, ?_, ?_, ?_⟩
  · intro v; exact f.pigment_nominal (σ.mount f d i) v
  · intro w hw hp; exact g.wide h.valid.rent.rate.le hw hp
  · exact h.policy.tiler (h.paid h.average.toBalanced) i (f.pigment d)

end Summit.Sound

structure Summit.Revered (σ : Summit t Ω) : Prop where
  valid (k : Crown t.D) : (σ.eagle k).Valid
  usable (k : Crown t.D) {ν} : σ.A.D.Average ν → (σ.eagle k).Usable (σ.sale ν)

def Sovereign.Vantage (b : Sovereign) := b.Every fun σ => σ.Revered

end OAI.NumberTheory.Langlands.LatticeModifications
