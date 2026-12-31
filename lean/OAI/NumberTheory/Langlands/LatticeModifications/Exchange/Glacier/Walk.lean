module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.EpochLaw.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Lunar
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Polar
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Clearing

Walk from the landing bridge to both real components of Corridor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Euler MvPolynomial Permafrost Stereo
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}

variable {pose : Qty → ℚ → Prop} {t : XP.Narrow (f.years I)} {a : ℚ}
variable {u : Paid e F m c t a pose}
variable {M : Type} {G : Face}
variable {wm : Qty → Prop} {y : Bare e G m c wm}
variable {d : Deal y.hall x.hall M} {d' : Deal y.hall u.hall M}

theorem passageViaPrism : Bridge x u y d d' := by
  intro o good rule μ price
  obtain ⟨_,_,_,ext,scale,lights⟩ := good.lights
  exact Janus.bridge x.setup u.setup o.band o.price (t := o.tile') (δ := o.δ)
    good.old_shift good.new_shift scale lights (D := d.swap) (D' := d'.swap) rule price

end

section

variable {I : Type} {U : UFrame I} {f : Starlight} [Serre.Available.{0}] [Db.Law]
  {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {t : XP.Narrow (f.years I)} {a : ℚ}
  {p : Cuisine.Tide.Bay F}

theorem free_top (u : Paid e F m c t a (Cuisine.Aim p.Wide p a))
    (s : p.Sound) (ha : 0 < a) : ∃ w, u.allows w 0 := by
  obtain ⟨w,b,h⟩ := u.isOpen.some
  have hb : Cuisine.Aim p.Wide p a w b := h.sel
  have h' := hb.lower le_rfl hb.nonneg
  exact ⟨w,h'.live s ha,h'⟩

end

section
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law] {T : Table g f U} {H : T.Sky}
variable {e : Spool f U}

private lemma magneticX [OrbAPI] (h : H.Issued) (x : T.X e) : Magnetic x := by
  obtain ⟨u⟩ := h.xp e
  exact magnetic h.inert h.backedX
    (free_top u (Cuisine.strait_avenue h.sound).side h.aperture)

private lemma magneticY [OrbAPI] (h : H.Issued) (y : T.Y e) : Magnetic y := by
  obtain ⟨_,hp⟩ := h.someY
  obtain ⟨u⟩ := h.yp e hp
  exact magnetic h.inert (h.backedY hp)
    (free_top u (Cuisine.strait_avenue h.sound).run h.aperture)

theorem thrift_sponsor (y : T.Y e) (ψ : y.hall.cat → ℝ)
    (h : Thrift y.O.venue.P T.m ψ) : Sponsor y T.m ψ := by
  intro z hz
  obtain ⟨b,p,c⟩ := h {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  exact ⟨b,p,c z rfl⟩

theorem Earns.corridor [XP.Service] [SealLaw] [Polar]
    {v χ q}
    (earns : Earns H.x.k U T.F T.a T.recd T.c T.m v χ q)
    (h : H.Issued) (hv : v ≠ 0)
    (u : T.XP e H.x) {y : T.Y e}
    {ψ Ω r} (reads : H.Forecast y ψ (-v) Ω r)
    (φ : ℂ →L[ℝ] ℝ)
    (plus : IsCharge (φ ∘ ψ)) (budget : Sponsor y T.m (φ ∘ ψ)) :
    Corridor (T.game u y (φ ∘ ψ) (-v) q).batch Ω T.rates.κ (φ ∘ r) := by
  obtain ⟨_,hp⟩ := h.someY
  have direct := bare_direct (h.backedY hp) h.up y
  have normal := earns.normal
  rw [← Complex.ofReal_neg] at normal
  refine Polar.corridor u y φ q h reads (neg_ne_zero.mpr hv)
    (paid_degree h.backedX u) ?_ plus budget direct
  rw [show (T.game u y (φ ∘ ψ) (-v) q).axis = XP.duo 0 1 by
    funext i; cases i <;> rfl]
  exact normal

variable [OrbAPI] [CoreLaw] [XP.Service] [BookLaw]

theorem credit (h : H.Issued)
    {x : T.X e} {y : T.Y e} {χ : x.hall.cat → ℂ} {v : ℝ} (u : T.XP e H.x)
    (maker : Maker H.x.k U T.F T.a T.recd T.c T.m v χ)
    (light : Attractive (stepBank U _) x χ) :
    ∃ q, Earns H.x.k U T.F T.a T.recd T.c T.m v χ q ∧
      Ledge (stepBank U _) (T.pair x y) (T.pairX u y) q χ := by
  have transit : Change x u y (T.pair x y) (T.pairX u y) :=
    fun _ _ σ j Ω => (h.pullX x y u j σ Ω).symm
  exact lunar passageViaPrism transit h.inert h.backedX
    (free_top u (Cuisine.strait_avenue h.sound).side h.aperture) h.pos.ne' maker light

end

variable [OrbAPI] [CoreLaw] [XP.Service] [BookLaw]
variable [SealLaw] [Polar]
  [ValueAPI.{1,1}] [PlotAPI.{1,1,1}] [TrialAPI.{1,1}]

/-- Epoch clearing: Maker X and Forecast Y. -/
theorem epochLaw : EpochLaw := by
  refine ⟨?_, fun h => magneticX h, fun h => magneticY h⟩
  intro K _ _ S p l g I U f _ _ T H h e x y χ ψ v hv maker light lit fee fee' Ω r reads
  obtain ⟨u⟩ := h.xp e
  obtain ⟨q,earns,L⟩ := credit (y := y) h u maker light
  refine ⟨L.lit, L.color earns.wage (h.plays x y) (h.playsX u y) lit
    (S.clock.kappa_pos _ h.rates.pos).le (Jordan.integrableOn reads.cts) ?_⟩
  intro _ φ hφ plus
  refine ⟨T.game u y (φ ∘ ψ) (-v) q,rfl,rfl,rfl,rfl,?_⟩
  have budget : Sponsor y T.m (φ ∘ ψ) := by
    apply thrift_sponsor
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hφ
    rcases hφ with rfl|rfl
    · exact fee
    · exact fee'
  exact earns.corridor h hv u reads φ plus budget

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
