module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Locomotive
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Convey
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Assembling rides for humming years
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG Supply Lab

section
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I : Type} {S : Theme I} {U : UFrame I} {x : S.Show U}
    {k : Bench.Cart x.scenery.bench N} {c : Seal.Mode}
    {F G : Face} {m n : S.Records} {r : ℝ}
    [SealLaw]

private theorem sit_slide {e t}
    (u : x.Fair k c F m e) (v : x.Fair k c F m t) :
    e.action.DSlide t.action (𝟙 _) := by
  have w := x.admits_here c F m
  unfold Theme.Show.Admits at w
  rw [Face.route_self] at w
  exact u.carnival.slide_entry u.staffed v.staffed
    (u.carnival.acoustic.ready.seated _) v.carnival.toFestive v.carnival.rides w (.refl _ _)

private theorem step_slide [BookLaw] (h : x.Admission c F m G n r) {e t}
    (u : x.Fair k c F m e) (v : x.Fair k c G n t) :
    e.action.DSlide t.action (x.next c F m G n) := by
  refine u.carnival.slide_entry u.staffed v.staffed
    (h.target.ready.seated _) v.carnival.toFestive ?_ h.admits h.points
  rw [x.cast_eq c h.includes]
  exact h.includes.ride u.curtain k v.curtain (.id _) v.ae v.carnival.rides

end

namespace Emission
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

section
variable {K : Ac.{0}} [Tensor K]
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J}
    {x : Years K S} {y : Years K T} {k : TFun N K}
    [Serre.Available.{0}]

private theorem gate_admit [DayLaw] {p s} {F G : Face} {m} {c}
    (a : (bareDepot K c).Gate U x p s F G m) :
    (x.stage U).Admission c F m G m 1 := by
  obtain ⟨_,i⟩ := a.src
  obtain ⟨_,j⟩ := a.tgt
  exact ⟨i.sale c j (.self _ a.le a.slots), a.admits⟩

variable [DayLaw] [BookLaw] [SealLaw] [CurtainLaw N]

lemma Years.Hum.mk_drives (h : x.Hum k) (c : Seal.Mode)
    (warm : ∀ ⦃p s F m⦄, x.Grown U p s F m → (h.rail U c F m).Warm) :
    h.Drives U c where
  here i := ⟨warm i, warm i,
    fun _ _ a b => sit_slide (Theme.Show.pat_fair a) (Theme.Show.pat_fair b), _, .refl _⟩
  incl i := by
    obtain ⟨_,a⟩ := i.src
    obtain ⟨_,b⟩ := i.tgt
    have j := (a.sale c b i.aug).admit
    exact ⟨warm i.src, warm i.tgt,
      fun _ _ e t => step_slide j (Theme.Show.pat_fair e) (Theme.Show.pat_fair t), _,
      j.at_here.shows (Lab.base_mem _)⟩
  gate i := ⟨warm i.src, warm i.tgt, fun _ _ a b =>
    (gate_admit i).garnish h.cart (Theme.Show.pat_fair a) (Theme.Show.pat_fair b)⟩
  gate_inv {p s F G m} iso i := by
    have := show IsIso ((x.stage U).next c F m G m) from iso
    exact ⟨warm i.tgt, warm i.src, fun _ _ b a =>
      (gate_admit i).garnish_inv h.cart (Theme.Show.pat_fair b) (Theme.Show.pat_fair a)⟩

omit [DayLaw] [BookLaw] [SealLaw] [CurtainLaw N] in
private lemma Years.Hum.conveys (h : x.Hum k) {c F m e}
    (u : (h.rail U c F m).host e) :
    (x.screen U F m).Conveys k.toAF c e := by
  change (x.stage U).Patron h.cart F m c e at u
  exact ⟨⟨u.open'.clear, h.cart.weight⟩, u.carnival, u.voice, u.staffed⟩

end

theorem driveLaw_of [DayLaw] [BookLaw] [SealLaw] [CurtainLaw N] [MoritaLaw] [BareLaw]
    (warm : ∀ [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {U : UFrame I} [U.CI] {x : Years K S} {k : TFun N K}
      (h : x.Hum k) (c : Seal.Mode) {p s F m},
      x.Grown U p s F m → (h.rail U c F m).Warm)
    (dense : ∀ [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {U : UFrame I} [U.CI] {x : Years K S} {p s F m},
      x.Grown U p s F m → (∀ᶠ i in U.f, (x i).Wide) →
        ∀ c, (x.screen U F m).Dense c) :
    DriveLaw N where
  local_drive h _ _ c := h.mk_drives c (fun _ _ _ _ i => warm h c i)
  air h g c f := by
    have d := dense f.src f.ignited.wide c
    have i := (BareLaw.valid _ c).emits f
    exact ⟨warm h c f.src, warm g c f.tgt, fun _ _ a b =>
      i.convey d (h.conveys a) (g.conveys b), _, i.shows (Lab.base_mem _)⟩

end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
