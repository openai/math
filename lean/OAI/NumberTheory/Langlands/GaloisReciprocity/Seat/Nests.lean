module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Marginal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Stable aperture containment

A comparison seen at sufficiently high width transfers to any
width broad separately for each slot. To *prove* stable containment
it suffices to check it at one jointly broad width.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K) (C : R.Bundle)

/-- Stable aperture inclusion. -/
def Nests (p : Nat.Primes) (a b : ℝ) (F G : Profile K.G) : Prop :=
  ∀ᶠ w in atTop, S.aper C w p a b F ≤ S.aper C w p a b G

variable {S} {p q : Nat.Primes} {v w a b : ℝ} {F G : Profile K.G}

theorem Valid.frequently_retained (s : S.Valid) :
    ∃ᶠ q in cofinite, q ∈ S.m.retained :=
  frequently_cofinite_iff_infinite.mpr (infinite_of_isSparse_compl s.phase.motion.sparse)

theorem exists_inBand (K : Sky) (F : Profile K.G) :
    ∃ a b, InBand K F a b := by
  have h := F.hasCompactSupport.image (show Continuous (fun z : K.Z => z.1.toAdd) by fun_prop)
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨a, b, .of_forall fun z hz => ?_⟩
  have h' : z ∈ tsupport F.toFun := subset_tsupport _ hz
  exact ⟨ha ⟨z,h',rfl⟩, hb ⟨z,h',rfl⟩⟩

theorem eventually_arc (K : Sky) (F : Profile K.G) : ∀ᶠ q in cofinite, Arc K q F := by
  obtain ⟨a,b,h⟩ := exists_inBand K F
  filter_upwards [tendsto_logPrime.eventually (eventually_gt_atTop (b-a))] with q k
  exact ⟨a,b,k,h⟩

variable {C} in
theorem Nests.trans {H} (h : S.Nests C p a b F G) (k : S.Nests C p a b G H) :
    S.Nests C p a b F H :=
  (h.and k).mono (fun _ e => e.1.trans e.2)

namespace Laws

variable (s : S.Laws) (hp : p ∈ S.m.retained)
include s hp

theorem shuttle (hq : q ∈ S.m.retained) (hne : q ≠ p) (ha : Arc K q F)
    (hv : F.mass ≤ v) (h : v ≤ w) :
    S.Shuttle C q v w p F :=
  ⟨s.toGeneric, s.station hp, s.phase.subset hq, hv, h,
    s.radWin C hp hq hne ha hv h⟩

theorem cof_shuttle (F) :
    ∀ᶠ q in cofinite, q ∈ S.m.retained →
      ∀ {v w}, F.mass ≤ v → v ≤ w → S.Shuttle C q v w p F := by
  filter_upwards [eventually_arc K F, eventually_cofinite_ne p] with q ha hne hq
  exact s.shuttle C hp hq hne ha

theorem nests_mono (h : F.toFun ≤ᵐ[K.κ] G) : S.Nests C p a b F G :=
  (eventually_ge_atTop (0:ℝ)).mono (fun _ hw =>
    (s.station hp).sp_mono _ _ _ _ (s.slot_mono C hw h))

theorem nests_cross {j} (t : Twin K p j F G) (d : ∀ e, S.Cross p j e F G (b-a)) :
    S.Nests C p a b F G :=
  (eventually_ge_atTop (F.mass + G.mass)).mono fun _ hw =>
    (S.P.place p).le_of_ele fun e => s.cross C hp t hw (d e)

variable {C}

theorem of_nests (h : S.Nests C p a b F G) (hf : F.mass ≤ v) (hg : G.mass ≤ v) :
    S.aper C v p a b F ≤ S.aper C v p a b G := by
  obtain ⟨w,k,hw⟩ := (h.and (eventually_ge_atTop v)).exists
  obtain ⟨q,hq,l,r⟩ := (s.frequently_retained.and_eventually
    ((s.cof_shuttle C hp F).and (s.cof_shuttle C hp G))).exists
  rw [← (l hq hf hw).carry, ← (r hq hg hw).carry]
  exact (S.ferry_radWin ..).mono k

theorem nests_of_joint (hv : (F ⊔ G).mass ≤ v)
    (h : S.aper C v p a b F ≤ S.aper C v p a b G) :
    S.Nests C p a b F G := by
  obtain ⟨q,hq,k⟩ :=
    (s.frequently_retained.and_eventually (s.cof_shuttle C hp (F ⊔ G))).exists
  filter_upwards [eventually_ge_atTop v] with w hw
  have e := k hq hv hw
  have f : F.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) := .of_forall fun _ => le_sup_left
  have g : G.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) := .of_forall fun _ => le_sup_right
  refine ((e.fast a b).le_iff (e.sub a b (s.slot_mono C e.nonneg' f))
    (e.sub a b (s.slot_mono C e.nonneg' g))).mp ?_
  rw [show S.sp _ _ _ _ _ _ = S.aper C w p a b F from rfl,
    show S.sp _ _ _ _ _ _ = S.aper C w p a b G from rfl,
    (e.mono f).carry, (e.mono g).carry]
  exact h

end Laws

theorem Cancel.nests_add (k : S.Cancel) (hp : p ∈ S.m.retained) (H) :
    S.Nests C p a b (F+H) (G+H) ↔ S.Nests C p a b F G := by
  have he := eventually_ge_atTop ((F ⊔ G).mass + H.mass)
  constructor
  · exact fun h => (he.and h).mono fun _ z => (S.P.place p).le_of_ele fun e =>
      (k C F G H hp z.1 a b e).mp (e.ele_of_le z.2)
  · exact fun h => (he.and h).mono fun _ z => (S.P.place p).le_of_ele fun e =>
      (k C F G H hp z.1 a b e).mpr (e.ele_of_le z.2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
