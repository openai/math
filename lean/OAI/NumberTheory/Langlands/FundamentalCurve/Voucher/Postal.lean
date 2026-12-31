module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Stamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-! # Bridges to all needed slots -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Scene

private lemma descend
    {I : Type} {U : UFrame I} {W : I → Arith} {V : Arith} {p : Passage U W V}
    {A C : ∀ i, (W i).Bundle} {X Z : V.Bundle} (b : Bridge p A X)
    {f : ∀ i, Mor (A i).obj (C i).obj} {g : Mor X.obj Z.obj}
    (hf : ∀ i, (f i).Epic) (hg : g.Epic)
    (h : b.Recover (fun i => ((A i).map (C i) (f i)).ker) (X.map Z g).ker) :
    ∃ c : Bridge p C Z, b.mor c f = g := by
  obtain ⟨_,c,_,hc⟩ := h.complete_short (K := Bundle.of g.ker.obj)
    (C := fun i => Bundle.of (f i).ker.obj) (f := fun i => (f i).ker.incl)
    ⟨g.ker.incl_monic,g.exact_ker,hg⟩
    (.of_forall fun i => ⟨(f i).ker.incl_monic,(f i).exact_ker,hf i⟩)
  exact ⟨c,hc⟩

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [GoodModelAPI]
variable (s : Scene B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable {f g : Profile G}
variable [LimitSpecAPI]
variable [SampleAPI] [EvalMPAPI] [EvalRank]
variable [SetupPricesAPI] [RatesAPI]
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable (r : Ballot a F l m l' m')
include r

private lemma via (w) (hf : l.SlotOK 0 f) (le : f ≤ A.profile) :
    ∃ c : Bridge a (B.jet w f) (s.label.slots.slot w f),
      (s.wall A w).mor c (fun i => (B.q i).res _ _ _) = s.label.boxMap A w f := by
  let := r.ambient
  have hs := (s.prices r).slots.valid
  have ok := s.ok r hf w
  refine descend _ (fun i => (B.q i).res_epic (k.box _ _) (hf.all_width _) le)
    (hs.boxMap_epic _ ok le) ?_
  have eq : B.fog A w f = fun i => ((B.wall A w i).map (B.jet w f i) ((B.q i).res _ _ _)).ker :=
    funext fun i => (B.q i).glaze_kernel (hf.all_width _) le
  rw [← eq, ← Bundle.fiber_ker, hs.boxMap_ker _ ok le, (ok.regular A w).fiber_sat]
  refine ⟨s.postmark ..,ok.regular ..,?_⟩
  rw [slot_fare (s.prices r).slots ok le, s.wall_deg, s.equal_fare r hf]
  exact s.toLive.fog_fit w hf le

private lemma via_iff (hf : l.SlotOK 0 f) (le : C ≤ A) (fit : f ≤ C.profile)
    (c : Bridge a (B.jet w f) (s.label.slots.slot w f)) :
    (s.wall A w).mor c (fun i => (B.q i).res _ _ _) = s.label.boxMap A w f ↔
    (s.wall C w).mor c (fun i => (B.q i).res _ _ _) = s.label.boxMap C w f := by
  rw [← (s.prices r).slots.valid.res_boxMap (s.ok r hf w) le fit,
    ← (s.valid.res_epic s.full le w).cancel, ← s.res, ← Bridge.mor_seq]
  rw [(s.wall A w).mor_congr c (.of_forall fun i =>
    (B.q i).res_res (k.box _ A) (k.box _ C) (hf.all_width _) (Box.profile_mono le) fit)]

private lemma universal (w) (hf : l.SlotOK 0 f) :
    ∃ c : Bridge a (B.jet w f) (s.label.slots.slot w f),
      ∀ A : Box L, f ≤ A.profile →
        (s.wall A w).mor c (fun i => (B.q i).res _ _ _) = s.label.boxMap A w f := by
  obtain ⟨C,cc⟩ := hf.fits.resolve_left (not_lt.mpr f.mass_nonneg)
  obtain ⟨c,hc⟩ := s.via r w hf cc
  refine ⟨c,fun A fit => ?_⟩
  have le := le_inf cc fit
  rcases Box.profile_inf (G := G) C A with eq|⟨D,d₁,d₂,eq⟩ <;> rw [eq] at le
  · have hz : f = 0 := bot_unique le
    have rank : (s.label.slots.slot w f).rank = 0 := by
      rw [(s.prices r).slots.valid.rank (s.ok r hf w), hz]; simp
    have z := T.rank_eq_zero.mp rank
    exact (s.tape.S A w).map_injective (s.label.slots.slot w f)
      ((z.eq_to _).trans (z.eq_to _).symm)
  · exact (s.via_iff r hf d₂ le c).mpr ((s.via_iff r hf d₁ le c).mp hc)

@[no_expose] def postal (w) (hf : l.SlotOK 0 f) :=
  (s.universal r w hf).choose

lemma postal_spec (w) (hf : l.SlotOK 0 f) (fit : f ≤ A.profile) :
    (s.wall A w).mor (s.postal r w hf) (fun i => (B.q i).res _ _ _) = s.label.boxMap A w f :=
  (s.universal r w hf).choose_spec A fit

lemma postal_res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    (s.postal r w hf).mor (s.postal r w hg) (fun i => (B.q i).res _ _ _) =
      s.label.slots.res w f g := by
  obtain ⟨A,fit⟩ := hf.fits.resolve_left (not_lt.mpr f.mass_nonneg)
  have slots := (s.prices r).slots.valid
  rw [← (slots.boxMap_epic _ (s.ok r hf w) fit).cancel,
    slots.boxMap_res _ ⟨s.ok r hg w,s.ok r hf w,le⟩ fit, ← s.postal_spec r w hf fit,
    ← s.postal_spec r w hg (le.trans fit), ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (.of_forall fun i =>
    (B.q i).res_res (k.box _ _) (hf.all_width _) (hg.all_width _) fit le)

lemma postal_rad (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (s.postal r u hf).mor (s.postal r w hf) (fun i => (B.q i).rad p _ _ _) =
      s.label.slots.rad p u w f := by
  obtain ⟨A,fit⟩ := hf.fits.resolve_left (not_lt.mpr f.mass_nonneg)
  have slots := (s.prices r).slots.valid
  rw [← (slots.boxMap_epic _ (s.ok r hf u) fit).cancel,
    slots.boxMap_rad A (s.uses.symm ▸ hp) (s.ok r hf u) fit le,
    ← s.postal_spec r u hf fit, ← s.postal_spec r w hf fit, ← s.rad,
    ← Bridge.mor_seq, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (.of_forall fun i =>
    ((B.q i).rad_res (k.box _ _) (hf.all_width _) fit hp (by gcongr)).symm)

lemma postal_ev (hw : 0 ≤ w) (hf : l.SlotOK 0 f) :
    (s.paper w).mor (s.postal r w hf) (fun i => (B.q i).ev _ _) = s.label.eval w f := by
  obtain ⟨A,fit⟩ := hf.fits.resolve_left (not_lt.mpr f.mass_nonneg)
  rw [← (s.prices r).slots.valid.ev_boxMap _ (s.ok r hf w) fit hw,
    ← s.postal_spec r w hf fit, ← s.ev, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ ((s.toLive.wide w).mono fun i hi =>
    ((B.q i).ev_res (k.box _ _) (hf.all_width _) fit hi).symm)

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
