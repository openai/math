module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Glazing

/-! # Restriction of raw kernels -/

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

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

abbrev resG (w f g) :=
  ((J w f).bundle X).map ((J w g).bundle X) (q.res w f g)

abbrev radG (p u w f) :=
  ((J u f).bundle X).map ((J w f).bundle X) (q.rad p u w f)

lemma resG_epic (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.resG w f g).Epic :=
  Bundle.epic_map _ _ (q.res_epic hf hg h)

private lemma eq_pull {D : Ac} [Abel D] [Measured D] {U V : D}
    {a : Mor U V} (ha : a.Epic) {W : Sb U} {Z : Sb V} (h : a.push W ≤ Z)
    (e : rk (⊤ : Sb U) - rk W = rk (⊤ : Sb V) - rk Z) : W = a.pull Z := by
  apply eq_of_le_of_rk_ge (Mor.push_le_iff.mp h)
  have j := a.gap_gc ⊤ Z
  rw [Mor.push_top, ha.range, gap,gap,top_inf_eq,top_inf_eq] at j
  linarith

lemma glaze_kernel (hf : l.SlotOK w f) (h : f ≤ A.profile) :
    q.glaze A w f = (q.resG w A.profile f).ker := by
  rw [← Mor.pull_bot]
  apply eq_pull (q.resG_epic (k.box ..) hf h)
  · refine ((q.booth_slot A hf h).gen.push_push_le (q.screen A w f)).trans ?_
    rw [fiberLeft]
    change (q.slit hf).gen.push ((q.C.gen ◁ₐ l.portG (.slot A) w f).push
      ((Port.slot A).D l w f q.C)) ≤ ⊥
    rw [← k.est.kernel (p := .slot A) hf h q.C, Mor.push_ker, Sq.push_bot]
  · rw [(q.glazing ..).rank_fit h, rk_bot, sub_zero, Sb.rk_top, mul_comm]
    exact ((k.facts hf).rank X.gen).symm

lemma glaze_res_fit (w) (h : B ≤ A) (hf : f ≤ B.profile) :
    q.glaze A w f = (q.resG w A.profile B.profile).pull (q.glaze B w f) := by
  have h' := Box.profile_mono (G := G) h
  apply eq_pull (q.resG_epic (k.box ..) (k.box ..) h')
  · refine ((q.booth_res h w).gen.push_push_le _).trans
      ((q.booth B w).gen.push_mono (show _ ≤ q.screen B w f from ?_))
    rw [screen,screen, k.label.slot_res_fit k.tape w h hf,
      (tLeft_exact _).sub_pull, Mor.push_le_iff, fiberLeft]
    exact le_rfl
  · rw [(q.glazing ..).rank_fit hf, (q.glazing ..).rank_fit (hf.trans h')]

lemma glaze_rad_le (hp : p ∈ t.uses) (h : u ≤ w) (A : Box L) (f) :
    (q.radG p u w A.profile).push (q.glaze A u f) ≤ q.glaze A w f := by
  refine ((q.booth_rad A hp h).gen.push_push_le _).trans
    ((q.booth A w).gen.push_mono (show _ ≤ q.screen A w f from ?_))
  rw [screen,screen, ← k.label.slot_rad_pull k.tape hp A h,
    (tLeft_exact _).sub_pull, Mor.push_le_iff, fiberLeft]
  exact le_rfl

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
