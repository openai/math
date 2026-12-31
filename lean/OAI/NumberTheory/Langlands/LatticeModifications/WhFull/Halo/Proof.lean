module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.PageProof
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Louden
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Docket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Defending wider challenges

Carry narrow challenger price into the wider palette.

* Defense travels along a neutral tape on which prices match:
  simply precompose challenges, also after amplification.
* Use a diagonal mint tape with our fleet of chosen coins.
* Neutrality by foil.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo

open PIT FullTest Supply Filter Bursary FairCut
open scoped Ac

section Tape

open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {U : UFrame I} {a b c : Batch M.N}

/-- Price through a self-receipt. -/
abbrev rate (P : Plate p) (a : Batch M.N) := P.claim (pence a)

structure Links (U : UFrame I) (P Q : Plate p) (g : Tape M a b) : Prop where
  left : ∀ᶠ i in U.f, a.Aligned i
  right : ∀ᶠ i in U.f, b.Aligned i
  paid : ∀ᶠ i in U.f, (g.map p i).push (rate P a i) = rate Q b i

theorem fires (g : Tape M a b) (f : Tape M b c) (i) :
    (g.seq f).fire i = g.fire i ≫ₐ f.fire i :=
  Machine.fire_seq ..

theorem maps (g : Tape M a b) (f : Tape M b c) (i) :
    (g.seq f).map p i = g.map p i ≫ₐ f.map p i :=
  (congrArg (p i).eye.map (fires g f i)).trans (Bench.Eye.map_seq ..)

section

def Quiet (U : UFrame I) (p : Lamps M) (r : I → ℝ) (g : Tape M a b) :=
  Tendsto (fun i => (p i).ν (g.map p i).ker.obj / r i) U.f (𝓝 0) ∧
  Tendsto (fun i => (p i).ν (g.map p i).range.quot / r i) U.f (𝓝 0)

variable {r : I → ℝ} {g : Tape M a b} {f : Tape M b c}

theorem quiet (nn : 0 ≤ r) :
    Quiet U p r g ↔ Tendsto (fun i => (p i).damage (g.fire i) / r i) U.f (𝓝 0) := by
  constructor
  · intro h
    simpa only [Lamp.damage, add_div, add_zero] using! h.1.add h.2
  · intro h
    exact ⟨squeeze_zero (fun i => div_nonneg ((p i).ν_nonneg _) (nn i)) (fun i =>
        div_le_div_of_nonneg_right ((p i).ker_le_damage _) (nn i)) h,
      squeeze_zero (fun i => div_nonneg ((p i).ν_nonneg _) (nn i)) (fun i =>
        div_le_div_of_nonneg_right ((p i).coker_le_damage _) (nn i)) h⟩

theorem quiet_seq (hp : ∀ i, (p i).Full) (nn : 0 ≤ r) (hg : Quiet U p r g)
    (hf : Quiet U p r f) : Quiet U p r (g.seq f) := by
  have t := ((quiet nn).mp hg).add ((quiet nn).mp hf)
  rw [add_zero] at t
  refine (quiet nn).mpr (squeeze_zero (fun i => div_nonneg ((p i).damage_nonneg _) (nn i))
    (fun i => ?_) t)
  rw [fires, ← add_div]
  exact div_le_div_of_nonneg_right ((hp i).damage_seq ..) (nn i)

theorem quiet_one : Quiet s.U p 1 g ↔ g.Neutral s p := by
  simp only [Quiet, Pi.one_apply, div_one]
  rfl

theorem neutral_seq (hp : ∀ i, (p i).Full) (hg : g.Neutral s p) (hf : f.Neutral s p) :
    (g.seq f).Neutral s p :=
  quiet_one.mp (quiet_seq hp zero_le_one (quiet_one.mpr hg) (quiet_one.mpr hf))

end

variable {P Q : Plate p} {g : Tape M a b} {E : Battery M}
    {G : Tape M (amp E a) (amp E b)}

theorem Links.redeem (hp : ∀ i, (p i).Full) (L : Links U P Q g) (f : Tape M b c) :
    ∀ᶠ i in U.f,
      (redeem p i (g.seq f)).push (plan _ _ i P) =
        (redeem p i f).push (plan _ _ i Q) := by
  filter_upwards [L.left, L.right, L.paid] with i x y e
  rw [redeem_push hp x, redeem_push hp y, maps, Mor.seq_push, e]

theorem turn_rate (i) (hp : (p i).Full) :
    turn E (rate P a i) = rate P (amp E a) i :=
  turn_claim _ hp P _

theorem Links.boost (hp : ∀ i, (p i).Full) (L : Links U P Q g) (B : Boost E p g G) :
    Links U P Q G := by
  refine ⟨L.left, L.right, L.paid.mono fun i e => ?_⟩
  rw [← turn_rate _ (hp i), ← turn_rate _ (hp i), ← turn_push (hp i) B, e]

theorem normalized (hp : ∀ i, (p i).Full) (n : g.Neutral s p) (B : Boost E p g G)
    {f : Tape M (amp E b) (amp E c)} (h : Normalized s.U p E f) :
    Normalized s.U p E (G.seq f) := by
  refine ⟨h.1, quiet_seq hp (r := levelOf E)
    (fun i => (M.bench i).rank_nonneg _) ?_ h.2⟩
  refine ⟨Tendsto.congr' ?_ n.1, Tendsto.congr' ?_ n.2⟩
  · filter_upwards [h.1] with i z
    rw [boost_ker (hp i) B, mul_div_cancel_right₀ _ z.ne']
  · filter_upwards [h.1] with i z
    rw [boost_range (hp i) B, mul_div_cancel_right₀ _ z.ne']

theorem harmless (hp : ∀ i, (p i).Full) (al : ∀ᶠ i in U.f, (amp E b).Aligned i)
    {f : Tape M (amp E b) (amp E c)} (n : Normalized U p E f) :
    Harmless U p E (collect p E f) := by
  -- as in CatalystProof
  refine ⟨Tendsto.congr' ?_ n.2.1, Tendsto.congr' ?_ n.2.2⟩
  · filter_upwards [al] with i z
    rw [collect, (IsoA.inv_monic _).ker_seq, redeem_ker hp z]
  · filter_upwards [al] with i z
    rw [collect, coker_right _ _ (IsoA.inv_isIso _), redeem_range hp z]

theorem coincide {X : ∀ i, (p i).C} {L H R : ∀ i, Sb (X i)}
    (h : Coincide U p E L H) (e : ∀ᶠ i in U.f, L i = R i) : Coincide U p E R H :=
  ⟨Tendsto.congr' (e.mono fun _ t => by dsimp only; rw [t]) h.1,
    Tendsto.congr' (e.mono fun _ t => by dsimp only; rw [t]) h.2⟩

end Tape

open Emission Oriel

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records} {q : Batch (x.machine m).N}
    {F H : Face} {h : Ok U m q} {wage : Sb (vault U m h)} {P Q : Plate (x.lamp m)}
    {a b : Batch (x.machine m).N} {g : Tape (x.machine m) a b}

theorem defend (bal : ∀ i, (x.lamp m i).Balanced)
    (L : Links U P Q g) (n : g.Neutral (m.station U H) (x.lamp m))
    (src : Answers F h P a wage) : Answers H h Q b wage := by
  have hp i := (bal i).toFull
  constructor
  · intro f neutral
    have t := src.honors _ (neutral_seq hp n neutral)
    obtain ⟨u, iso⟩ := Impeller.climb (m.station U H) bal (fun i => redeem _ i f) h
      (Tendsto.congr' (L.right.mono fun _ e => (redeem_ker hp e).symm) neutral.1)
      (Tendsto.congr' (L.right.mono fun _ e => by dsimp only; rw [redeem_range hp e]) neutral.2)
    refine ⟨u, iso, ?_⟩
    rw [← t.intact]
    unfold redirect deposit
    rw [← ULPlan.sub_push, ← ULPlan.sub_push]
    exact ((step x U).sub_congr_ae _ (L.redeem hp f)).symm
  · intro E f hf
    obtain ⟨G, B⟩ := boosted E (x.lamp m) g
    have L' := L.boost hp B
    have t := src.ratifies _ _ (normalized hp n B hf)
    refine ⟨harmless hp L'.right hf, fun ξ e => coincide (t.intact ξ e) ?_⟩
    filter_upwards [L'.redeem hp f] with i eq
    rw [collect, collect, Mor.seq_push, eq, Mor.seq_push]

end

section Diagonal

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I} {a : Batch M.N}

theorem rate_cut (hp : ∀ i, (p i).Full) (Q : Plate p)
    {J : Type} [Fintype J] {A : J → Tokens} {X : J → M.N i}
    (d : Dial M i (a i) A X) :
    (d.seam (powerLine hp i)).Cut (fun j => Q.cut i (A j)) (rate Q a i) := by
  have k := d.seam_cut (powerLine hp i) (hp i).bright Q (pence a i)
  have eq : (fun j => Q.signed i (A j) (pence a i (d.idx j))) = fun j => Q.cut i (A j) := by
    funext j
    rw [pence, Batch.words, d.wd]
    erw [Plate.signed, Slip.penny_map, Bench.Eye.map_aid, Mor.aid_push]
    rfl
  rw [eq] at k
  exact k

variable {F : Face} {u : Fleet M} {y : Qty} {g : I → Marker}

theorem annual (hp : ∀ i, (p i).Full) (t : Twinkle s (coord y) g a)
    (fund : Funded s.U s.K u) (Q : Plate p) :
    ∀ᶠ i in s.U.f, ∃ f : Mat (M.R i) (M.bench i).A (prune F a i) (a i),
      GildUp M i f ∧ ((p i).eye.map (M.fire i f)).push (rate Q (prune F a) i) =
        rate (extendPrice F Q u) a i := by
  filter_upwards [t.allowed.valid, t.terms, fund] with i valid terms coins
  let B := a.words i
  let A j := crop F (B j)
  let D j := waste F (B j)
  let X := a.termAux i
  let d : Dial M i (prune F a i) A X := ⟨.refl _, fun _ => Posture.refl _⟩
  let e : Dial M i (a i) B X := Dial.basic fun j => (terms j).1
  let v j := u i (D j)
  have ink := d.ink_paint e v fun j => by
    unfold A D
    rw [← deg_union crop_disjoint, crop_union]
  refine ⟨_, ⟨_, _, _, _, _, _, _, fun _ => waste_nonneg, fun j =>
    coins _ (waste_subset.trans ((a.subset_use i j).trans valid)) waste_steps, ink⟩, ?_⟩
  exact ((ink.diagonal.arrow _).push (rate_cut hp Q d)).eq
    (rate_cut hp (extendPrice F Q u) e)

theorem diagonal [FoilLaw] (w : Wing F s.F y) (k : Aboard s p)
    (fund : Funded s.U s.K u) (t : Twinkle s (coord y) g a) (pl : Plain s.U a) (Q : Plate p) :
    ∃ f : Tape M (prune F a) a, Links s.U Q (extendPrice F Q u) f ∧ f.Neutral s p := by
  obtain ⟨f, hf⟩ := s.U.eventually_exists.mp (annual (F := F) k.full t fund Q)
  have r := prune_twinkle w t pl
  exact ⟨f, ⟨r.terms.mono fun _ h j => (h j).1, t.terms.mono fun _ h j => (h j).1,
      hf.mono fun _ => And.right⟩, FoilLaw.neutral k r t (hf.mono fun _ => And.left)⟩

end Diagonal

public theorem haloProof [FoilLaw] : HaloLaw where
  extend_price := by
    intro _ I K _ T x U m q F H y g u Q a h wage w k bal fund t pl src
    obtain ⟨_, L, n⟩ := diagonal w k fund t pl Q
    exact defend bal L n src

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo
