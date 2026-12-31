module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Basin
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Trident
import OAI.NumberTheory.Langlands.LatticeModifications.UpperRates

/-!
# Upstairs drinking: excess upgrade at a stationary tier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

namespace Permit

variable [Serre.Available.{0}] {D : Daylight S} {c : Census} (P : Permit D c h)
  {T : I → Terrain l y} {g f : Face} {j : ℕ}
  (fit : Terrain.Fitting U f T) (sub : g ⊆ f) (unary : g.slots = {j})

include P

section
include fit sub unary

lemma feast {d : Deck U} (under : d.Under f) (covers : d.Covers g) :
    ∃ v : Stay h.plate U y, v.T = T ∧ v.g = g ∧ v.d = d := by
  obtain ⟨_,final,climate⟩ := fit.limit
  have hearth := P.warm.hearth (e := fun _ => 1) fit.season (.of_forall fun _ => le_rfl)
  exact ⟨⟨⟨_,_,_,_,_,fit.fits,final,climate,fit.seasonIn _,under,covers,sub,_,unary⟩,
    _,Theme.Patch.ok_button under.valid (hearth.can under fun _ _ => fit.seasonIn _)⟩,
    rfl,rfl,rfl⟩


end


variable [OpenWater] [SprintKit] [PrintedKit]
    (coat : Coat D h)
    {M : Type} [Fintype M]
    {φ : M → Fleck (fun i => (T i).venue) j} {a z : ℚ} {x : Qty} {e : I → ℝ}
    {R : (S.clock.Pigment → ℝ) → ℝ}
    (morn : ∀ k, Morning D U T g (φ k) a)
    (live : XP.Live g a x z) (pos : 0 < z)
    (cont : Continuous R)
include coat

section

include fit sub unary morn live pos cont

lemma exchange (ww : ∀ᶠ i in U.f, 1 ≤ e i)
    {d : Deck U} (under : d.Under f) (covers : d.Covers g)
    {A A' n n'} (t : Tier d g 3 x A n) (t' : Tier d g 3 x A' n') :
    Tendsto (fun i => excess m T φ z R e i (glyph d A i)) U.f (𝓝 0) →
    Tendsto (fun i => excess m T φ z R e i (glyph d A' i)) U.f (𝓝 0) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := P.feast fit sub unary under covers
  exact Stay.excess_switch cont t.load t'.load (P.juice_diff coat morn live pos ww t t')

lemma halls (ww : ∀ᶠ i in U.f, 1 ≤ e i) :
    HallTest U f g x 3 (excess m T φ z R e) := by
  intro _ _ _ under covers p tp _ _ _ _ t t'
  exact P.exchange (fit.reindex ⟨p,tp⟩) sub unary coat (fun k => (morn k).pull tp)
    live pos cont (tp.eventually ww) under covers t t'


variable (ceil : ∀ᶠ i in U.f, Ceiling m.outpost T g φ a z R i)
    {d : Deck U} (under : d.Under f) (covers : d.Covers g)
    {A n} (t : Tier d g 3 x A n)
include ceil under covers t

lemma excess_tendsto (ww : ∀ᶠ i in U.f, 1 ≤ e i) :
    Tendsto (fun i => excess m T φ z R e i (glyph d A i)) U.f (𝓝 0) := by
  have ne : g.Nonempty := Finset.image_nonempty.mp (show g.slots.Nonempty by simp [unary])
  exact Crest.upstairsLaw _ ne (P.excess_fresh (fit.mono sub) morn live pos ww ceil f)
    (P.halls fit sub unary coat morn live pos cont ww) d under covers t

lemma grade (ε : ℝ) (posε : 0 < ε) :
    ∀ᶠ i in U.f, (rk (Finset.univ.sup fun k => waxSeal m T (φ k) i z (glyph d A i))) /
      (T i).unit B.gears (glyph d A i) ≤ R ((T i).sched.pigment (glyph d A i).forget) + ε := by
  have room (i : I) : ∃ e : ℝ, 1 ≤ e ∧
      (rk (Finset.univ.sup fun k => waxSeal m T (φ k) i z (glyph d A i))) /
      (T i).unit B.gears (glyph d A i) - ε/2 < juice m T φ z (fun _ => e) i (glyph d A i) :=
    ((eventually_ge_atTop (1 : ℝ)).and
      (((tendsto_sup_genRed _ _).div_const _).eventually
        (lt_mem_nhds (sub_lt_self _ (half_pos posε))))).exists
  choose e ww wide using room
  have clear := P.excess_tendsto fit sub unary coat morn live pos cont ceil under covers t
    (.of_forall ww)
  filter_upwards [clear.eventually (gt_mem_nhds (half_pos posε))] with i hi
  apply le_trans (sub_lt_iff_lt_add.mp (wide i)).le
  rw [← add_halves ε, ← add_assoc, add_halves ε]
  exact add_le_add (sub_lt_iff_lt_add'.mp (max_lt_iff.mp hi).2).le le_rfl

end

lemma finUp : FinUp D m.outpost l := by
  intro I U y T f g j M _ φ a z R fit sub unary _ morn cont ceil d x A n
      under covers live pos t k wk ε posε
  obtain ⟨v,rfl,rfl,rfl⟩ := P.feast fit sub unary under covers
  have sum := tendsto_finsetSum Finset.univ
    (fun i _ => P.wax_dist (morn i) t live pos _ (wk i))
  rw [Finset.sum_const_zero] at sum
  filter_upwards [
    P.grade fit sub unary coat morn live pos cont ceil under covers t _ (half_pos posε),
    sum.eventually (gt_mem_nhds (half_pos posε))] with i hi si
  rw [← Finset.sum_div] at si
  have u := (v.T i).unit_pos B.gears (glyph v.d A i)
  rw [← div_le_iff₀ u, ← add_halves ε, ← add_assoc]
  apply le_trans _ (add_le_add hi si.le)
  rw [← sub_le_iff_le_add', ← sub_div]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) u.le
  rw [abs_sub_comm]
  exact (abs_rk_sub_le_rdist ..).trans (bouquet_dist ..).2

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH
