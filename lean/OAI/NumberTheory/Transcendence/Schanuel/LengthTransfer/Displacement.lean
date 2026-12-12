module

public import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Submean
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.PermutationSpan
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement

/-!
# Tangent displacement from leakage

Approximate a return and its inverse by matrices. A tail bound controls displacement
along a radius, giving a tangent estimate from the larger of the two leakage bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Presentation CAT Filter PathCalibration
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}

namespace Leakage.RowMaps

variable [ShearLaws]
variable {M V : ThermalReg w} {P : RowMaps E.cold}
  {α : Type*} {U : Ultrafilter α} {o : α → E V}
  {f g : PostMat (M ◇ V)}

lemma EventuallyZeroLeakage.invariant (hf : P.EventuallyZeroLeakage M f U o) (bf : Moderate w f)
    (d : V ⇝ V)
    (h : ∀ᶠ i in w.U, Commute ((idG (A := M) ⨷ d).mat i) (f i))
    {x x' : UL U o}
    (hx : UL.Lim (fun n => run d (x.rep n)) x') :
    P.limitModeLeak M f x' x' = P.limitModeLeak M f x x := by
  apply tendsto_nhds_unique (hf.tendsto hx hx)
  refine (hf.rep x x).congr fun n => ?_
  have a := (P.law.equiv (idG ⨷ d) (idG ⨷ d)
    (E.cold M ⊠ x.rep n) (E.cold M ⊠ x.rep n) bf bf h).symm
  rw [run_par, run_id] at a
  exact a

variable {band : ∀ i, Band (V i)}

omit [ShearLaws] in
lemma eventuallyZeroLeakage_of_safe (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (band i) (f i)) :
    P.EventuallyZeroLeakage M f U o :=
  safe.mono fun _ h => h M f hf bf

variable [E.Buffered]

lemma BandInvariant.perturb {base : E V} (safe : P.BandInvariant band base)
    (tail : P.Tailed tailNorm)
    {s : ℝ} (hs : 0 ≤ s) (h : ExpApprox w f g (-(2 * s)))
    (hf : ∀ᶠ i in w.U, InBand (band i) (f i))
    (hg : ∀ᶠ i in w.U, InBand (band i) (g i))
    (x y : E V) : P.modeLeak M g x y ≤ P.modeLeak M f x y +
      12 * max (tailNorm base x s) (tailNorm base y s) := by
  refine leak_perturb P tail _ _ (E.cold M ⊠ base) hs ?_ ?_
    h.left.moderate h.right.moderate ?_
  · rw [tailNorm_pack_left, tailNorm_comm]; exact le_max_left ..
  · rw [tailNorm_pack_left]; exact le_max_right ..
  · refine safe M _ ((h.symm.error.scale _).mono (by rw [add_neg_cancel])) ?_
    filter_upwards [hf, hg] with i hfi hgi
    exact (hgi.sub hfi).smul _

section

variable [TightFix E]
  (tail : P.Tailed tailNorm) (d : V ⇝ V)
variable
  (mf : ∀ᶠ i in w.U, InBand (band i) ((idG (A := M) ⨷ d).mat i))
  (mg : ∀ᶠ i in w.U, InBand (band i) ((idG (A := M) ⨷ d).back i))
  (bf : ∀ᶠ i in w.U, InBand (band i) (f i))
  (bg : ∀ᶠ i in w.U, InBand (band i) (g i))
include tail mf mg bf bg

lemma BandInvariant.displacement {base : E V} (safe : P.BandInvariant band base)
    {s : ℝ} (hs : 0 ≤ s) (hf : ExpApprox w f (idG (A := M) ⨷ d).mat (-(2 * s)))
    (hg : ExpApprox w g (idG (A := M) ⨷ d).back (-(2 * s))) (x : E V) :
    dist (run d x) x ≤
      3 * max (P.modeLeak M f x x) (P.modeLeak M g x x) + 36 * tailNorm base x s := by
  let z := E.cold M ⊠ x
  let r := max (P.modeLeak M f x x) (P.modeLeak M g x x)
  have h₁ : P.leak z z (idG (A := M) ⨷ d).mat ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hf bf mf x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_left ..) le_rfl)
  have h₂ : P.leak z z (idG (A := M) ⨷ d).back ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hg bg mg x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_right ..) le_rfl)
  change _ ≤ 3 * r + _
  calc
    _ = dist (run (idG (A := M) ⨷ d) z) z := by unfold z; rw [run_par, run_id, dist_pack_left]
    _ ≤ _ := dist_run_le_leak P z (idG (A := M) ⨷ d) hf.right.moderate hg.right.moderate
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans_eq (by ring)

lemma ul_displacement
    (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : ExpClose w f (idG (A := M) ⨷ d).mat) (hg : ExpClose w g (idG (A := M) ⨷ d).back) :
    ∃ s > (0 : ℝ), ∀ (x x' : UL U o), UL.Lim (fun n => run d (x.rep n)) x' →
      dist x' x ≤ 3 * max (P.limitModeLeak M f x x) (P.limitModeLeak M g x x)
        + 36 * tailNorm (UL.base U o) x s := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  let s := -(max r t) / 2
  have hs : 0 < s := half_pos (neg_pos.mpr (max_lt hr ht))
  refine ⟨s, hs, fun x _ hx => ?_⟩
  have hc : max r t ≤ -(2 * s) := le_of_eq (by dsimp only [s]; ring)
  have h₁ := (eventuallyZeroLeakage_of_safe safe hf.left bf).rep x x
  have h₂ := (eventuallyZeroLeakage_of_safe safe hg.left bg).rep x x
  refine le_of_tendsto_of_tendsto (hx.dist x.lim_rep)
    (((h₁.max h₂).const_mul 3).add ((UL.lim_base.tailNorm x.lim_rep s).const_mul 36)) ?_
  filter_upwards [safe] with n hn
  exact hn.displacement tail d mf mg bf bg hs.le (hf.mono ((le_max_left ..).trans hc))
    (hg.mono ((le_max_right ..).trans hc)) _

end

end Leakage.RowMaps

namespace LengthTransfer

open Leakage EllipticReturn

variable {P : Pattern w} {B : Broadcast} {A : StateSpace}
    {X : Type} [Alphabet X]

/-- Scaled maximum of the leakage for the return and its inverse. -/
def delta (T : Transmission E P B A) (pal : RowMaps E.cold)
    (L : ThermalReg w) (f g : PostMat (L ◇ P.block X)) (x : A X) : ℝ :=
  √(Real.log P.k) * max (pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x))
    (pal.limitModeLeak L g (T.stone 1 x) (T.stone 1 x))

variable [CauchyBound] [TightFix E]

lemma eventually_bandInvariant (P : Pattern w) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), pal.BandInvariant (fun i => imageBand (P.rep X ρ i))
      (P.crust E X 1 n) :=
  (Broadcast.eventually_bottom 1).mono fun _ => P.ghz_safe pal X ρ

lemma eventuallyZeroLeakage_delta (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat (L ◇ P.block X))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i)) :
    pal.EventuallyZeroLeakage L f (hyperfilter ℕ) (P.crust E X 1) :=
  RowMaps.eventuallyZeroLeakage_of_safe (eventually_bandInvariant P pal ρ) hf bf

variable [ShearLaws]

private lemma invariant (T : Transmission E P B A) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat (L ◇ P.block X))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (e : Equiv.Perm X) (he : ∀ γ, Commute e (ρ γ)) (x : A X) :
    pal.limitModeLeak L f (T.stone 1 (run e x)) (T.stone 1 (run e x)) =
      pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x) :=
  (eventuallyZeroLeakage_delta pal ρ L f hf bf).invariant hf.moderate (P.embed e)
    (bf.mono fun i => P.modeEmbed_commute L ρ e he i)
    (T.lim_stone_run (T.stone 1 x).lim_rep e)

lemma tangentBound_delta [E.Buffered] [B.Buffered] [A.Buffered]
    (T : Transmission E P B A) [T.Buffered]
    (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f g : PostMat (L ◇ P.block X))
    (hf : ExpClose w f (P.modeEmbed L (ρ M)).mat)
    (hg : ExpClose w g (P.modeEmbed L (ρ M⁻¹)).mat)
    (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (bg : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (g i)) :
    Spinning ρ (delta T pal L f g) := by
  have pos := Real.sqrt_pos.mpr P.log_pos
  have toll : SubmeanCost (A.anchor X 1) (delta T pal L f g) :=
    ((submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L f hf.left bf)).sup
      (submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L g hg.left bg))).pull pos
      (T.stone_anchor X 1) (T.dist_stone 1) (T.wMap_stone 1)
  have mg := P.modeEmbed_image L ρ M⁻¹
  rw [map_inv] at hg mg
  obtain ⟨s, hs, hd⟩ := RowMaps.ul_displacement tail (P.embed (ρ M))
    (.of_forall (P.modeEmbed_image L ρ M)) (.of_forall mg) bf bg (eventually_bandInvariant P pal ρ) hf hg
  apply toll.tangentBound _ (mul_pos hs pos)
  · intro x
    rw [← T.dist_stone 1, delta, ← T.tailNorm_stone 1, T.stone_anchor]
    have h := hd _ _ (T.lim_stone_run (T.stone 1 x).lim_rep (ρ M))
    exact (mul_le_mul_of_nonneg_right h pos.le).trans_eq (by ring)
  · intro e he x
    rw [delta, delta, invariant T pal ρ L f hf.left bf e he,
      invariant T pal ρ L g hg.left bg e he]

end LengthTransfer
end OAI.NumberTheory.Transcendence.Schanuel
