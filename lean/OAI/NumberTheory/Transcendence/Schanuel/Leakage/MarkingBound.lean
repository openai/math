module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Markings
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.ModeLimit
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Ultralimit

/-!
# Leakage between marked endpoints

An estimate at the target of a transmission bounds leakage between
representatives in its source system. The thresholds satisfy the hypotheses
of `CauchyBound`. For the order of the parameters, see
`Leakage.exists_errorBudget` in `Leakage.ErrorBounds`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation CAT Circuit Curves Filter Equiv
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
variable {B : Broadcast} {A : StateSpace} {X : Type} [Alphabet X]
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {F : Cover L}

namespace MarkedPair

variable {x y : A X} {B₀ τ ω : ℝ}

private lemma liftSuccess {b : Bool} {m : Mask (P.block X)} (T : Transmission E P B A) (r : ℝ)
    (hs : test P x y B₀ τ ω b m) :
    m.LiftSuccess (T.stone r x) (if b then T.stone r y else T.stone r x) B₀ τ ω := by
  obtain ⟨e, he, hω, f, center, bounded, boundary⟩ := hs
  rw [← apply_ite]
  have wmap := T.wMap_stone (X := X) r
  have step (u v : A X) (t : ℝ) (h : dist u v ≤ t * √(Real.log P.k)) :
      dist (T.stone r u) (T.stone r v) ≤ t :=
    (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr P.log_pos)).mp ((T.dist_stone ..).trans_le h)
  refine ⟨fun z => T.stone r (run (e z) x), ⟨hω, ⟨_, wmap.continuous.comp f.continuous⟩,
    ?_, fun z => step _ _ _ (bounded z), fun z hz => step _ _ _ (boundary z hz)⟩, ?_⟩
  · rw [← wmap.map f _ (fun _ => rfl)]
    exact step _ _ _ center
  · intro z hz
    rw [he z hz]
    exact T.lim_stone_run (UL.lim_rep _) _

variable {H : ℝ} {a b : ℂ} {p q : EndpointFamily F (P.block X)}

theorem bound [CauchyBound] [TightFix E] [HasHol E] [E.Buffered] [B.Buffered] [A.Buffered]
    (wf : MarkedPair P H a b p q x y (B₀/2) (τ/2) ω) (diskCalibration : DiskCalibration) (hF : 0 < F.deg)
    (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
    {η t s ζ : ℝ} (fee : ErrorBudget η t s B₀ ζ τ ω)
    {r : ℝ}
    (short : tailNorm x (A.anchor X r) (t * √(Real.log P.k)) ≤ η/2 * √(Real.log P.k))
    (deep : tailNorm x (A.anchor X r) (s * √(Real.log P.k)) ≤ ζ/2 * √(Real.log P.k))
    {xx yy : ℕ → E (P.block X)} (hx : UL.Lim xx (T.stone r x)) (hy : UL.Lim yy (T.stone r y)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ {D : ι → ℕ} [∀ i, NeZero (D i)], Tuned w D η H →
      ∀ {p' q' : EndpointFamily F (P.block X)}, Drift H a p p' → Drift H b q q' →
        pal.modeLeak (mode w D) (fun i => Meromorphic.exactTransport (p' i) (q' i) (D i)) (xx n) (yy n) ≤
          10^6 * η := by
  obtain ⟨menu, ok, ports⟩ := diskCalibration.deck hF wf.toPorts
  rw [← T.tailNorm_stone r, mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr P.log_pos),
    T.stone_anchor] at short deep
  filter_upwards [pal.eventually_estimate tail fee short deep
    (fun u m hm => liftSuccess T r (ok u m hm)) UL.lim_base hx hy, Broadcast.eventually_bottom r]
    with n h hn D _ tune p' q' hp hq
  obtain ⟨blue⟩ := ports D _ η p' q' wf.bandOK tune.1 (tune.2.2.mono fun _ hi => hi.2) hp hq
  exact h blue tune (P.ghz_safe_liftPerm pal X hn)

end MarkedPair

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
