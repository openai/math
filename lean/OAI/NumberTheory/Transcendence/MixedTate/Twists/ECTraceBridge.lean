module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.ECTrace
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Eventually
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrCell
public import OAI.NumberTheory.Transcendence.Deep.Weil.CurveTracePP
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Trace bridge

For a geometrically connected smooth projective curve with good model,
`trace_cr_curve` computes the trace of crystalline Frobenius on realized H¹
via the local trace theorem. Thus one obtains the ℓ-adic trace outside
finitely many primes by trace agreement. This suffices for the comparison
needed here.
-/

public section

open AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence

open Deep Weil Crys Cell Groups MumfordTate Arith.Local IsLocalRing Geo

variable {n : Type} [DecidableEq n] [Fintype n]

lemma Groups.RSys.TraceAgreement.eventually_trace
    {K : IntermediateField ℚ ℂ} {X : Sys K n} {φ : Phi} (h : X.TraceAgreement φ)
    (ℓ : Nat.Primes) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (i : qbar →+* PadicAlgCl p) (σ : GK K),
      IsGeoFrobK K i σ → (X.rho ℓ σ).val.trace = (X.cr φ p i).val.trace := by
  filter_upwards [h 1 X.isHom_id, eventually_cofinite_ne ℓ] with p hp hℓ i σ hσ
  obtain ⟨f,hf,h⟩ := hp i
  have he := h ℓ hℓ.symm σ hσ
  rw [X.dR_one, mul_one] at hf
  rw [mul_one] at he
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hf, he]

variable [AdicSpec] [LogFam.EvalFacts] [DRComparison] [CTraceCurve] [ArtinKit]
  {pp : PP} [pp.Basic] {o : Op}

namespace Cell.Frames

lemma trace_cr_curve {X : SchFT ℚ} {s : ℚ →+* ℂ} (r : (single X).Frames s 1 n)
    (abs : pp.Absolute o) (m : o.Multiplicative)
    {p : Nat.Primes} (hp : 2 < p.val) (i : qbar →+* Qpbar p)
    {M : SchFT ℤ_[p]} [Smooth M.π] [IsProjective M.π] [GeometricallyConnected M.π] (hd : Dim M 1)
    {Y : SchFT ℚ_[p]}
    (c : SFT.Cart (Sp.map (algebraMap ℚ ℚ_[p])) Y X)
    (a : SFT.Cart (Sp.map (algebraMap ℤ_[p] ℚ_[p])) Y M) :
    ((r.sys pp ⊥).cr pPhi p i).val.trace =
      p.val + 1 - Nat.card (M.pt (Sp.pt (residue ℤ_[p]))) := by
  have hc := Along.isCart_singleCart c
  have ha := (Along.isCart_singleCart a).rcomp
    (mapSingleIso (Vertex.diag M) Vertex.point).inv
  have hu : (stdEmb p).comp (algebraMap ℚ ℚ_[p]) = s := Subsingleton.elim ..
  obtain ⟨φ⟩ := abs.rational (Vertex.good M) ha 1
  rw [(r.cr_rationalPhi p i hc (Subsingleton.elim ..) φ _ (along_d hc hu r)).2,
      ← AddMonoidHom.map_trace, ← LinearMap.trace_eq_matrix_trace, φ.curve m hp hd ha,
      map_sub, map_add, map_natCast, map_one, map_natCast]

end Cell.Frames

namespace MixedTate.Twists

open Modularity

lemma trace_rho (E : EC ℚ)
    (r : (single E.scheme).Frames (algebraMap ℚ ℂ) 1 n)
    (abs : pp.Absolute o) (m : o.Multiplicative)
    (ag : (r.sys pp ⊥).TraceAgreement pPhi)
    (geom : ∀ (p : Nat.Primes) (M : EC ℤ_[p]), GeometricallyConnected M.scheme.π ∧ Dim M.scheme 1)
    (pp' : PP) (ℓ : Nat.Primes) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥),
      IsGeoFrobK ⊥ i σ → ((r.sys pp' ⊥).rho ℓ σ).val.trace = (E.a p : ℂ) := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop 2),
      ag.eventually_trace ℓ, E.eventually_gives] with p hp ha ⟨M,hM⟩ i σ hσ
  obtain ⟨_,hd⟩ := geom p M
  have hc : Nonempty (SFT.Cart (Sp.map (algebraMap ℚ ℚ_[p]))
      (M.map (algebraMap ℤ_[p] ℚ_[p])).scheme E.scheme) := by
    rw [hM]
    exact ⟨⟨_, E.pullback _⟩⟩
  obtain ⟨c⟩ := hc
  rw [Frames.sys_rho, ← r.sys_rho pp ⊥, ha i σ hσ,
      r.trace_cr_curve abs m hp i hd c ⟨_, M.pullback _⟩, hM.a_eq, EC.modelTrace,
      Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_natCast,
      Nat.card_congr (M.points _)]

end MixedTate.Twists

end OAI.NumberTheory.Transcendence
