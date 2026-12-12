module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Attached
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgCompat
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Weighted attachment

Newform packets with nonnegative twists and a good residual system.
Comparing weight-two attachment (`DelTwo`), the local compatibility
here is weaker: spherical-unramified, the Artin formulas, and coincidence
of inertial traces in the supercuspidal case; no assertion on monodromy
in the special case.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Arith Arith.Local GLq Filter

/-- Weighted local compatibility and attachment theorem. -/
class Weighted : Prop where
  exists_attached {p : Primes} {ρ : Res p} {e : Entry} :
    ρ.Good → e.Residual ρ → ∃ r, e.Attached ρ r
  compat {p q : Primes} {ρ : Res p} {e : Entry} {r} :
    ρ.Good → e.Attached ρ r → q ≠ p → Compat (e.loc q) ((r.loc q).map (oToC p))
  super_congr {p q : Primes} {ρ ρ' : Res p} {e e' : Entry} {r r'} :
    ρ.Good → e.Attached ρ r →
    ρ'.Good → e'.Attached ρ' r' →
    q ≠ p → Super (e.loc q) →
    ∀ {χ}, iner q χ = 1 → (e'.loc q).IsEquiv (GLq.twist (e.loc q) χ) →
    ∀ g ∈ inertia q, (r.loc q).tr g = (r'.loc q).tr g

variable {p q : Primes} {ρ : Res p} {e : Entry} {r : GR GQ (OBar p)}

lemma Entry.Residual.exists_attached [Weighted] (he : e.Residual ρ) (hρ : ρ.Good) :
    ∃ r, e.Attached ρ r := Weighted.exists_attached hρ he

lemma Res.Good.det_frob (hρ : ρ.Good) (hne : q ≠ p) :
    (ρ.det (FrobQ q)).val = q := by
  rw [hρ.det_cyc]
  change PadicInt.toZMod (cycQ p (FrobQ q)).val = _
  rw [cycQ_FrobQ hne, map_natCast]

namespace Entry.Attached

lemma compat [Weighted] (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p) :
    Compat (e.loc q) ((r.loc q).map (oToC p)) :=
  Weighted.compat hρ hr hne

lemma red_det (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p) :
    Red p (oToC p (r.det (FrobQ q)).val) q := by
  rw [Red.oToC_iff, ← hρ.det_frob hne]
  simpa [GR.reduceBar, Res.toBar] using congrArg (fun u => (u.det (FrobQ q)).val) hr.reduce

lemma red_tr (hr : e.Attached ρ r) (g : GQ) :
    Red p (oToC p (r.tr g)) (ρ.tr g) := by
  rw [Red.oToC_iff]
  simpa [GR.reduceBar, Res.toBar] using congrArg (fun u => u.tr g) hr.reduce

lemma from_of_good (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p) (hq : e.Good q) :
    e.From q ρ := by
  refine ⟨?_, ?_⟩
  · rw [← hr.trace_frob hne hq]
    exact hr.red_tr _
  · have h : (q : ZMod p) ≠ 0 := hρ.det_frob hne ▸ Units.ne_zero _
    have h' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
    have hs := (hr.red_det hρ hne).div (Red.natCast p q) h
    rwa [div_self h, oToC_apply, hr.det_frob hne hq, mul_div_cancel_left₀ _ h'] at hs

lemma residual (hr : e.Attached ρ r) (hρ : ρ.Good) : e.Residual ρ := by
  filter_upwards [e.f.good_cofinite, (Set.finite_singleton p).compl_mem_cofinite]
    with q hq hn using hr.from_of_good hρ hn hq

variable [FrobeniusDensity] {ρ' : Res p} {r' : GR GQ (OBar p)}

lemma tr_unique (hr : e.Attached ρ r) (hr' : e.Attached ρ' r') (g : GQ) :
    r.tr g = r'.tr g := by
  have good := e.f.good_cofinite.and (show ∀ᶠ q in cofinite, q ≠ p from
    (Set.finite_singleton p).compl_mem_cofinite)
  refine closure_minimal ?_
    (isClosed_eq (GR.continuous_tr hr.continuous) (GR.continuous_tr hr'.continuous))
    (dense_FrobQ _ good g)
  rintro _ ⟨q, h, ⟨hq, hn⟩, rfl⟩
  rw [Set.mem_ofPred_eq, GR.tr_conj, GR.tr_conj]
  exact oToC_injective p ((hr.trace_frob hn hq).trans (hr'.trace_frob hn hq).symm)

lemma det_unique (hr : e.Attached ρ r) (hr' : e.Attached ρ' r') (g : GQ) :
    r.det g = r'.det g := by
  have good := e.f.good_cofinite.and (show ∀ᶠ q in cofinite, q ≠ p from
    (Set.finite_singleton p).compl_mem_cofinite)
  refine closure_minimal ?_
    (isClosed_eq (GR.continuous_det hr.continuous) (GR.continuous_det hr'.continuous))
    (dense_FrobQ _ good g)
  rintro _ ⟨q, h, ⟨hq, hn⟩, rfl⟩
  rw [Set.mem_ofPred_eq, GR.det_conj, GR.det_conj]
  exact Units.ext (oToC_injective p ((hr.det_frob hn hq).trans (hr'.det_frob hn hq).symm))


end Entry.Attached
end OAI.NumberTheory.Transcendence.Modularity
