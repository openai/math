module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Tate
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp

/-! # Normalization of étale transport on Gm -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Cell Arith.Local

class MumfordTate.EtTate : Prop where
  action {k : Type} [Field k] {s t : k →+* ℂ} (p : ℕ) [Fact p.Prime]
      (hs : LandsIn s qbar) (ht : LandsIn t qbar)
      {σ : GQ} (h : ∀ x, σ (hs.lift x) = ht.lift x) :
    (single (Gm k)).etTrans p σ (Gm.hbBasis (Sp.pt s) ℚ) (Gm.hbBasis (Sp.pt t) ℚ) () () =
      ((cycQ p σ).val : ℚ_[p])⁻¹

namespace MumfordTate

variable [EtTate] {k : Type} [Field k] {s t : k →+* ℂ} (p : Nat.Primes)

lemma etTransC_Gm (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ x, σ (hs.lift x) = ht.lift x) :
    (single (Gm k)).etTransC p σ (Gm.hbBasis (Sp.pt s) ℚ) (Gm.hbBasis (Sp.pt t) ℚ) () () =
      (stdEmb p (cycQ p σ).val)⁻¹ := by
  rw [← map_inv₀, ← EtTate.action p hs ht h]
  rfl

variable [ArtinKit] [Frames.Existence] [EmptyNatural]

theorem chi_etGauge (hs : LandsIn s qbar) {σ : GQ} (h : ∀ x, σ (hs.lift x) = hs.lift x) :
    (etGauge s p σ).chi = (stdEmb p (cycQ p σ).val)⁻¹ := by
  rw [← etTransC_Gm p hs hs h, ← etGauge_gl p hs h]
  rfl

theorem chi_etGauge_rat (s : ℚ →+* ℂ) (σ : GQ) :
    (etGauge s p σ).chi = (stdEmb p (cycQ p σ).val)⁻¹ :=
  chi_etGauge p .rat (fun x => DFunLike.congr_fun (Subsingleton.elim
    (σ.toRingHom.comp (LandsIn.rat (s := s)).lift) (LandsIn.rat (s := s)).lift) x)

end MumfordTate
end OAI.NumberTheory.Transcendence
