module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Fleck.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Ahead

/-! # Precision criterion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat Matrix Hasse

variable {p n : ℕ} [Fact p.Prime] {A B : Type}
  [CommRing A] [ZeroCast A p] [PerfectRing A p]
  [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {g h : MatUnit n (Ghost p A)} {L M : Lat p n A}

/-- A left multiplier preserving residual data throughout the D steps. -/
def Blur (g : MatUnit n (Ghost p A)) (L : Lat p n A) (D : ℕ) (h : MatUnit n (Ghost p A)) : Prop :=
  ∀ i ≤ D, Fleck (reach g L i) h

namespace Blur
variable {D : ℕ} (s : Blur g L D h)
include s

lemma here : Fleck L h := by simpa [reach_zero] using s 0 (Nat.zero_le D)

/-- Interpolating left multiplier. -/
def wipe (s : Blur g L D h) (t : A) := s.here.fade t

lemma blur (t) : Blur g L D (s.wipe t) := fun _ hi => s.here.faded (s _ hi) t

lemma ahead_eq : ahead (h*g) L = ahead g L := by
  symm
  rw [ahead_iff, reach_one, Lat.gauge_mul, ← reach_one, reach_ahead]
  exact s.here.fix

private lemma spun (i) (hi : i ≤ D) :
    Fleck (reach g L i) (spin (h*g) i * (spin g i)⁻¹) := by
  induction i with
  | zero => simpa [spin] using Fleck.one (reach g L 0)
  | succ i ih =>
    rw [spin, spin, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc _ _ g⁻¹,
        ← map_inv, ← map_mul, ← mul_assoc g]
    apply (s (i+1) hi).mul
    rw [reach_succ, reach_one]
    exact ((ih (by omega)).map _).conj g

lemma arrow : (pair g L D).Arrow (pair (h*g) L D) 1 := by
  have soft := s.spun D le_rfl
  have e : (pair (h*g) L D).N = reach g L D := by
    have eq := soft.fix
    rw [reach_def, ← Lat.gauge_mul, inv_mul_cancel_right] at eq
    exact eq
  refine ⟨Lat.gauge_one L, by rw [Lat.gauge_one, e];rfl, ?_⟩
  intro v hv
  rw [e, Pair.backGauge, map_one, map_one, mul_one,
      ← neg_sub]
  exact Submodule.neg_mem _ (soft v hv)

end Blur

private lemma loss {r : ℕ} (e : Within r L M)
    (fine : ∀ v ∈ L.sub, MatUnit.aut h v - v ∈ (shrinkBy (1+r+r) L).sub) :
    Fleck M h := by
  intro v hv
  have eq := fine _ ((Lat.shrink_le ..).mp e.backward v hv)
  have shift : MatUnit.aut h (Lat.scale r v) - Lat.scale r v =
      Lat.scale r (MatUnit.aut h v - v) := by
    rw [_root_.map_sub, Lat.scale_apply, map_smul, Lat.scale_apply]
  rw [shift, add_comm _ (r:ℤ), shrinkBy_add, shrinkBy_add, Lat.mem_shrink,
      Lat.scale_neg, LinearEquiv.symm_apply_apply] at eq
  exact shrinkBy_mono _ e.forward eq

/-- High congruence relative to L suffices for residual preservation. -/
lemma blur_of_fine {u D : ℕ} (e : Within u L (ahead g L))
    (fine : ∀ v ∈ L.sub, MatUnit.aut h v - v ∈ (shrinkBy ↑(2*(D*u)+1) L).sub) :
    Blur g L D h := by
  intro i hi
  apply loss ((reach_bound e i).mono (Nat.mul_le_mul_right u hi))
  rw [show (1:ℤ)+(D*u:ℕ)+(D*u:ℕ) = ↑(2*(D*u)+1:ℕ) by omega]
  exact fine

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
