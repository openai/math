module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import Mathlib.Topology.Algebra.Order.Field

/-!
# Preservation and eventual identities in lenses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}

namespace Heart.Clasp

variable {G : Ac.{0}} {H : I → Heart} {E : AF G (step U H).C}
variable {X Y : G} {X' Y' : ∀ i, (H i).C}
variable {x : Clasp E X X'} {y : Clasp E Y Y'}

theorem map_congr (x : Clasp E X X') (y : Clasp E Y Y')
    {f g : ∀ i, Mor (X' i) (Y' i)}
    (h : ∀ᶠ i in U.f, f i = g i) : x.map y f = x.map y g :=
  ULPlan.map_congr_ae _ _ _ h

variable [Abel G] [Measured G] {r : ℝ}

theorem tendsto_len (x : Clasp E X X') (hE : E.Scales r) :
    Tendsto (fun i => len _ (X' i)) U.f (𝓝 (r * len G X)) := by
  rw [← hE.len_mul, (len _).iso x.iso]
  exact U.ranked_transfers _ x.obj

theorem Sail.tendsto_rk (hE : E.Scales r)
    {f : Mor X Y} {p g} (hf : x.Sail y f p g) :
    Tendsto (fun i => (len _).rk (g i)) U.f (𝓝 (r * (len G).rk f)) := by
  have e : (len _).rk (x.map y g) = r * (len G).rk f := by
    rw [← hf.eq, Length.rk_epic_seq _ hf.isIso.epic, lift, Length.rk_epic_seq,
      Length.rk_seq_monic, hE.rk_mul]
    · exact y.iso.hom_isIso.monic
    · exact x.iso.inv_isIso.epic
  rw [← e]
  exact (U.ranked_transfers _).rk x.obj y.obj g

theorem tendsto_rk_of_isIso (x : Clasp E X X') (hE : E.Scales r)
    {p} (hp : (x.map x p).IsIso) :
    Tendsto (fun i => (len _).rk (p i)) U.f (𝓝 (r * len G X)) := by
  rw [← hE.len_mul]
  have h : (len _).rk (x.map x p) = len _ (E X) := by
    rw [Length.rk_monic _ hp.monic]
    exact ((len _).iso x.iso).symm
  rw [← h]
  exact (U.ranked_transfers _).rk x.obj x.obj p

end Heart.Clasp

namespace Lens

variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N}
variable (L : Lens e U e') (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')

open Bench.Eye

theorem tendsto_scale :
    Tendsto (fun i => (e' i).scale) U.f (𝓝 (L.r * e.scale)) := by
  simpa only [len_eval, Bench.rank_unit, mul_one] using
    (L.clasp L.unit).tendsto_len L.scales

include x in
theorem tendsto_rank :
    Tendsto (fun i => (B' i).rank (X' i)) U.f (𝓝 (B.rank X)) := by
  have h := ((L.clasp x).tendsto_len L.scales).div L.tendsto_scale
    (mul_pos L.r_pos e.scale_pos).ne'
  rw [len_eval, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos L.r_pos e.scale_pos).ne'] at h
  apply h.congr
  intro i
  rw [Pi.div_apply, len_eval, mul_div_cancel_left₀ _ (e' i).scale_pos.ne']

variable {L x y}
variable {f : B.Arr X Y} {p : ∀ i, (B' i).Arr (X' i) (X' i)}
variable {g : ∀ i, (B' i).Arr (X' i) (Y' i)}

theorem Sail.tendsto_cost (hf : L.Sail x y f p g) :
    Tendsto (fun i => (e' i).cost (g i)) U.f (𝓝 (e.cost f)) := by
  have h := (hf.clasp.tendsto_rk L.scales).div L.tendsto_scale
    (mul_pos L.r_pos e.scale_pos).ne'
  rw [mul_div_mul_left _ _ L.r_pos.ne'] at h
  exact h

theorem Sail.tendsto_den (hf : L.Sail x y f p g) :
    Tendsto (fun i => (e' i).cost (p i)) U.f (𝓝 (B.rank X)) := by
  have h := ((L.clasp x).tendsto_rk_of_isIso L.scales hf.clasp.isIso).div L.tendsto_scale
    (mul_pos L.r_pos e.scale_pos).ne'
  rw [len_eval, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos L.r_pos e.scale_pos).ne'] at h
  exact h

theorem Rel.tendsto_cost (hf : L.Rel x y f g) :
    Tendsto (fun i => (e' i).cost (g i)) U.f (𝓝 (e.cost f)) := hf.sail.tendsto_cost

theorem Rel.congr (hf : L.Rel x y f g) {g'}
    (h : ∀ᶠ i in U.f, g i = g' i) : L.Rel x y f g' := by
  rw [rel_iff, Heart.Clasp.Rel]
  exact (Heart.Clasp.map_congr _ _ (h.mono fun _ hi => congrArg _ hi.symm)).trans hf.clasp

theorem Pas.congr {f : Mor X Y} {g : ∀ i, Mor (X' i) (Y' i)}
    (hf : L.Pas x y f g) {g'}
    (h : ∀ᶠ i in U.f, g i = g' i) : L.Pas x y f g' :=
  hf.rel.congr (h.mono fun _ hi => congrArg _ hi)

theorem Sail.congr (hf : L.Sail x y f p g) {p' g'}
    (hp : ∀ᶠ i in U.f, p i = p' i) (hg : ∀ᶠ i in U.f, g i = g' i) :
    L.Sail x y f p' g' := by
  have ep : (L.clasp x).map (L.clasp x) (fun i => (e' i).map (p i)) =
      (L.clasp x).map (L.clasp x) (fun i => (e' i).map (p' i)) :=
    Heart.Clasp.map_congr _ _ (hp.mono fun _ hi => congrArg _ hi)
  rw [sail_iff]
  refine ⟨ep ▸ hf.clasp.isIso, ?_⟩
  rw [← ep, hf.clasp.eq]
  exact Heart.Clasp.map_congr _ _ (hg.mono fun _ hi => congrArg _ hi)

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
