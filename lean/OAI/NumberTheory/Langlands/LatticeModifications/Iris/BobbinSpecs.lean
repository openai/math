module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# Bobbin thickness and gross weights
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Pillar Supply Filter Epic.Crate
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {U : UFrame I}
  {W : ℝ} {X : Cord (Iris.desk U h W)} {A : I → Tokens}
variable {book : Books h.gears} {S T : Type*}
variable {w : Bobbin X A} {z : Booklet h book S} {e : U.Epoch}

lemma via_epoch {Z : Type*} [TopologicalSpace Z] {x y : I → Z} {r : Z}
    (hx : ∀ᶠ t in U.f, Tendsto x (e.inn t).f (𝓝 (y t))) (hy : Tendsto y U.f (𝓝 r)) :
    Tendsto x U.f (𝓝 r) := by
  intro s hs
  refine e.eventually_iff.mpr ?_
  filter_upwards [hx, hy.eventually (eventually_eventually_nhds.mpr hs)] with t ht k
  exact ht k

private lemma sync_le {J : Type*} {α : J → Type*} [∀ j, LE (α j)]
    {i j : J} {P Q : α i} {P' Q' : α j}
    (hp : Sync α P P') (hq : Sync α Q Q') (pq : P' ≤ Q') : P ≤ Q := by
  cases hp
  rwa [hq.eq]

lemma line_le_panel (u : z.Uses e W A) {a : S → ℝ} {c : ℝ} (k : ∀ s, a s ≤ c) :
    ∀ᶠ i in U.f, h.line (c/W) (fun i => M.V i (A i)) i ≤ (z.panel e a).on A i := by
  refine e.eventually_iff.mpr ?_
  filter_upwards [u.read, u.amount c, e.fixed] with t d v f
  have s : ∀ᶠ i in (e.inn t).f, Sync (h i).c.Cut ((z.panel e a).on A i)
      ((z.reg e A t).sticker (holders h) a i) :=
    z.pin_sync d f (.of_forall fun _ => rfl)
  filter_upwards [d.page,v,s] with i p' v' s'
  rw [Holders.line, v']
  exact sync_le (α := (h i).c.Cut)
    (Sync.value (α := (h i).c.Cut) (fun _ => Depths.D _ _) p') s'
    ((z.reg e A t).sticker_thick _ k i)

lemma scale_agrees (u : z.Uses e W A) :
    ∀ᶠ t in U.f, ∀ᶠ i in (e.inn t).f,
      (desk U h W).scale i = ((z.reg e A t).crate.stall i).width := by
  filter_upwards [u.width] with t k
  filter_upwards [k] with i hi
  exact (div_eq_iff u.pos.ne').mpr hi.symm

namespace Bobbin.Mounted
variable (j : w.Mounted z e)
include j

lemma slice_le_pay (φ : S → T) {f : T → ℝ} {c : ℝ} (k : ∀ s, f (φ s) ≤ c) :
    ∀ᶠ i in U.f, X.slice c i ≤ (w.arm z e φ).pay f i := by
  filter_upwards [line_le_panel j.use (a := f ∘ φ) k, j.iso.unwind_slice c] with i hi q
  exact Mor.push_le_iff.mp (q.le.trans hi)

lemma thick {Z : Type} (φ : S → Z) : (w.arm z e φ).Thick := by
  intro f hf
  obtain ⟨c,hc,k⟩ := (hf.smallFee_comp φ).bound
  exact ⟨c,hc,j.slice_le_pay φ k⟩

lemma unit :
    ∀ᶠ t in U.f, ∀ᶠ i in (e.inn t).f,
      X.unit i = ((z.reg e A t).crate.stall i).unit := by
  filter_upwards [e.eventually_iff.mp j.coin, scale_agrees j.use, j.use.coin] with t c v k
  filter_upwards [c,v,k] with i ci vi ki
  rw [vi] at ci
  exact mul_left_cancel₀ ((z.reg e A t).crate.stall i).width_pos.ne' (ci.trans ki)

lemma weighs {g : I → ℝ} {r : ℝ}
    (f : ∀ᶠ t in U.f, (z.reg e A t).Fiscal (g t))
    (l : Tendsto g U.f (𝓝 r)) :
    X.Weighs r := by
  refine ⟨j.pos, via_epoch (e := e) ?_ l⟩
  filter_upwards [f, j.use.read, j.use.deep 1 zero_le_one, j.unit,
    e.eventually_iff.mp j.iso] with t ft d k u b
  refine (ft.rank_limit zero_lt_one k).congr' ?_
  filter_upwards [d.page,u,b] with i p' ui bi
  rw [ui]
  exact congrArg (· / _) (((h i).c.isRank.iso bi.iso).trans (congrArg _ p')).symm

end Bobbin.Mounted
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
