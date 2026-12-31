module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedReel
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainProper
import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Matching spots

Full frames chosen. Sheet labels over their image are exactly the Haar
cosets for which the translated marked point is that full point's marked
chain.
-/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg

open Langlands
open Langlands.AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
  {σ : Equiv.Perm E} {w : List (Step n E)} {t l : ℕ}

variable {p k n E} in
structure Spots (x : pt k ⟶ marked p k σ w) (t l : ℕ)
    (d : uBranch p k σ w ⊤ ⊤ (baseAlg k)) : Prop where
  match_iff (i : J p k n σ) :
    (marked.translate i w).app (x.app default) = (result ..).app d ↔
    (result ..).app (shed t l (reel d i)) = x.app default ∧
      (atlas ..).app (shed t l (reel d i)) = (atlas ..).app (shed t l d)
  coset {i : J p k n σ}
      (hx : (marked.translate i w).app (x.app default) = (result ..).app d)
      (j : J p k n σ) :
    shed t l (reel d i) = shed t l (reel d j) ↔ i⁻¹ * j ∈ J.congruence p k n σ t
  all (y : uBranch p k σ w t l (baseAlg k))
      (hx : (result ..).app y = x.app default)
      (e : (atlas ..).app y = (atlas ..).app (shed t l d)) :
    ∃ i : J p k n σ, shed t l (reel d i) = y

def Spotted : Prop :=
  ∀ {σ : Equiv.Perm E} {w : List (Step n E)} {x : pt k ⟶ marked p k σ w} {a t l : ℕ},
    MarkRange w a t l → marked.MapsBounded x a → ∀ d, Spots x t l d


variable {p k n E}

private lemma matched
    (x : pt k ⟶ marked p k σ w) (d : uBranch p k σ w ⊤ ⊤ (baseAlg k))
    (i : J p k n σ) :
    (marked.translate i w).app (x.app default) = (result ..).app d ↔
      (result ..).app (reel d i) = x.app default := by
  change _ ↔ (marked.translate i⁻¹ w).app ((result ..).app d) = x.app default
  constructor
  · intro h
    rw [← h, ← Space.comp_app, ← marked.translate_mul, inv_mul_cancel, marked.translate_one]
    rfl
  · intro h
    rw [← h, ← Space.comp_app, ← marked.translate_mul, mul_inv_cancel, marked.translate_one]
    rfl

lemma spotted [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E] :
    Spotted p k n E := by
  intro σ w x a t l r hx d
  constructor
  · intro i
    rw [matched]
    exact ⟨fun h => ⟨h,rfl⟩, fun h => h.1⟩
  · intro i h j
    refine reel_congr₂ d r i j ?_
    rw [(matched ..).mp h]
    exact hx _
  · intro y hy e
    -- As in Reel (private reel_project)
    let v : over t l x (baseAlg k) := ⟨(y, default), hy⟩
    obtain ⟨z,hz,h⟩ := (MarkerAPI.atlas_cart hx r le_top).exists_app
      ((atlas ..).app d) v e.symm
    obtain ⟨q,hq⟩ := PointMarkerAPI.lift_full (K := k) (r.increase le_top) z.val.1
      (by rw [z.property]; exact hx _)
    obtain ⟨i,rfl⟩ := reel_range d q (by
      change (atlas ..).app z.val.1 = _ at hz
      rw [← hz, ← hq, ← Space.comp_app, lower_atlas,
        returnLeg.lower_refl, Category.comp_id])
    refine ⟨i, ?_⟩
    change _ = v.val.1
    rw [← h]
    change _ = (lower ..).app z.val.1
    rw [← hq, ← Space.comp_app, lower_lower]

open isoJet in
/-- The sheet matching i (x' maps to x by inverse i). -/
lemma sheet {t' : ℕ} {i : J p k n σ} {x x' : pt k ⟶ marked p k σ w}
    (d : uBranch p k σ w ⊤ ⊤ (baseAlg k))
    (e : x ≫ marked.translate i w = x')
    (h : (result ..).app d = x'.app default) (s : i.Stamp t' t) :
    ((stampOver (l := (l : ℕ∞)) s e).app ⟨(shed t' l d, default),h⟩).val.1
      = shed t l (reel d i) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change castAfter (stampJet i t _) ((key ..).app (shed t' l d))
    (stampCan s (shed t' l d)) = (key ..).app (shed t l (reel d i))
  simp only [stampJet, shed_key,castAfter_ofGauge,reel_marker,mul_inv_rev,map_inv,inv_inv]

lemma closed [Grass.API] (x : pt k ⟶ marked p k σ w) : ClosedImm x := by
  let g := marked.forget p k σ w ≫ chain.src ..
  have s : Separated g := (Separated.of_mono _).comp (chain.src_separated ..)
  let T := latSpace.tube g (toPt _ ≫ x ≫ g) 0
  have near {A : CommAlgCat.{0} k} (z : marked p k σ w A) :
      Commens (g.app z) (latSpace.std p n E _) :=
    (chain.near z.val).commens.trans (marked.isMarked z).finite
  have c : ClosedImm T.ι := latSpace.tube_closed _ fun z => (near z).trans (near _).symm
  have e : T.ι ≫ g = toPt _ ≫ x ≫ g := hom_ext fun _ z => Within.zero.mp z.property
  have ct : Separated (T.ι ≫ g) := (Separated.of_mono _).comp s
  rw [e] at ct
  let i := T.lift x (fun _ => Within.refl ..)
  have ci : ClosedImm i := .of_comp (show ClosedImm (𝟙 (pt k)) from .of_isIso _)
    (Separated.of_comp ct)
  exact ci.comp c

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
