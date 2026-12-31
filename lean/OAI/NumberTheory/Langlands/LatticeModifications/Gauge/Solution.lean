module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetLang
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.Finite

/-! Lifting Lang solutions. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] {n : ℕ} {E : Type}
    (σ : Equiv.Perm E) {t : ℕ∞}

namespace Gauge

abbrev jf := shiftMap (n := n) σ (JetRing.map (p := p) (l := t) (pfrob R p))
abbrev wf := shiftMap (n := n) σ (WittVector.map (p := p) (pfrob R p))

lemma trunc_wf (b : Gauge n E (WittVector p R)) :
    trunc t (wf σ b) = jf σ (trunc t b) := by
  funext e; apply Units.ext; ext : 1
  exact (JetRing.map_of ..).symm

lemma out_jf (h : 0 < t) (b : Gauge n E (JetRing p t R)) :
    out h (jf σ b) = wf σ (out h b) := by
  funext e; apply Units.ext; ext i j : 1
  rw [show (out h (jf σ b) e).val = _ from matrix_out ..]
  change _ = WittVector.map _ (matrix (out h b) (σ.symm e) i j)
  rw [matrix_out]
  exact JetRing.out_map (pfrob R p) ((b (σ.symm e)).val i j)

lemma lower_jf {s : ℕ∞} (h : s ≤ t) (b : Gauge n E (JetRing p t R)) :
    map (JetRing.lower h) (jf σ b) = jf σ (map (JetRing.lower h) b) := by
  funext e; apply Units.ext; ext : 1
  exact JetRing.lower_map h _ _

private lemma fixed_ratio {x y b : Gauge n E (JetRing p t R)}
    (hx : x = jf σ x * b) (hy : y = jf σ y * b) :
    jf σ (x * y⁻¹) = x * y⁻¹ := by
  rw [map_mul, map_inv]
  conv => rhs; rw [hx, hy]
  group

lemma solve_jet {k : Type} [Field k] [ZeroCast k p] [Finite E] [LangAPI k] [IsAlgClosed k]
    {m : ℕ} (b : Gauge n E (JetRing p m k)) : ∃ x, x = jf σ x * b := by
  let A := CommAlgCat.of k k
  let t : (Spec A).Pt := (ptSpec _).symm ⊥
  let y : jet p k n E m A := b
  obtain ⟨hf,_,hs⟩ := jet.lang_cover p k n σ m
  obtain ⟨q,hq⟩ := hf.integralMap.exists_lift_geom (ofPoint y) t (hs _)
  let x : Gauge n E (JetRing p m k) := q.app (𝟙 A)
  refine ⟨x, ?_⟩
  have h : (jf σ x)⁻¹ * x = b := by
    change (q ≫ jet.lang ..).app _ = y
    rw [hq]
    exact Space.map_id _ y
  rw [← h, mul_inv_cancel_left]


lemma solve_lower {s : ℕ∞} (hs : 0 < s) (h : s ≤ t)
    {x : Gauge n E (JetRing p s R)} {b : Gauge n E (JetRing p t R)}
    (hx : x = jf σ x * map (JetRing.lower h) b)
    (hu : ∃ y, y = jf σ y * b) :
    ∃ y, y = jf σ y * b ∧ map (JetRing.lower h) y = x := by
  obtain ⟨y, hy⟩ := hu
  have r := congrArg (map (JetRing.lower h)) hy
  rw [map_mul, lower_jf] at r
  refine ⟨trunc _ (out hs (x * (map (JetRing.lower h) y)⁻¹)) * y, ?_, ?_⟩
  · rw [map_mul, mul_assoc, ← hy, ← trunc_wf, ← out_jf, fixed_ratio σ hx r]
  · rw [map_mul, lower_trunc, trunc_out, inv_mul_cancel_right]

private abbrev step (m : ℕ) : ℕ∞ := (m+1 : ℕ)
private lemma step_mono : Monotone step :=
  fun _ _ h => by unfold step; exact_mod_cast Nat.succ_le_succ h

lemma complete_frames (step : ℕ → ℕ∞) (step_mono : Monotone step)
    (high : ∀ m : ℕ, (m : ℕ∞) < step m) (x : ∀ m : ℕ, Gauge n E (JetRing p (step m) R))
    (h : ∀ m, map (JetRing.lower (step_mono m.le_succ)) (x (m+1)) = x m) :
    ∃ y, ∀ m, trunc (step m) y = x m := by
  let b (e : E) : Matrix (Fin n) (Fin n) (WittVector p R) :=
    Matrix.of fun i j => WittVector.mk p fun m =>
      ((x m e).val i j).coeff m (high m)
  have hb (m e) : (JetRing.of (l := step m)).mapMatrix (b e) = (x m e).val := by
    ext i j d hd
    change (JetRing.of _).coeff d hd = _
    unfold b
    rw [JetRing.coeff_of, Matrix.of_apply, WittVector.coeff_mk]
    have eq (s t : ℕ) (le : s ≤ t) (hs : (d : ℕ∞) < step s) :
        ((x s e).val i j).coeff d hs =
          ((x t e).val i j).coeff d (hs.trans_le (step_mono le)) := by
      induction t, le using Nat.le_induction with
      | base => rfl
      | succ t le ih =>
        rw [ih, ← h t]
        exact JetRing.coeff_lower (step_mono t.le_succ) _ _ _
    rcases le_total d m with h | h
    · exact eq _ _ h _
    · exact (eq _ _ h _).symm
  have hu (e) : IsUnit (b e) := by
    rw [← JetRing.matrix_isUnit_of_iff (show 0 < step 0 by simpa using high 0), hb]
    exact (x 0 e).isUnit
  exact ⟨fun e => (hu e).unit, fun _ => funext (fun _ => Units.ext (hb ..))⟩


lemma solve_full {k : Type} [Field k] [ZeroCast k p] [Finite E] [LangAPI k] [IsAlgClosed k]
    (b : Gauge n E (WittVector p k)) : ∃ x, x = wf σ x * b := by
  let B (m : ℕ) := {x // x = jf σ x * trunc (step m) b}
  have seed : Nonempty (B 0) := by
    obtain ⟨x,h⟩ := solve_jet σ (trunc (step 0) b)
    exact ⟨⟨x,h⟩⟩
  have up (m) (x : B m) : ∃ y : B (m+1),
      map (JetRing.lower (step_mono m.le_succ)) y.val = x.val := by
    obtain ⟨y,h,e⟩ := solve_lower σ (by unfold step; positivity) (step_mono m.le_succ)
      (x := x.val) (by rw [lower_trunc]; exact x.property)
      (solve_jet σ (trunc (step (m+1)) b))
    exact ⟨⟨y,h⟩,e⟩
  let z := Nat.rec (motive := B) seed.some (fun m x => (up m x).choose)
  obtain ⟨x,hx⟩ := complete_frames step step_mono
    (fun m => by unfold step; exact_mod_cast m.lt_succ_self) (fun m => (z m).val) (fun m => (up m _).choose_spec)
  have h (m) : trunc (step m) x = trunc (step m) (wf σ x * b) := by
    rw [map_mul, trunc_wf, hx]
    exact (z m).property
  refine ⟨x, ?_⟩
  funext e; apply Units.ext; ext i j d
  exact (JetRing.of_eq_iff ..).mp
    (congrArg (fun g => (g e).val i j) (h d)) d (by unfold step; exact_mod_cast d.lt_succ_self)

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
