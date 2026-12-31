module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash.Light

import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Rank chasing on two shifted cubes

All errors in annual money. One VP cube solves a KS problem. One
slightly deeper VP cube has a surcharged floor where the first gives
a lift. This is enough to bound ranks modulo deep money from below
without any injectivity inference for inclusion of the deeper cube.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

open Filter Pillar Fire
open Cube hiding gap
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {c : Cash U} {n : ℕ}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]

/-- Lower cash pays a lower bound (without asserting any upper bound). -/
def Lower (c : Cash U) (x : I → ℝ) (r : ℝ) :=
  ∀ s : ℝ, s < r → ∀ᶠ i in U.f, s < x i / c.unit i

lemma lower_of_le {x y : I → ℝ} {r : ℝ}
    (h : c.pays y r) (e : ∀ᶠ i in U.f, y i ≤ x i) : Lower c x r := by
  intro s l
  filter_upwards [c.pos, tendsto_order.mp h |>.1 s l, e] with i p k e
  exact k.trans_le (by gcongr)

lemma pay_add {x y : I → ℝ} {r t : ℝ} (h : c.pays x r) (k : c.pays y t) :
    c.pays (x + y) (r + t) := by
  simpa [Cash.pays, add_div] using Tendsto.add h k

lemma pay_sub {x y : I → ℝ} {r t : ℝ} (h : c.pays x r) (k : c.pays y t) :
    c.pays (x - y) (r - t) := by
  simpa [Cash.pays, sub_div] using Tendsto.sub h k

lemma squeeze {x y z : I → ℝ} {r : ℝ} (p : c.pays x r) (q : Lower c y r)
    (h : ∀ᶠ i in U.f, 0 ≤ z i ∧ z i + y i ≤ x i) : c.pays z 0 := by
  refine tendsto_order.2 ⟨fun s l => ?_, fun s l => ?_⟩
  · filter_upwards [c.pos, h] with i e k using
      l.trans_le (div_nonneg k.1 e.le)
  filter_upwards [(tendsto_order.mp p).2 (r + s / 2) (by linarith),
    q (r - s / 2) (by linarith), c.pos, h] with i a b d h
  have k := div_le_div_of_nonneg_right h.2 d.le
  rw [add_div] at k
  linarith only [a, b, k]

lemma lag_gap {C : Ac.{0}} [Abel C] [Measured C] {X : C} (A B : Sb X) :
    lag (len C) A B = gap A B := lag_inf ..

lemma defect_gap {C : Ac.{0}} [Abel C] [Measured C] {X : C} (A B : Sb X) :
    len C (A.defect B) = gap A B :=
  (lag_defect ..).trans (lag_gap ..)

section
variable {J : Type} [Fintype J] {X : ∀ i, J → C i}
    (A : ∀ i j, Sb (X i j)) (B : ∀ i, Sb (bipro (X i)))

private lemma inclusions
    (h : ∀ j, c.Light (fun i => (bipro.incl _ j).push (A i j)) B) :
    c.Light (fun i => Sb.prodPi (A i)) B := by
  refine (Cash.light_of_le ?_).trans
    ((Cash.light_sup (s := Finset.univ) (fun j _ => h j)).trans (Cash.light_of_le ?_))
  · exact .of_forall fun i => Sb.prodPi_le_iff.mpr fun j =>
      Mor.push_le_iff.mp (Finset.le_sup (f := fun j => (bipro.incl _ j).push (A i j))
        (Finset.mem_univ j))
  · exact .of_forall fun i => Finset.sup_le (fun _ _ => le_rfl)

private lemma projections
    (h : ∀ j, c.Light B (fun i => (bipro.proj _ j).pull (A i j))) :
    c.Light B (fun i => Sb.prodPi (A i)) := by
  refine (Cash.light_of_le ?_).trans
    ((Cash.light_inf (s := Finset.univ) (fun j _ => h j)).trans (Cash.light_of_le ?_))
  · exact .of_forall fun _ => Finset.le_inf (fun _ _ => le_rfl)
  · exact .of_forall fun i => Sb.le_prodPi_iff.mpr fun j =>
      Mor.push_le_iff.mpr (Finset.inf_le (Finset.mem_univ j))

lemma entry_pays {K : Type} [Fintype K] {Y : ∀ i, K → C i}
    (D : ∀ i k, Sb (Y i k)) (f : ∀ i, Mor (bipro (X i)) (bipro (Y i)))
    (h : ∀ j k, c.Light (fun i => (bipro.entry (f i) k j).push (A i j)) (fun i => D i k)) :
    c.Light (fun i => (f i).push (Sb.prodPi (A i))) (fun i => Sb.prodPi (D i)) := by
  rw [Cash.light_gc]
  apply inclusions
  intro j
  rw [← Cash.light_gc]
  apply projections
  intro k
  rw [← Cash.light_gc]
  simpa only [bipro.entry, Mor.seq_push] using h j k

end

/-- Bare yearly cube of objects and edges. -/
structure Scene (C : I → Ac.{0}) (n : ℕ) where
  X : ∀ i, Vtx n → C i
  e : ∀ i v w, Edge v w → Mor (X i v) (X i w)

namespace Scene

variable (s : Scene C n)
abbrev Cut := ∀ i v, Sb (s.X i v)

def stack (A : s.Cut) (k : ℕ) (i : I) := layerCut _ (A i) k

def d (k : ℕ) (i : I) := diff _ (s.e i) k

def le (c : Cash U) (A B : s.Cut) :=
  ∀ v, c.Light (fun i => A i v) (fun i => B i v)

def earns (c : Cash U) (A : s.Cut) :=
  ∀ v w (h : Edge v w), c.Light (fun i => (s.e i v w h).push (A i v)) (fun i => A i w)

def quote (c : Cash U) (A B : s.Cut) (r : Vtx n → ℝ) :=
  ∀ v, c.pays (fun i => gap (A i v) (B i v)) (r v)

def bill (A B : s.Cut) (k) (i : I) :=
  arc (len _) (s.e i) (A i) (B i) k + arcIn (len _) (s.e i) (A i) (B i) k

def debt (A B : s.Cut) (k) (i : I) := len _ (Cube.gap _ (s.e i) (A i) (B i) k)

variable {s} {A B : s.Cut}

lemma quote.layer {r} (h : s.quote c A B r) (k) :
    c.pays (fun i => gap (s.stack A k i) (s.stack B k i)) (∑ v : Layer n k, r v) := by
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ (fun v _ => h v))
  refine .of_forall fun i => ?_
  dsimp only
  simp only [stack, layerCut, ← lag_gap, lag, ← Sb.prodPi_sup, Length.sb_prodPi,
    div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]

lemma le.layer (h : s.le c A B) (k) : c.Light (s.stack A k) (s.stack B k) := by
  have r : s.quote c A B (fun _ => 0) := h
  simpa only [Cash.Light, Finset.sum_const_zero] using r.layer k

lemma earns.layer (h : s.earns c A) (k) :
    c.Light (fun i => (s.d k i).push (s.stack A k i)) (s.stack A (k + 1)) := by
  refine entry_pays _ _ _ ?_
  intro v w
  simp only [d, entry_diff]
  by_cases e : Edge v.val w.val
  · simp only [inc_edge e]
    rcases (sq_eq_one_iff.mp ((pow_two _).trans e.sign_sq)) with l | l <;> simpa [l] using h _ _ e
  · exact Cash.light_of_le (.of_forall fun _ => by simp [inc_zero e])

lemma earns.arc (h : s.earns c A) (k) :
    c.pays (fun i => Fire.arc (len _) (s.e i) (A i) (A i) k) 0 := by
  simp only [Fire.arc, lag_gap]
  exact h.layer k

/-- Two consecutive ranks cannot sum to the full price unless KS debt negligible. -/
lemma defend (k) {r} (p : s.quote c A B r) (ha : s.earns c A) (hb : s.earns c B)
    (sq : ∀ᶠ i in U.f, Round (s.e i) k)
    (lo : Lower c (s.bill A B k) (∑ v : Layer n k, r v)) :
    c.pays (s.debt A B k) 0 := by
  have t : c.pays (fun i => arcIn (len _) (s.e i) (A i) (A i) k) 0 := by
    cases k with
    | zero => simp [Cash.pays, arcIn]
    | succ k => simpa [arcIn] using ha.arc k
  have m := pay_add (pay_add (p.layer k) (hb.arc k)) t
  rw [add_zero, add_zero] at m
  refine squeeze m lo ?_
  filter_upwards [sq] with i e
  refine ⟨(len _).nonneg _, ?_⟩
  simp only [Pi.add_apply, ← lag_gap]
  exact Fire.bound _ _ _ _ e

variable {F L T P D M : s.Cut}

/-- KS lower bound by escape into a deep slice. -/
lemma chase (k) {r} (p : s.quote c P D r)
    (vp : c.pays (s.debt F L k) 0) (earn : s.earns c T)
    (pt : s.le c P T) (tf : s.le c T F) (fm : s.le c F M)
    (ld : s.le c L D) (clip : s.le c (T ⊓ D) L) :
    Lower c (s.bill M D k) (∑ v : Layer n k, r v) := by
  let b := s.stack T k
  let z := fun i => b i ⊓ (s.d k i).pull (s.stack D (k + 1) i)
  let wave := fun (A B : s.Cut) i => supply _ (s.e i) (A i) (B i) k
  have cap : c.Light z b := Cash.light_of_le (.of_forall fun _ => inf_le_left)
  have dz := ((cap.push (s.d k)).trans (earn.layer k)).inf_right
    (Cash.light_of_le (.of_forall fun i =>
      Mor.push_le_iff.mpr (inf_le_right : z i ≤ (s.d k i).pull (s.stack D (k + 1) i))))
  have c0 : c.Light
      (fun i => s.stack T (k + 1) i ⊓ s.stack D (k + 1) i)
      (s.stack L (k + 1)) := by
    simpa only [Cash.Light, stack, layerCut, Pi.inf_apply, Sb.prodPi_inf] using clip.layer (k + 1)
  have mes : c.Light z (fun i => demand _ (s.e i) (F i) (L i) k) :=
    (cap.trans (tf.layer k)).inf_right ((Cash.light_gc ..).mp (dz.trans c0))
  have up : c.Light (wave F L) (wave M D) := by
    unfold wave
    clear cap c0 dz mes z b vp
    cases k with
    | zero => exact ld.layer _
    | succ k => exact (ld.layer _).sup ((fm.layer k).push (s.d k))
  have escape : c.Light z (wave M D) :=
    mes.trans ((show c.Light _ (wave F L) from by
        simpa only [Cash.Light, Cash.pays, wave, debt, Cube.gap, defect_gap] using vp).trans up)
  have loss := pay_sub (pay_sub (pay_sub (p.layer k) (pt.layer k))
      ((tf.layer k).trans (fm.layer k))) escape
  simp only [sub_zero] at loss
  refine lower_of_le loss (.of_forall fun i => ?_)
  let floor := s.stack D k i
  let kernel := (s.d k i).pull (s.stack D (k + 1) i)
  have leg : gap (b i) (z i) = gap (b i) kernel := by
    simp [z, kernel, gap]
  have arc : gap (s.stack M k i) kernel =
      Fire.arc (len _) (s.e i) (M i) (D i) k := by
    rw [← lag_gap]
    exact lag_pull ..
  have base : gap (wave M D i) floor =
      arcIn (len _) (s.e i) (M i) (D i) k := by
    unfold wave floor
    generalize k = m
    cases m with
    | zero => simp [supply, arcIn, stack]
    | succ m =>
      rw [supply, arcIn, ite_eq_right (by omega), Nat.add_sub_cancel, ← lag_gap, Fire.arc, stack, lag,
        lag, sup_comm (layerCut _ (D i) (m + 1)), sup_assoc, sup_idem]
  simp only [Pi.sub_apply, bill]
  linarith only [leg, arc, base,
    gap_triangle (s.stack P k i) (b i) floor,
    gap_triangle (b i) (z i) floor,
    gap_triangle (b i) (s.stack M k i) kernel,
    gap_triangle (z i) (wave M D i) floor]

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
