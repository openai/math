module

public import OAI.NumberTheory.Langlands.LatticeModifications.DigitTest
public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Pixel lemma

Near a given framed string, a shift by a tuple of Teichmüller
representatives only lies in the native string box if the representatives
are individually small enough. We loop around the word, improving the
comparison of frames by Frobenius.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Gauge Profile

section
variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R} {I : ℝ → Ideal R} {p : ℝ}

local notation "ι" => algebraMap A R
local notation "J" => fun t => Ideal.comap ι (I t)

namespace Framed

lemma inBox_of_compare (h : D.DepthOK I p) {d : P.BoxIdx → ℝ}
    (hd : Native p d)
    {x y : D.Framed} (hn : Near I x y) {z : P.SliceIdx → A}
    (hy : y.data = x.data.shift z)
    (recover : ∀ c : P.SliceIdx, ∀ t : ℝ,
      z c ∈ (J) t ⊔ Ideal.span {D.tag c.1} → z c ∈ (J) t)
    (hb : String.Box I d x.string y.string) :
    InBox J d z := by
  have step (i : P.Panel) {t : ℝ} (le : t ≤ d (P.outIdx i))
      (hc : Congr (I t) (y.prev i) (x.prev i)) :
      (∀ j, z ⟨i,j⟩ ∈ (J) t) ∧ Congr (I t) (y.post i) (x.post i) := by
    have hx : x.post i = (P.step i).stroke (D.z i)
        (x.prev i * Gauge.map ι (x.data.before i)) (0 : (P.step i).UpperIdx → A) := by
      rw [post_eq, Step.stroke,Step.upper_zero,map_one,mul_one]
    have hy' : y.post i = (P.step i).stroke (D.z i)
        (y.prev i * Gauge.map ι (x.data.before i)) (fun j => z ⟨i,j⟩) := by
      rw [post_eq, hy, VertexData.before_shift, map_mul, ← mul_assoc]; rfl
    have b := (hb.post i).symm.mono (h.anti le)
    rw [string_post, string_post, hy', hx,
      Step.close_stroke_iff _ (D.z_val i).symm (hc.mul rfl)] at b
    simp only [Pi.zero_apply, sub_zero] at b
    have a (j) := recover ⟨i,j⟩ t (b j)
    rw [hy',hx]
    exact ⟨a, Step.congr_stroke _ (hc.mul rfl) (fun j => by simpa using a j)⟩

  obtain ⟨s,hs,hc⟩ := hn.symm
  have hp : 0 < p := lt_trans zero_lt_one h.one_lt
  have lat (m : ℕ) (j : P.Vertex) {t : ℝ} (ht : 0 < t)
      (hs' : t ≤ p^(m+1) * s) (hd' : t ≤ d (.inl j)) :
      Congr (I t) (y.latFrame j) (x.latFrame j) := by
    -- Sweep lemma at threshold t, given starting frame.
    have sweep {t : ℝ} (j : P.Vertex) (hd' : t ≤ d (.inl j))
        (hy : Congr (I t) (D.F y.close) (D.F x.close)) :
        Congr (I t) (y.latFrame j) (x.latFrame j) := by
      induction j using Fin.induction with
      | zero => simpa
      | succ i ih =>
        exact (step (.inl i) hd' (ih (hd'.trans (hd.leg i)))).2
    induction m generalizing j t with
    | zero =>
      apply sweep j hd'
      exact (h.F_congr hs hc).mono (h.anti (by simpa using hs'))
    | succ m ih =>
      apply sweep j hd'
      have a : t/p ≤ p^(m+1)*s := (div_le_iff₀ hp).mpr (by
        rw [mul_comm _ p,←mul_assoc, ←pow_succ']; exact hs')
      have b : t/p ≤ d (.inl (Fin.last _)) := (div_le_iff₀ hp).mpr (by
        rw [mul_comm]; exact (hd'.trans (hd.le_zero _)).trans hd.cut)
      have eq : Congr (I (t/p)) y.close x.close := by
        rw [y.close_eq,x.close_eq,hy]
        exact (ih _ (div_pos ht hp) a b).mul rfl
      simpa only [mul_div_cancel₀ _ hp.ne'] using h.F_congr (div_pos ht hp) eq
  rintro ⟨i,j⟩
  refine (step i le_rfl ?_).1 j
  cases i with
  | inr => rfl
  | inl k =>
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (d (.inl k.succ) / s) h.one_lt
    exact lat m k.castSucc (hd.pos _)
      ((div_le_iff₀ hs).mp (hm.le.trans
        (pow_le_pow_right₀ h.one_lt.le (Nat.le_succ _)))) (hd.leg k)

end Framed
end

open _root_.WittVector

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

lemma teich_recover (t : Tag p K) {z : unitBall K} {e : ℝ}
    (hz : teichmuller p z ∈ integralDepth p K e ⊔ Ideal.span {t.α}) :
    teichmuller p z ∈ integralDepth p K e := by
  rw [teich_integralDepth]
  by_contra! lt
  let s := - Real.log ‖z‖
  have eq : Real.exp (-s) = ‖z‖ := by
    simp only [s,neg_neg, Real.exp_log ((Real.exp_pos _).trans lt)]
  have se : s < e := by simpa using (show Real.exp (-e) < Real.exp (-s) from eq.symm ▸ lt)
  obtain ⟨a,ha,ha'⟩ := t.deep
  let g := min e (s+a)
  have sg : s < g := lt_min se ((lt_add_iff_pos_right _).mpr ha)
  have k := t.digit_test sg.le
    (intDepth_anti (show g-s ≤ a from sub_le_iff_le_add'.mpr (min_le_right _ _)) ha')
    (teich_integralDepth.mpr eq.ge)
  have bad := k.mp ((sup_le_sup_right (intDepth_anti (min_le_left _ _)) _) hz)
  have bad' : ‖z‖ ≤ Real.exp (-g) := by simpa using bad
  exact (Real.exp_lt_exp.mpr (neg_lt_neg sg)).not_ge (eq.trans_le bad')


local notation "J" => fun s => Ideal.comap
  (algebraMap (WittVector p (unitBall K)) (Witt.Frame p K)) (depth p K s)

lemma exists_depth_teich {T : Type} [Finite T] {z : T → unitBall K}
    (hz : ∀ i, ‖z i‖ < 1) :
    ∃ s, 0 < s ∧ ∀ i, teichmuller p (z i) ∈ (J) s := by
  cases isEmpty_or_nonempty T
  · exact ⟨1,zero_lt_one,fun i => isEmptyElim i⟩
  obtain ⟨m,hm⟩ := Finite.exists_max (fun i => ‖z i‖)
  obtain ⟨a,ha,ha'⟩ := exists_between (hz m)
  have ha0 : 0 < a := (norm_nonneg _).trans_lt ha
  refine ⟨-Real.log a, neg_pos.mpr (Real.log_neg ha0 ha'), fun i => ?_⟩
  simp only [comap_depth,teich_integralDepth, neg_neg, Real.exp_log ha0]
  exact (hm i).trans ha.le


lemma pixel {π : E ≃ E} {t : P.Panel → Tag p K}
    (x : (ofTag P π t).Framed)
    {d : P.BoxIdx → ℝ} (hd : Native p d)
    {z : P.SliceIdx → unitBall K} (hz : ∀ i, ‖z i‖ < 1) :
    String.Box (depth p K) d x.string
      (x.perturb (depth p K) (fun c => teichmuller p (z c))).string ↔
      ∀ c, ‖z c‖ ≤ Real.exp (-d (P.outIdx c.1)) := by
  let u := fun c => teichmuller p (z c)
  have h : (ofTag P π t).DepthOK (depth p K) p := witt_depthOK ..
  have rhs : (∀ c, ‖z c‖ ≤ Real.exp (-d (P.outIdx c.1))) ↔ InBox J d u := by
    simp only [InBox,u,comap_depth,teich_integralDepth]
  rw [rhs]
  constructor
  · obtain ⟨s,hs,hs'⟩ := exists_depth_teich (p := p) hz
    have hn : Native p (fun _ : P.BoxIdx => s) := .const h.one_lt.le hs
    have hb : InBox J (fun _ => s) u := hs'
    refine Framed.inBox_of_compare h hd ((x.perturb_box h hn hb).near hn)
      (x.perturb_data h hn hb) ?_
    intro c s
    simp only [comap_depth]
    exact teich_recover (t c.1)
  · intro hu
    exact (x.perturb_box h hd hu).string h hd

end OAI.NumberTheory.Langlands.LatticeModifications.Tags
