module

import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Chrome
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Brook
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.LabelReceipt
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack.PackPrice
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Cuts.CohExact

/-! # Prism fruit -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open _root_.CategoryTheory
open scoped Ac

lemma hop_sum {C : TriCat.{0}} (P : Price C) (p : ℝ) {X Y} {J : Type} (s : Finset J) (g : J → (X ⟶ Y)) :
    P.Hmap p (∑ j ∈ s, g j) = ∑ j ∈ s, P.Hmap p (g j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s h ih => rw [Finset.sum_insert h, Finset.sum_insert h,Cuts.Hmap_add, ih]

private lemma embeds {E : Ac.{0}} [Abel E] {X Y Z : E}
    {f : Mor X Y} {g : Mor Y Z} (s : ExactA f g) :
    ∃ v : Mor f.range.quot Z, v.Monic := by
  rw [s.range]
  exact ⟨_, g.quotKerIsoRange.hom_monic.seq g.range.incl_monic⟩

private lemma tax {C : TriCat.{0}} (P : Price C) (p : ℝ) {X J} [Fintype J]
    (g : Pack X J) (x : P.Ioc p (p+1) X)
    (y : ∀ j, P.Ioc p (p+1) (g.obj j)) :
    ∑ j, (brook P p).bill (P.H p (g.obj j)) = (brook P p).bill (P.H p X) := by
  let b U := -turnRe p (P.Z U) + 33*turnIm p (P.Z U)
  have c : IsCharge b := by
    intro A X B h
    dsimp only [b,turnRe,turnIm]
    rw [P.add h, mul_add,Complex.add_re,Complex.add_im]
    linarith
  have e (x) : (brook P p).bill (P.H p x) = b (P.piece p (p+1) x) := by
    unfold Reed.bill brook
    dsimp
    rw [Price.sine_apply]; rfl
  simp_rw [e]
  rw [c.iso (P.piece_iso_self x).some, g.charge c]
  exact Finset.sum_congr rfl fun j _ => c.iso (P.piece_iso_self (y j)).some

variable {R : Route} {T : (R.X 0).Act} {s : Show R} {t : ℕ} {b ε : ℝ} {g : Prism R T}

namespace Prism.Glint

local notation "P" => R.Q 0
local notation "f₀" => R.f
local notation "B" => brook P f₀

private lemma ceiling' (h : g.Glint s t b ε) :
    g.frame.z.Monic ∧ (B).lo 16 g.frame.z.range.quot := by
  obtain ⟨A,q,k,l⟩ := h.ceiling
  have m : (1:ℝ)/32 ≤ f₀+1-1/6 := by unfold Route.f; linarith [R.base_low]
  obtain ⟨_,mono⟩ := embeds ((P).Hmap_exact f₀ k)
  exact ⟨(P).Hmap_monic f₀ k ((P).low_mono l (by linarith only [m])),
    (B).ok.lo_monoMap mono (h_lo _ _ ((P).low_mono l m))⟩

lemma hiT (h : g.Glint s t b ε) : (P).High (f₀+1/6) T :=
  h.narrow.1 (by unfold Route.f; linarith [R.base_high])

lemma loT (h : g.Glint s t b ε) : (P).Low (f₀+1-1/6) T :=
  (P).low_mono h.narrow.2 (by unfold Route.f; linarith [R.base_low])

lemma heartT (h : g.Glint s t b ε) : (P).Ioc f₀ (f₀+1) T :=
  ⟨(P).high_mono h.hiT (by linarith), (P).low_mono h.loT (by linarith)⟩

lemma valid (h : g.Glint s t b ε) : g.frame.Valid := by
  refine ⟨h.ceiling'.1,?_,?_,?_⟩
  · intro j
    dsimp only [Prism.frame]
    rw [← Cuts.Hmap_comp, Category.assoc, ← Category.assoc _ (g.x.p.proj j), g.x.p.same]
    simp

  · intro i j ne
    dsimp only [Prism.frame]
    rw [← Cuts.Hmap_comp, Category.assoc, ← Category.assoc _ (g.x.p.proj j), g.x.p.diff ne]
    simp
    rfl
  · change ∑ j, (R.Q 0).Hmap R.f (g.x.p.proj j ≫ g.x.p.incl j) = aid _
    rw [← hop_sum,g.x.p.total,Cuts.Hmap_id]

private lemma mark (j) :
    ∃ p : Mor g.frame.X (R.H (g.x.p.obj j)), ∀ x, p x = 0 ↔ g.frame.e j x = 0 := by
  let u := (P).Hmap f₀ (g.x.p.proj j)
  let i := (P).Hmap f₀ (g.x.p.incl j)
  have e : i ≫ₐ u = aid _ := by
    unfold i u
    rw [←Cuts.Hmap_comp,g.x.p.same,Cuts.Hmap_id]
  have m : (i ≫ₐ u).Monic := by rw [e]; intro _ _ h; simpa using h
  use u
  intro x
  dsimp only [Prism.frame]
  erw [Cuts.Hmap_comp,Mor.seq_apply]
  exact m.of_seq.eq_zero.symm


lemma reads (sig : Signals s) (t a) : Peep (B) (fun X => s.read t 0 a X.1) :=
  ⟨fun _ _ _ _ _ k => sig.charge _ _ _ (Cuts.shortExact_iff.mp k).ext,
   fun _ => sig.unit _ _ _ _⟩

lemma fruit (sig : Signals s) (sm : Small ε) (h : g.Glint s t b ε) :
    ∃ address : Label g.x.J → R.Addr,
      Fruit (B) g.frame (fun l X => s.read t 0 (address l) X.1)
        (b - 5001*ε) (5000*ε) := by
  obtain ⟨_,r,_⟩ := (sig.start 1 one_pos).exists
  let a := Label.list r g.x.addr r
  obtain ⟨J,i,tri,fee⟩ := h.fee
  let H := R.H J
  let D := g.frame.z.range.quot
  let X (j) := R.H (g.x.p.obj j)
  have m : ((P).Hmap f₀ i).Monic := by
    apply (P).Hmap_monic f₀ tri ((P).low_mono h.hot.phase.2 _)
    unfold Route.f
    linarith [sm.2,sig.high t]
  have e : ((P).Hmap f₀ i).range = g.frame.h.ker :=
    ((P).Hmap_exact f₀ tri).range

  have hi : (P).High (f₀+1/6) g.X :=
    h.hot.phase.1 (by unfold Route.f; linarith [sm.2, sig.low t])
  have lo : (P).Low (f₀+1-1/6) g.X :=
    (P).low_mono h.hot.phase.2 (by unfold Route.f; linarith [sm.2, sig.high t])
  have mem : (P).Ioc f₀ (f₀+1) g.X :=
    ⟨(P).high_mono hi (by linarith), (P).low_mono lo (by linarith)⟩
  have tag j : (P).Ioc f₀ (f₀+1) (g.x.p.obj j) :=
    ⟨(g.x.p.high ..).mp mem.1 j,(g.x.p.low ..).mp mem.2 j⟩
  have small (p) (hp : p ≤ f₀+1/6) : (P).mass ((P).lower p J) ≤ ε :=
    ((P).monotone_mass_lower J (hp.trans (by unfold Route.f; linarith [R.base_high]))).trans fee

  refine ⟨a,harvest h.valid (h_liquid _ _ h.hiT) (fun f => brook_lo _ _ f)
    (fun l => reads sig t _) (Label.list H X D) (Label.list ε (fun _ => 0) 0) ?_ ?_ ?_ ?_ ?_⟩
  · intro _ l
    exact h.valid.receipt (middle := X) m e mark l
  · intro l
    cases l using Label.cases with
    | bot => exact (B).ok.lo_monoMap (m.seq h.valid.monic) (h_lo _ _ h.loT)
    | mid j => exact h_lo _ _ ((g.x.p.low ..).mp lo j)
    | top => exact h.ceiling'.2
  · intro l
    cases l using Label.cases with
    | bot => exact (h_soft _ _ _).relax (small _ le_rfl)
    | mid j => exact (B).hi_soft (h_hi _ _ ((g.x.p.high ..).mp hi j))
    | top => exact ((B).hi_soft (h_hi _ _ h.hiT)).epi g.frame.z.range.proj_epic
  · obtain ⟨Y,sy⟩ := (R.X 0).Act.exists_susp J
    obtain ⟨_,ty⟩ := tri.rot sy
    obtain ⟨_,my⟩ := embeds ((P).Hmap_exact f₀ ty)
    have dy : (B).bill g.frame.h.range.quot ≤ 35*ε :=
      ((B).bill_sub my).trans (mul_le_mul_of_nonneg_left
        ((h_susp_mass _ _ sy).trans (small _ (by linarith))) (by norm_num))
    rw [Label.sum (fun l => (B).bill (Label.list H X D l)), Label.sum (Label.list ε _ _)]
    change 128 * ((B).bill D + ((B).bill H + ∑ j, (B).bill (X j)) -
      (B).bill (R.H T) + 3*(0 + (ε + ∑ _ : g.x.J, (0:ℝ)))) ≤ _
    have eq : ∑ j, (B).bill (X j) = (B).bill g.frame.X := tax _ _ _ mem tag
    rw [eq, Finset.sum_const_zero]
    have ses : ShortExactA ((P).Hmap f₀ i) g.frame.h.factor := {
      epic := Mor.factor_epic _
      monic := m
      exact := ExactA.iff_range.mpr (e.trans (Mor.ker_factor _).symm)
    }
    linarith! only [(B).adds ses,(B).adds (from_mono h.valid.monic),
      (B).adds g.frame.h.range.short, dy, sm.1]
  · rw [Label.sum]
    have d : b - 5001*ε + 5000*ε ≤ score s t g.x := by linarith [h.hot.value]
    refine d.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans' ?_)
    refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
    exact Finset.sum_le_sum fun j _ => le_trans
      ((sig.charge t 0 (g.x.addr j)).iso ((P).piece_iso_self (tag j)).some).ge
      (le_abs_self _)

end Prism.Glint
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
