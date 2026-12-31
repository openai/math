module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-! # Gentle width lemmas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}

variable {s : Station I} {y : Qty} {m : I → Marker} {A B D : I → Tokens}

theorem Gentle.strict (h : Gentle s y m A) (b : s.Adjusted)
    (le : ∀ᶠ i in s.U.f, y ≤ (A i).width) :
    Mark s y A m where
  white := h.white
  width := .from_approach ⟨h.white.supports,h.current,le,h.tendsto⟩ b.pad
  allowed := h.allowed
  marked := h.marked
  gate := h.gate
  trim := b.trim _ h.spare

private abbrev pad (s : Station I) (r : ℚ) : Station I := { s with pad := r }

private theorem adjusted (b : s.Adjusted) {r} (l : 0 ≤ r) : (pad s r).Adjusted := by
  refine ⟨b.stock,l,b.trim,?_⟩
  intro w v k A j
  obtain ⟨Y,n,t,o⟩ := b.refills w v k A j
  exact ⟨Y,n,⟨t.allowed,t.terms,t.trim,t.width⟩,o⟩

private theorem Gentle.mark (h : Gentle s y m A) (b : s.Adjusted) :
    ∃ x r, (pad s r).Adjusted ∧ Mark (pad s r) x A m := by
  let x := fun c => y c / 2
  have wx : s.F.White x := by
    refine ⟨fun c n => ?_, fun c => div_nonneg (h.white.nonneg c) zero_le_two, fun u p => ?_⟩
    · simp [x,h.white.supports c n]
    · obtain ⟨k,q⟩ := h.white.positive u p
      exact ⟨k,half_pos q⟩
  obtain ⟨r,l⟩ := (s.F.finite_toSet.image y).bddAbove
  refine ⟨x,max 0 r, adjusted b (le_max_left ..),
    wx, ⟨wx.supports,h.current,?_,?_⟩,h.allowed,h.marked,h.gate,b.trim _ h.spare⟩
  · have w : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, x c ≤ (A i).width c := by
      apply (eventually_all_finset _).mpr
      intro c _
      rcases (show 0 ≤ y c from h.white.nonneg c).eq_or_lt with e|p
      · filter_upwards [h.nonneg] with i g
        simpa [x,←e] using g c
      exact (tendsto_pi_nhds.mp h.tendsto c).eventually (le_mem_nhds (half_lt_self p))
    filter_upwards [w,h.nonneg] with i t n c
    by_cases g : c ∈ s.F
    · exact t c g
    · rw [wx.supports c g]
      exact n c
  · intro c ε e
    have ly : y c ≤ max 0 r := by
      by_cases g : c ∈ s.F
      · exact le_max_of_le_right (l ⟨_,g,rfl⟩)
      · rw [h.white.supports c g]; exact le_max_left ..

    exact (tendsto_pi_nhds.mp h.tendsto c).eventually <| ge_mem_nhds
      (lt_add_of_le_of_pos (ly.trans (le_add_of_nonneg_left (wx.nonneg c))) e)

theorem Gentle.test (h : Gentle s y m A) (b : s.Adjusted) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ᶠ i in s.U.f,
      TestWord s.F (s.K i) R (A i) (m i) ∧ Margin s.F δ (A i) := by
  obtain ⟨_,_,_,g⟩ := h.mark b
  exact g.test

theorem Gentle.root (h : Gentle s y m A) (b : s.Adjusted)
    {r : ∀ i, Slip M i} (a : Auth s A r) :
    Gentle s y m (fun i => (r i).root) ∧
    Tender s (fun i => (r i).rest) ∧
    Fits s (fun i => (r i).root) m (fun i => (r i).rest) := by
  obtain ⟨x,e,d,k⟩ := h.mark b
  have z : Auth (pad s e) A r := a
  obtain ⟨mark,sp⟩ := z.root d k h.spare
  have fee := a.credit h.allowed h.spare
  have fit := z.fits k
  refine ⟨⟨h.white,mark.width.current,?_,?_,mark.allowed,sp,mark.marked,mark.gate⟩,
    ⟨fee.allowed,fee.spare,?_⟩, ⟨fit.disj,fit.before⟩⟩
  · filter_upwards [mark.width.le] with _ g using mark.white.nonneg.trans g
  · exact h.tendsto.congr' (a.mono fun _ n => n.principal.width.symm)
  · exact (Approaches.const (by simp [Face.supports])).congr (fee.zero.mono fun _ k => k.symm)

theorem Gentle.union (h : Gentle s y m A) (t : Tender s D) (f : Fits s A m D) :
    Gentle s y m (fun i => A i ∪ D i) where
  white := h.white
  current := by
    filter_upwards [h.current,t.width.current,f.disj] with i a d e
    rw [Tokens.width_union e]; exact a.add d
  nonneg := by
    filter_upwards [h.nonneg,t.width.le,f.disj] with i a d e
    rw [Tokens.width_union e]; exact add_nonneg a d
  tendsto := by
    have g := h.tendsto.add t.width.tendsto
    rw [add_zero] at g
    exact g.congr' (f.disj.mono fun _ e => (Tokens.width_union e).symm)
  allowed := h.allowed.union t.allowed
  spare := h.spare.union t.spare
  marked := by
    filter_upwards [h.marked,f.before] with i a d using ⟨a.1.union d,a.2⟩
  gate := h.gate

def need (y : Qty) (A : I → Tokens) (i : I) : Qty := y - (A i).width

theorem Gentle.need_tendsto (h : Gentle s y m A) : Tendsto (need y A) s.U.f (𝓝 0) := by
  unfold need
  simpa using tendsto_const_nhds (x := y) |>.sub h.tendsto

namespace Advance

variable {d : I → Qty}

theorem smaller {e : I → Qty} (a : Advance s B d D)
    (l : ∀ᶠ i in s.U.f, A i ⊆ B i) (g : ∀ᶠ i in s.U.f, e i ≤ d i) :
    Advance s A e D :=
  ⟨a.toTender,a.steps,
    (l.and a.fresh).mono (fun _ ⟨p,q⟩ => q.mono_left p),a.before,
    (g.and a.covers).mono fun _ ⟨p,q⟩ c m =>
      lt_of_le_of_lt (sup_le_sup_left (p c) _) (q c m)⟩

theorem fits (a : Advance s A d D) (h : Gentle s y m A) : Fits s A m D where
  disj := a.fresh
  before := by
    filter_upwards [a.before,h.marked,h.allowed.valid] with i g k v using
      g _ (k.1.subset.trans v)

theorem le (a : Advance s A (need y A) D) (h : Gentle s y m A) :
    ∀ᶠ i in s.U.f, y ≤ (A i ∪ D i).width := by
  filter_upwards [a.fresh,a.covers,a.width.current,h.current] with i e g u v c
  rw [Tokens.width_union e]
  by_cases j : c ∈ s.F
  · exact sub_le_iff_le_add'.mp ((le_max_right ..).trans (g c j).le)
  rw [h.white.supports c j, (v.add u) c j]

theorem ordinary (a : Advance s A (need y A) D) (b : s.Adjusted)
    (h : Gentle s y m A) (p : ∀ᶠ i in s.U.f, (A i).Plain) :
    OrdMark s y (fun i => A i ∪ D i) m where
  toMark := (h.union a.toTender (a.fits h)).strict b (a.le h)
  plain := (p.and a.steps).mono fun _ ⟨q,r⟩ => q.union r.1

theorem white (a : Advance s A d D) :
    ∀ᶠ i in s.U.f, s.F.White (D i).width := by
  filter_upwards [a.width.current,a.width.le,a.covers] with i f l c
  refine ⟨f,l,fun j h => ?_⟩
  obtain ⟨⟨_,k⟩,m,rfl⟩ := Finset.mem_image.mp h
  exact ⟨k,lt_of_le_of_lt (le_max_left ..) (c _ m)⟩

end Advance

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
