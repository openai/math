module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Cartogram.Weather
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.BudgetBasic

/-!
# Passage to weather payouts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Port
open Leaf ArithmeticGeometry.Langlands.Marker
variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  (P : Port p F ι W) (α : Localizer p) (m : Modulation S) (tag : S → Tag ι W)
  (r : Rates) (l A B : ℝ)

/-- Tag invariance through ordinary cutoff. -/
def Dry (n : ℕ) : Prop :=
  ∀ {w}, w ∈ cutoff p n → ∀ {h : S}, α.galMap w = h → ∀ g, tag (h*g) = tag g

/-- Tickets available for cutoff blocks. -/
def Sea (n : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {c : I → BillLeaf F ι W}
    (h : P.Voyage α m tag r l A B c),
    (h.chart n ((basin F α).tail n)).Wet P (bank F α) c r l

/-- Marked tag law. -/
structure Gust (M : Mark S) (s : Split S p.val) : Prop where
  wild {w} : w ∈ M.J p → w ∈ AbsGal.wild _ → ∀ g, tag (s.loc α w * g) = tag g
  extension g (hg : m.b g ≠ 0) :
    ∃ u : Tag ι W, u.Valid ∧ u.Small M.l ∧
      (∀ w ∈ M.J p, u.Covers (tag (s.loc α w * g))) ∧
      ∀ w j, m.Positive p w j → m.b ((s.loc α w)⁻¹ * g) ≠ 0 →
        u.Cross (tag ((s.loc α w)⁻¹ * g))

variable {P α m tag r l A B} [LExt.Theory p] {ℓ n : ℕ}



theorem sail_o (hs : r.Sized α F n A B) (ht : m.toll p = .ordinary n)
    (o : m.Ordinary ℓ p n)
    (h : Dry α tag n ∨ P.Sea α m tag r l A B n) :
    P.Sail α m tag r l A B := by
  intro I _ _ c v x
  have hl := v.level o
  have hp := v.packed_o o
  refine Cartogram.Calm.fair (A:=A) (B:=B) (fee:=(n:ℝ))
    (a:=v.chart n ((basin F α).tail n)) ?_ v.safe
  refine ⟨⟨hp.sound hl,v.toLight,hs.fold v.safe.toOk _ _ ?_⟩,
    hl.low,?_,?_,?_⟩
  · intro e; rw [e]
  · rw [Island.tab _ _ _ hs.diff,dock_tail _ hl.low]
  · intro i
    obtain ⟨g,_,e⟩ := v.sticker i
    rwa [m.portion_ordinary ht] at e
  · rcases h with h|h
    · left
      intro i j e
      have he := (show tight α c n i j from e).2
      rw [← LExt.proj_cut] at he
      obtain ⟨w,hw,he⟩ := he
      let t : S := ⟨_,o.mem α hw⟩
      obtain ⟨g,hi⟩ := v.seen i
      have hj : (c j).Shows (t*g) := v.translate hi rfl he
      rw [v.paint hi,v.paint hj,h hw rfl]
    · exact .inr (h v)


variable {M : Mark S}

namespace Voyage

variable [Fintype I] {c : I → BillLeaf F ι W}
  (v : P.Voyage α m tag r l A B c)
  (o : m.Marked ℓ p M)
  (g : Gust α m tag M o.split)
include v o g

lemma steady (hd : Admits (basin F α) M) {i j}
    (h : tight α c 1 i j) : (c i).tag = (c j).tag := by
  obtain ⟨w,hm,hw,he⟩ := hd.wild_lift ((v.packed_slip o).confined h)
  obtain ⟨g',hi⟩ := v.seen i
  have hj : (c j).Shows (o.split.loc α w * g') := v.translate hi rfl he
  rw [v.paint hi,v.paint hj,g.wild hm hw]

omit [LExt.Theory p] in
lemma cloud {R η e} (hf : Clip r.round.f R η) (hc : Copy r.round.f M.l e)
    (i) (hi : ∀ j, (c j).x ≤ (c i).x) :
    ∃ u V, P.Voltage r.round.f u M.l V e ∧
      (∀ j, (c j).x = (c i).x → u.Covers (c j).tag) ∧
      (∀ j, (c j).x ≠ (c i).x → u.Cross (c j).tag) := by
  obtain ⟨g',he⟩ := v.seen i
  obtain ⟨u,hu,hs,hco,hcr⟩ := g.extension g' (v.occupied he)
  obtain ⟨V,hv⟩ := v.safe.voltage o.l_pos hu hs hf hc
  refine ⟨u,V,hv,?_,?_⟩
  · intro j hx
    obtain ⟨w,hw,hm⟩ := v.same_m o hx.symm
    have hj : (c j).Shows (o.split.loc α w * g') := (he.move rfl).mpr hm
    rw [v.paint hj]
    exact hco w hw
  · intro j hx
    obtain ⟨w,n,hp,hm⟩ := v.step_pos ((hi j).lt_of_ne hx)
    have hj : (c j).Shows ((o.split.loc α w)⁻¹ * g') := he.back rfl hm
    rw [v.paint hj]
    exact hcr w n hp (v.occupied hj)

end Voyage

theorem sail_m [RentAPI]
    (hs : r.Sized α F 1 A B) (ht : m.toll p = .marked M)
    (o : m.Marked ℓ p M) (g : Gust α m tag M o.split)
    (hd : Admits (basin F α) M)
    {R η e} (hf : Clip r.round.f R η) (hc : Copy r.round.f M.l e)
    (he : 0 ≤ e) (ha : A*e ≤ r.ε) :
    P.Sail α m tag r l A B := by
  intro I _ _ c v x
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j : I => (c j).x) Finset.univ_nonempty
  have hi' j := hi j (Finset.mem_univ j)
  have hp := v.packed_m o
  refine Cartogram.Storm.fair (A:=A) (B:=B) (fee:=M.rent p)
    (a:=v.chart 1 (slip (basin F α) M)) (top:=i) (d:=M.l) (tau:=M.fraction p) (e:=e)
    ?_ v.safe
  refine ⟨⟨(v.packed_slip o).sound level_one,v.toLight,
    hs.fold v.safe.toOk _ _ (by simp)⟩,M.rent_nonneg p,o.l_pos,?_,?_,?_,?_,?_,?_,?_,
    fun _ _ e => v.steady o g hd e,he,ha,v.cloud o g hf hc i hi'⟩
  · rw [Island.tab _ _ _ hs.diff,hd.paid]
  · rw [← M.upperFraction_of_nonpos p (le_refl 0)]
    exact M.upperFraction_le ..
  · rw [hd.frac,hp.same_card];rfl
  · intro j _
    obtain ⟨t,_,e⟩ := v.sticker j
    rw [m.portion_marked ht] at e
    linarith [o.tax_nonneg t]
  · intro j hj
    obtain ⟨t,hj',e⟩ := v.sticker j
    rw [m.portion_marked ht] at e
    linarith [v.jump_tax o hj' ((hi' j).lt_of_ne hj)]
  · intro j hj
    exact hp.amp (v.tight_zero.mpr hj)
  · intro j k hk
    simp only [Island.chart, bank_eq]
    exact v.upward_one ((hi' j).trans_eq hk.symm)

end Port
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
