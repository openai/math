module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.GuardPad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.DialStep

/-!
# Stopping by near-minimization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W)
variable {J : Type} (i : Ink T) (F : J → BS W)

private structure Ahead (F : BS W) (p : Leaf T A X) (H : BS (X ⊗ᵣ W)) (a : ℝ) : Prop where
  guard : (d.pad p).Guard i H (0 ⊗ₛ F) a
  signal : H.Signal
  pitch {E : Type} {Z : Reg R} (r : Leaf T E Z) (t : E → G) (v) :
    (d.pad p).pitch H r t v ≤ d.pitch F r t v

variable [Fintype J]

private def Costs (b : ℝ) : Set ℝ :=
  {v | ∃ c < b, ∃ (A : Type) (X : Reg R) (p : Leaf T A X)
    (H : J → BS (X ⊗ᵣ W)), (∀ j, d.Ahead i (F j) p (H j) c) ∧ (∑ j, (H j).sq) = v}

variable {d i F} {a b c : ℝ}

private lemma ahead_start {H : BS W} (hs : H.Signal) (h : d.Stopped i H a)
    (p : Leaf T A X) : d.Ahead i H p (0 ⊗ₛ H) a where
  guard := h.pad p
  signal := ⟨clean_zero.tensor hs.toClean, hs.cap.zero_tensor⟩
  pitch _ _ _ := (pitch_pad ..).le

private lemma near_min (hab : a < b) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ j, (F j).Signal) (h : ∀ j, d.Stopped i (F j) a) :
    ∃ v ∈ d.Costs i F b, ∀ w ∈ d.Costs i F b, v < w + δ := by
  have ha : (d.Costs i F b).Nonempty := by
    exact ⟨_, a, hab, _, _, T.leaf Unit, _, fun j => ahead_start (hs j) (h j) _, rfl⟩
  have hb : BddBelow (d.Costs i F b) := by
    use 0
    rintro _ ⟨_, _, _, _, _, H, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => BS.sq_nn _
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt ha (lt_add_of_pos_right _ hδ)
  exact ⟨v,hv,fun w hw => hv'.trans_le (by gcongr; exact csInf_le hb hw)⟩

variable [i.Good] {p : Leaf T A X}

private lemma Ahead.kept {F : BS W} {H : BS (X ⊗ᵣ W)} (h : d.Ahead i F p H c)
    (hcb : c < b) : d.Kept F p H b :=
  ⟨h.signal, (Guard.close h.guard).trans hcb.le, h.pitch⟩

section
variable [Finite B] [Nonempty B] [Finite D] [Nonempty D]
variable (q : Leaf T B Y) {g : B → D} (hg : Fair g) (s : D → G)
  (l : Pen)
include hg

private lemma Ahead.next {F : BS W} {H : BS (X ⊗ᵣ W)} (h : d.Ahead i F p H c) :
    let Q := i.scan q g l
    ∃ H', d.Ahead i F (q ⊗ₚ p) H' (c + 2 * i.err q g Q) ∧
      H'.sq ≤ H.sq - ((Q ⊗ₛ H).d ((d.pad p).tug H q (s ∘ g) Q))^2/4 := by
  obtain ⟨O, ho, hop⟩ := i.opposite_scan q g l
  intro Q
  have hq := (d.pad p).scan_fixed q (s ∘ g) i g l
  let K := (d.pad p).wrapUp q (s ∘ g) Q O H
  refine ⟨K.mv (assoc ..).symm, ⟨?_, ⟨?_,?_⟩, ?_⟩, ?_⟩
  · exact Guard.reassoc' (Guard.wrap q h.guard hop hg s)
  · exact (clean_wrapUp _ _ _ _ _ _ (i.clean_scan ..) ho h.signal.toClean).mv _
  · exact (capped_wrapUp _ _ _ _ _ _ hop hq h.signal.cap).mv _
  · intro E Z r t v
    rw [pitch_reassoc]
    exact (pitch_wrapUp ..).trans (h.pitch r t v)
  · rw [sq_mv]
    exact wrapUp_drop _ _ _ _ _ _ hop hq

variable {H : J → BS (X ⊗ᵣ W)} {ε : ℝ}

private lemma disp_scan (ha : ∀ j, d.Ahead i (F j) p (H j) c)
    (hmin : ∀ w ∈ d.Costs i F b, ∑ j, (H j).sq < w + ε^2/16) (hε : 0 < ε)
    (hb : c + 2 * i.err q g (i.scan q g l) < b) (j : J) :
    let Q := i.scan q g l
    (Q ⊗ₛ H j).d ((d.pad p).tug (H j) q (s ∘ g) Q) ≤ ε/2 := by
  intro Q
  let loss (j : J) := (Q ⊗ₛ H j).d ((d.pad p).tug (H j) q (s ∘ g) Q)
  change loss j ≤ ε/2
  choose K hK hdrop using fun j => (ha j).next q hg s l
  have h1 := hmin (∑ j, (K j).sq) ⟨_, hb, _, _, _, K, hK, rfl⟩
  have h2 : ∑ j, (K j).sq ≤ ∑ j, ((H j).sq - loss j ^ 2/4) :=
    Finset.sum_le_sum fun j _ => hdrop j
  rw [Finset.sum_sub_distrib] at h2
  have h3 : loss j ^ 2/4 ≤ ∑ j, loss j ^ 2/4 :=
    Finset.single_le_sum (f := fun j => loss j ^ 2/4) (fun _ _ => by positivity) (Finset.mem_univ _)
  apply (sq_le_sq₀ (d_nonneg ..) (by positivity)).mp
  linarith

end

lemma stopping (i : Ink T) [i.Good] : Stopping i := by
  intro G U _ W d J _ F a b ε hab hε hs h
  obtain ⟨_, ⟨c,hcb,A,X,p,H,ha,rfl⟩, hmin⟩ :=
    near_min hab (show 0 < ε^2/16 by positivity) hs h
  refine ⟨A,X,p,H,fun j => ⟨(ha j).kept hcb, ?_⟩⟩
  intro B D _ _ _ _ Y q g hg s P
  obtain ⟨l, hl⟩ := i.err_approx q g (show 0 < min (ε/4) ((b-c)/4) from
    lt_min (by positivity) (div_pos (by linarith) (by norm_num)))
  obtain ⟨hl1,hl2⟩ := le_min_iff.mp hl
  have hd := disp_scan q hg s l ha hmin hε (by linarith) j
  let Q := i.scan q g l
  apply (triangle _ (Q ⊗ₛ H j) _).trans
  apply (add_le_add le_rfl (triangle _ ((d.pad p).tug (H j) q (s ∘ g) Q) _)).trans
  change (Q ⊗ₛ H j).d ((Q ⊗ₛ H j).mv ((d.pad p).lever q (s ∘ g))) ≤ ε/2 at hd
  rw [show (fun x => s (g x)) = s ∘ g by rfl, tug, tug, d_mv, d_tensL, d_tensL, d_comm Q P]
  have hq := i.err_dist q hg P Q
  change i.err q g Q ≤ ε/4 at hl1
  linarith
end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
