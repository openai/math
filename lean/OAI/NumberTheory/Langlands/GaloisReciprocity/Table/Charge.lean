module
import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.PenLength
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Building span certificates in one chamber

Numerical part of overlap control and length bound for the table.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

theorem earn {F G : Score L} {a b : ℝ} {P : L}
    (h : P ≤ F.ge a) (h' : P ≤ G.ge b) : P ≤ (F + G).ge (a + b) := by
  rw [Score.ge_eq_iInf_gt]
  refine le_iInf₂ fun s hs => ?_
  rw [Score.gt_add]
  exact le_iSup₂_of_le (a,b) hs (le_inf h h')

/-- Charge cancellation on a cut. -/
theorem pay {B : Biscore L} {F : Score L} {a b : ℝ} {P : L}
    (h : P ≤ (F+B.pos).ge a) (h' : P ≤ B.neg.ge b) (hs : B.Respects F) :
    P ≤ F.ge (a+b) := by
  rw [Score.ge_eq]
  refine le_iInf₂ fun t ht => ?_
  apply le_trans _ (Biscore.splits_iff_proj.mp ((hs t).flip) b)
  apply le_inf _ h'
  refine (h.trans ((F+B.pos).ge_le_gt (show t-b<a by linarith))).trans ?_
  rw [Score.gt_add]
  refine iSup₂_le ?_
  rintro ⟨x,y⟩ (he : t-b < x+y)
  rcases le_or_gt t x with hx | hx
  · exact le_sup_of_le_left (inf_le_left.trans (F.ge_antitone hx))
  · exact le_sup_of_le_right (inf_le_right.trans (B.pos.ge_le_gt (show -b < y by linarith)))

variable {R : Type} [CommRing R] {k : ℕ} in
theorem disjoint_pivots (A : Submodule R (WX R k)) :
    Disjoint (A.map wav) (block {.z,.j}) := by
  refine (block_disjoint disjoint_compl_left).mono_left ?_
  rintro _ ⟨v,_,rfl⟩ i hi
  cases i <;> simp_all

variable {R : Type} [CommRing R] [Finite R] [Nontrivial R] {k : ℕ} in
@[simp] theorem len_pivots : spanLen (block {.z,.j} : Block R k) = 2 := by
  rw [block_insert, spanLen_sup (block_disjoint (by simp)), spanLen_axis, spanLen_axis]
  norm_num

namespace Chamber

variable {R : Type} [CommRing R] {k : ℕ}
variable (C : Chamber R k L) (q : ℝ)

/-- Charge with absolute slack d. -/
def hot (A : Block R k) (d : ℝ) := (C.X A).pos.ge (spanLen A * q - d)

def cold (A : Block R k) (d : ℝ) := (C.X A).neg.ge (-(spanLen A * q) - d)

/-- Pivot concentration. -/
def pivot (d : ℝ) : L :=
  ⨅ A, ⨅ (_ : A ≤ block {.z,.j}), C.hot q A d ⊓ C.cold q A d

/-- Dynamic tests plus concentration (without arbitrary offset). -/
def test (a : WX R k) (d : ℝ) : L :=
  C.pivot q d ⊓ (⨅ h, (C.D a 0 h).pos.ge (q-d))

variable {q} {d e : ℝ}

theorem pivot_hot {A} (h : A ≤ block {.z,.j}) : C.pivot q d ≤ C.hot q A d :=
  iInf₂_le_of_le A h inf_le_left

theorem pivot_cold {A} (h : A ≤ block {.z,.j}) : C.pivot q d ≤ C.cold q A d :=
  iInf₂_le_of_le A h inf_le_right

theorem test_pivot {a} : C.test q a d ≤ C.pivot q d := inf_le_left
theorem test_row {a} (h : Bool) : C.test q a d ≤ (C.D a 0 h).pos.ge (q-d) :=
  inf_le_right.trans (iInf_le _ h)

theorem hot_mono (h : d ≤ e) {A} : C.hot q A d ≤ C.hot q A e :=
  Score.ge_antitone _ (by gcongr)
theorem cold_mono (h : d ≤ e) {A} : C.cold q A d ≤ C.cold q A e :=
  Score.ge_antitone _ (by gcongr)

theorem pivot_mono (h : d ≤ e) : C.pivot q d ≤ C.pivot q e :=
  iInf₂_mono fun _ _ => inf_le_inf (C.hot_mono h) (C.cold_mono h)

theorem test_mono (h : d ≤ e) {a} : C.test q a d ≤ C.test q a e :=
  inf_le_inf (C.pivot_mono h) (iInf_mono fun _ => Score.ge_antitone _ (by gcongr))

namespace Sound

variable {C} {r : ℝ} {A B : Block R k}
variable (h : C.Sound r q)

include h

theorem pos_bot : (C.X ⊥).pos = 0 :=
  Bell.eq_zero (by simpa using (show Bell _ (spanLen _ * q) from h.X_bell ⊥))

theorem hot_bot : C.hot q ⊥ 0 = ⊤ := by simp [hot,h.pos_bot,Score.zero_def]

theorem pos_sup (hd : Disjoint A B) :
    (C.X (A ⊔ B)).pos = (C.X A).pos + (C.X B).pos := by
  rw [h.modular, hd.eq_bot, h.pos_bot, add_zero]

variable [Finite R] {P : L}

theorem hot_sup (hd : Disjoint A B) (ha : P ≤ C.hot q A d) (hb : P ≤ C.hot q B e) :
    P ≤ C.hot q (A ⊔ B) (d+e) := by
  rw [hot, h.pos_sup hd, spanLen_sup hd, add_mul, add_sub_add_comm]
  exact earn ha hb

/-- Add a generator after charging it in the presence of a pivot.
Used for both contrast overlaps and length accumulation. -/
theorem grow {i : Pen k} (hi : i ∈ ({.z,.j} : Set (Pen k)))
    {w : Ink R k} (ha : A ≤ block ({i} : Set (Pen k))ᶜ) (hw : w i = 0)
    {u : ℝ} (pa : P ≤ C.hot q A u)
    (pv : P ≤ C.hot q (R ∙ (nib i + w)) e) (pp : P ≤ C.pivot q d) :
    P ≤ C.hot q (A ⊔ R ∙ w) ((u + e) + 3*d) := by
  let T := A ⊔ R ∙ (nib i + w)
  let A' := A ⊔ R ∙ w
  let I : Block R k := block {i}
  have t : P ≤ C.hot q T (u+e) := by
    refine h.hot_sup (disjoint_span (i:=i) ?_ (by simp [hw])) pa pv
    exact fun _ hx => ha hx i (by simp)
  have ha' : A' ≤ block ({i} : Set (Pen k))ᶜ := by
    refine sup_le ha ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    simpa
  have i_le : I ≤ block {.z,.j} := block_mono (by simpa)
  have eq : T ⊔ I = A' ⊔ I := by
    dsimp [T,A',I]
    rw [sup_assoc, sup_assoc, span_pair_nib]

  have dis : Disjoint A' I :=
    (block_disjoint disjoint_compl_left).mono_left ha'
  have g := earn t (pp.trans (C.pivot_hot i_le))
  rw [h.modular, eq, h.pos_sup dis] at g
  have cold1 := pp.trans (C.pivot_cold (show T ⊓ I ≤ _ from inf_le_right.trans i_le))
  have g' := pay g cold1
    ((h.X_comm {i} inf_le_right ha').1.add ((h.block_comm inf_le_right).symm.1))
  have g'' := pay g' (pp.trans (C.pivot_cold i_le)) (h.X_comm _ le_rfl ha').1
  have en := spanLen_pair T I
  rw [eq, spanLen_sup dis] at en
  have en' : spanLen T = spanLen A' + spanLen (T ⊓ I) := by linarith
  rw [en'] at g''
  change P ≤ (C.X A').pos.ge _
  exact g''.trans (Score.ge_antitone _ (by linarith))

/-- Charge a difference from an overlap. -/
theorem overlap [Nontrivial R] (a b : WX R k) :
    C.test q a d ⊓ C.test q b d ≤ C.hot q (R ∙ wav (b-a)) (6*d) := by
  set P : L := _ ⊓ _
  have pa : P ≤ _ := inf_le_left
  have pb : P ≤ _ := inf_le_right
  have pp := pa.trans C.test_pivot
  have claim := earn
    (earn (pa.trans (C.test_row false)) (pb.trans (C.test_row true)))
    (pp.trans (C.pivot_cold (A:=block {.z}) (block_mono (by simp))))
  rw [h.contrast, spanLen_axis] at claim
  have pv : P ≤ C.hot q (R ∙ (nib .j + wav (b-a))) (3*d) := by
    rw [hot, spanLen_one (i:=.j) (by simp)]
    exact claim.trans (Score.ge_antitone _ (by linarith))
  have pbot : P ≤ C.hot q ⊥ 0 := by rw [h.hot_bot]; exact le_top
  have g := h.grow (by simp) bot_le (wav_j _) pbot pv pp
  rwa [bot_sup_eq, show 0+3*d+3*d = 6*d by ring] at g

theorem accumulate (pp : P ≤ C.pivot q d)
    (S : Finset (WX R k)) (hot : ∀ a ∈ S, P ≤ C.hot q (R ∙ (nib .z + wav a)) e) :
    P ≤ C.hot q ((Submodule.span R (S : Set _)).map wav) (S.card * (e + 3*d)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Submodule.span_empty,Submodule.map_bot,Finset.card_empty,
      Nat.cast_zero,zero_mul,h.hot_bot]
    exact le_top
  | @insert a S ha ih =>
    have i := ih (fun _ hx => hot _ (Finset.mem_insert_of_mem hx))
    rw [Finset.coe_insert,Submodule.span_insert,Submodule.map_sup,Submodule.map_span,
      Set.image_singleton, Finset.card_insert_of_notMem ha, Nat.cast_add_one,
      add_mul, one_mul, ← add_assoc, sup_comm]
    exact h.grow (by simp) (wav_map_le (Or.inl rfl) _) (wav_z a) i (hot _ (by simp)) pp

/-- Include both pivots to harvest rank cost. -/
theorem finish {A : Submodule R (WX R k)}
    (pp : P ≤ C.pivot q d) (ha : P ≤ C.hot q (A.map wav) e) :
    P ≤ C.hot q (A.map wav ⊔ block {.z,.j}) (e+d) := by
  exact h.hot_sup (disjoint_pivots _) ha (pp.trans (C.pivot_hot le_rfl))

/-- Charge visible after cutting by a hidden bin.
First intersect with H.ge t, then project to H ≤ t+w. -/
theorem window [Nontrivial R] (a : WX R k) (t w : ℝ) :
    ((C.test q a d ⊓ C.H.pos.ge t) ⊔ C.H.pos.gt (t+w)) ⊓ C.H.neg.ge (-(t+w)) ≤
      C.hot q (R ∙ (nib .z + wav a)) (d+w) := by
  have g := earn inf_le_right (inf_le_left.trans (C.test_row (q:=q) (a:=a) (d:=d) false))
    (F:=C.H.pos) (a:=t)
  rw [h.erase, show mark a 0 false = nib .z + wav a by simp [mark], add_comm C.H.pos] at g
  have hs := (h.H_comm (R ∙ (nib .z + wav a))).1
  have gp := (hs.add C.H.respects_pos).flip (t + (q-d))
  have e := Biscore.splits_iff_proj.mp gp (-(t+w))
  rw [neg_neg] at e
  rw [hot, spanLen_one (i:=.z) (by simp)]
  apply (pay ((inf_le_inf_right _ (sup_le_sup_right g _)).trans e) inf_le_right hs).trans
  exact Score.ge_antitone _ (by linarith)

end Sound
end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
