/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Shadow
public import OAI.NumberTheory.RankCircuits.Assembly.Maps
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κC' : HX.Sig G} {C' : HX G κC'} {X : C.Obj} {Y : C'.Obj}

lemma tails_zero (A B : X.Flag) :
    A.ntail B 0 ^ 2 + B.ntail A 0 ^ 2 = A.nd B ^ 2 := by
  simpa only [neg_zero,Pt.shift_zero] using! A.unitPt.tail_sum B.unitPt 0

/-- Normalized-tail control by finite factors. -/
def Gentle (f : CutMap X Y) : Prop :=
  ∀ (A B : X.Flag) t, (f.map A).ntail (f.map B) t ≼ A.ntail B t

variable {f : CutMap X Y}
variable {S : Focus X.unitView} {T : Focus Y.unitView}

lemma Gentle.dist (g : Gentle f) (A B : X.Flag) :
    (f.map A).nd (f.map B) ≼ A.nd B := by
  trop [tails_zero A B, tails_zero (f.map A) (f.map B), g A B 0, g B A 0]

lemma Gentle.uiTail (g : Gentle f) {A B} (h : Pt.UITail (Flag.unitPt A) (Flag.unitPt B)) :
    (f.map A).unitPt.UITail (f.map B).unitPt := by
  intro t p l; trop [h p l, g A B (-t)]

lemma Gentle.ui (g : Gentle f) {A B} (h : Pt.UI (Flag.unitPt A) (Flag.unitPt B)) :
    (f.map A).unitPt.UI (f.map B).unitPt := ⟨g.uiTail h.pos, g.uiTail h.neg⟩

/-- Induced map on tangents at S,T. -/
structure Carries (f : CutMap X Y) {S : Focus X.unitView} {T : Focus Y.unitView}
    (F : S.Tang → T.Tang) : Prop where
  zero : F 0 = 0
  seen {x : S.Tang} {A : X.Flag} : x.Seen A.unitPt → (F x).Seen (f.map A).unitPt

lemma Gentle.carry (g : Gentle f) {A : X.Flag} (s : (0:S.Tang).Seen A.unitPt)
    (t : (0:T.Tang).Seen (f.map A).unitPt) :
    ∃ F : S.Tang → T.Tang, Carries f F := by
  have ex (x : S.Tang) : ∃ y : T.Tang, ∀ B : X.Flag, x.Seen B.unitPt → y.Seen (f.map B).unitPt := by
    obtain ⟨B,b⟩ := Car.flag_of_tang x
    have h := T.seen_proj ((g.ui (b.ui₂ s)).trans t.ui)
    exact ⟨_,fun K k => h.of_tiny (by trop [g.dist K B,k.tiny b])⟩
  choose F h using ex
  exact ⟨F,(h 0 A s).unique t,fun k => h _ _ k⟩

variable {F : S.Tang → T.Tang}

lemma Carries.add (h : Carries f F) (x) (t : ℝ) :
    F (shift x t) = shift (F x) t := by
  obtain ⟨A,a⟩ := Car.flag_of_tang x
  have k := h.seen (A := A.shift (std t) (by trop)) (x := shift x t)
    (by rw [A.unitPt_shift,G.res_std]; exact a.shift t)
  rw [f.map_shift,Flag.unitPt_shift,G.res_std] at k
  exact k.unique ((h.seen a).shift t)

lemma le_of_seen {x y : S.Tang} {A B : X.Flag}
    (a : x.Seen A.unitPt) (b : y.Seen B.unitPt) (l : A ≤ B) : x ≤ y := by
  rw [← sup_eq_right]
  have h := a.sup b
  rw [← A.unitPt_sup, sup_eq_right.mpr l] at h
  exact h.unique b

lemma Carries.mono (h : Carries f F) : Monotone F := by
  intro x y l
  obtain ⟨A,a⟩ := Car.flag_of_tang x
  obtain ⟨B,b⟩ := Car.flag_of_tang y
  have k := a.sup b
  rw [sup_eq_right.mpr l,← A.unitPt_sup] at k
  exact le_of_seen (h.seen a) (h.seen k) (f.map_mono le_sup_left)

section Epi
variable {Y : C.Obj} {u : X ⟶ₕ Y} (e : u.Surjective)

lemma push_owe (A B : X.Flag) (t : G.R) :
    (e.push A).owe (e.push B) t ≤ A.owe B t := by
  rw [Flag.owe_eq_val,Flag.owe_eq_val,← e.push_shift]
  exact e.over_push_le ..

lemma push_tail (A B : X.Flag) (t : G.R) :
    (e.push A).tail (e.push B) t ≤ A.tail B t :=
  Pt.tail_le_of_owe_le _ _ _ _ _ fun _ _ => push_owe e ..

lemma push_d (A B : X.Flag) :
    (e.push A).d (e.push B) ≤ A.d B :=
  Pt.d_le_of_owe_le _ _ _ _ (fun _ _ => push_owe e ..) (fun _ _ => push_owe e ..)

lemma push_gentle (vol : X.volumeUnit ≼ Y.volumeUnit) : Gentle e.cutMap := by
  intro A B t
  change (e.push A).ntail (e.push B) t ≼ _
  trop [A.ntail_sq B t,(e.push A).ntail_sq (e.push B) t,X.volumeUnit_pos,Y.volumeUnit_pos,
    push_tail e A B t]

lemma push_seg (A B : X.Flag) (t : ℝˢ) :
    e.push (A.seg B t) ≤ (e.push A).seg (e.push B) t := by
  unfold Flag.seg
  rw [← e.push_scale A,← e.push_scale B]
  exact e.push_add_le _ _

lemma Carries.lax {T : Focus Y.unitView} {F : S.Tang → T.Tang}
    (h : Carries e.cutMap F) : Lax F where
  zero := h.zero
  sup x y := by
    obtain ⟨A,a⟩ := Car.flag_of_tang x
    obtain ⟨B,b⟩ := Car.flag_of_tang y
    have k := a.sup b
    rw [← A.unitPt_sup] at k
    have r : (F (x ⊔ y)).Seen (e.push (A ⊔ B)).unitPt := h.seen k
    rw [e.push_sup,Flag.unitPt_sup] at r
    exact r.unique ((h.seen a).sup (h.seen b))
  add := h.add
  segment x y t _ := by
    obtain ⟨A,a⟩ := Car.flag_of_tang x
    obtain ⟨B,b⟩ := Car.flag_of_tang y
    refine le_of_seen ?_ ?_ (push_seg e A B (std t))
    · exact h.seen (by rw [A.unitPt_seg B (by trop),G.res_std]; exact a.seg b t)
    · rw [Flag.unitPt_seg _ _ (by trop),G.res_std]
      exact (h.seen a).seg (h.seen b) t


end Epi
