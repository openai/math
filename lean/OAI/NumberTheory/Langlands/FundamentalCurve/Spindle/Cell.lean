module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tab
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rect
import OAI.NumberTheory.Langlands.RelA.Rank

/-!
# Two presentations of a cell

A lex cell contains the relation of the corresponding box cell.
It has bigger interval endpoints in the sheet, but this enlargement is
a degree-flat modular diamond.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X Y Z W : C} {s : Sheet S X} {t : Sheet S Z}
variable {R R' : RelA X Y} {T : RelA Z W}

/-- Interval cell with a relation identifying it to an output subobject. -/
structure Cell (s : Sheet S X) (R : RelA X Y) : Prop where
  lo : s.reg R.ker
  hi : s.reg R.dom
  single : R.mulVal = ⊥

def feeCell (s : Sheet S X) (R : RelA X Y) (K : Sb Y) :=
  s.g (R.pull K) - s.g R.ker

def sumCell (s : Sheet S X) (R : RelA X Y) :=
  s.g R.dom - s.g R.ker

/-- Diamond criterion. -/
structure ContainsCell (s : Sheet S X) (R' R : RelA X Y) : Prop where
  large : Cell s R'
  small : Cell s R
  le : R ≤ R'
  range : R.range = R'.range
  sum : sumCell s R = sumCell s R'

namespace ContainsCell

variable (h : ContainsCell s R' R)
include h

lemma intr (K : Sb Y) :
    R.pull K = R.dom ⊓ R'.pull K := by
  apply le_antisymm
  · rintro _ ⟨y,hy,e⟩
    exact ⟨⟨y,e⟩,⟨y,hy,h.le e⟩⟩
  rintro _ ⟨⟨y,e⟩,⟨z,hz,f⟩⟩
  obtain rfl := R'.eq_of_mulVal_bot h.large.single (h.le e) f
  exact ⟨_,hz,e⟩

lemma exte (K : Sb Y) :
    R.pull K ⊔ R'.ker = R'.pull K := by
  apply le_antisymm
  · rw [h.intr]
    exact sup_le inf_le_right (R'.flip.mulVal_le_push K)
  rintro x ⟨y,hy,e⟩
  obtain ⟨z,hz⟩ := h.range.ge (show y ∈ R'.range from ⟨x,e⟩)
  exact ⟨z, ⟨y,hy,hz⟩, _, R'.sub_mem_ker e (h.le hz), add_sub_cancel ..⟩

lemma inf : R.dom ⊓ R'.ker = R.ker := by simpa using (h.intr ⊥).symm
lemma sup : R.dom ⊔ R'.ker = R'.dom := by simpa using h.exte ⊤

end ContainsCell

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

namespace ContainsCell

variable (h : ContainsCell s R' R) (hs : Board s)
include h hs

lemma reg (K : Sb Y) :
    s.reg (R.pull K) ↔ s.reg (R'.pull K) := by
  constructor
  · intro hx
    rw [← h.exte]
    exact bSup hx h.large.lo
  · rw [h.intr]
    exact hs.inf h.small.hi

lemma fee {K : Sb Y} (hx : s.reg (R.pull K)) :
    feeCell s R K = feeCell s R' K := by
  rw [feeCell,feeCell, ← h.inf, ← h.exte]
  apply hs.diamond h.small.hi h.large.lo _ hx
  · rw [h.inf]; exact R.flip.mulVal_le_push _
  · exact R.flip.push_le_range _
  · rw [h.inf, h.sup]; exact h.sum

end ContainsCell

namespace Cell

omit [Abel N] [Measured N] [TensorMeasured C] [Booth S] in
lemma size (r : Cell s R) : rk R.dom - rk R.ker = rk R.range := by
  have h := R.rank_eq_dom (len C)
  rw [RelA.rank,r.single,Length.sb_bot,sub_zero] at h
  exact h.symm

variable (hs : Board s) (ht : Board t)

include ht in
lemma lex (r : Cell s R) (u : Cell t T) :
    Cell (s.tensor t) (lexCell R T) where
  lo := by rw [lexCell.ker]; exact bStrip ht r.lo r.hi u.lo
  hi := by rw [lexCell.dom]; exact bStrip ht r.lo r.hi u.hi
  single := lexCell.mulVal r.single u.single

include hs ht in
lemma sumLex (r : Cell s R) (u : Cell t T) :
    sumCell (s.tensor t) (lexCell R T) =
      Matrix.fromBlocks (rk T.range • sumCell s R) 0 0
        (rk R.range • sumCell t T) := by
  rw [sumCell, lexCell.dom, lexCell.ker, ← r.size, ← u.size]
  exact hs.diffStrip ht r.lo r.hi u.lo u.hi (R.ker_le_dom) (T.ker_le_dom)

variable {p : Tab X Y} {q : Tab Z W}

lemma box (r : Cell s p.rel) (u : Cell t q.rel) :
    Cell (s.tensor t) (p.tensor q).rel where
  lo := by rw [Tab.tensor_ker]; exact bFace r.lo r.hi u.lo u.hi
  hi := by rw [Tab.tensor_dom]; exact bTensor r.hi u.hi
  single := bot_unique ((RelA.mulVal_mono (p.tensor_le q)).trans
    (lexCell.mulVal r.single u.single).le)

include hs ht in
lemma sumBox (r : Cell s p.rel) (u : Cell t q.rel) :
    sumCell (s.tensor t) (p.tensor q).rel =
      Matrix.fromBlocks (rk q.rel.range • sumCell s p.rel) 0 0
        (rk p.rel.range • sumCell t q.rel) := by
  rw [sumCell, Tab.tensor_dom, Tab.tensor_ker, ← r.size, ← u.size]
  exact hs.diffFace ht r.lo r.hi u.lo u.hi (p.rel.ker_le_dom) (q.rel.ker_le_dom)

end Cell

lemma ContainsCell.tensor (hs : Board s) (ht : Board t)
    {p : Tab X Y} {q : Tab Z W}
    (r : ContainsCell s R p.rel) (u : ContainsCell t T q.rel) :
    ContainsCell (s.tensor t) (lexCell R T) (p.tensor q).rel where
  large := r.large.lex ht u.large
  small := r.small.box u.small
  le := (p.tensor_le q).trans (lexCell.mono r.le u.le)
  range := by rw [Tab.tensor_range, lexCell.range r.large.single u.large.single, r.range,u.range]
  sum := by
    rw [r.small.sumBox hs ht u.small, r.large.sumLex hs ht u.large,
      r.sum, u.sum, r.range, u.range]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
