module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellRoom

/-!
# The spectator calculation on individual cells

Working solely with regular cuts and relative suprema, interval
on cell output with bonus prices. Cylinders for lexicographic product
cells. Via the box comparison this reduces to spectator stability in
room intervals.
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
variable {R : RelA X Y} {T : RelA Z W}
variable {D : Sb Y} {E : Sb W} {F : Sb (Y ⊗ₒ W)}

def Belt.cyl (h : D.tensor E = F) (x : Belt D) : Belt F :=
  ⟨x.val.tensor E, bot_le,(Sb.tensor_mono x.upper le_rfl).trans h.le⟩

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

omit [Tensor C] [Measured C] [TensorMeasured C] in
lemma pull_to_dom (R : RelA X Y) :
    R.pull R.range = R.dom := by
  simpa [sup_eq_left.mpr R.ker_le_dom] using R.pull_push ⊤

private lemma Cell.shares (hs : Board s) (ht : Board t)
    (r : Cell s R) (u : Cell t T) :
    ∃ B, ContainsCell (s.tensor t) (lexCell R T) B ∧
      B.dom = R.dom.tensor T.dom ∧ B.ker = face R.ker R.dom T.ker T.dom ∧
      ∀ K ≤ R.range,
        B.pull (K.tensor T.range) = face (R.pull K) R.dom T.ker T.dom := by
  let B := ((Tab.of R).tensor (Tab.of T)).rel
  have c : ContainsCell (s.tensor t) (lexCell R T) B := by
    apply ContainsCell.tensor hs ht
    · rw [Tab.rel_of]; exact ⟨r,r,le_rfl,rfl,rfl⟩
    · rw [Tab.rel_of]; exact ⟨u,u,le_rfl,rfl,rfl⟩
  have d : B.dom = R.dom.tensor T.dom := by simp [B,Tab.tensor_dom]
  have e : B.ker = face R.ker R.dom T.ker T.dom := by simp [B,Tab.tensor_ker,face]
  refine ⟨B,c,d,e, fun K hk => ?_⟩
  have le₀ : (R.pull K).tensor T.dom ≤ B.dom :=
    d.ge.trans' (Sb.tensor_mono (R.flip.push_le_range _) le_rfl)
  have le₁ : R.ker.tensor T.dom ≤ (R.pull K).tensor T.dom :=
    Sb.tensor_mono (R.flip.mulVal_le_push _) le_rfl
  rw [c.intr, lexCell.pull r.single u.single hk le_rfl, pull_to_dom,
    inf_comm, sup_inf_assoc_of_le _ le₀, inf_comm, c.inf, e, face, ← sup_assoc,
    sup_eq_left.mpr le₁]
  rfl

namespace Cell

lemma cyl (hs : Board s) (ht : Board t)
    (r : Cell s R) (u : Cell t T)
    {K : Sb Y} (le : K ≤ R.range) (hk : s.reg (R.pull K)) :
    (s.tensor t).reg ((lexCell R T).pull (K.tensor T.range)) ∧
    feeCell (s.tensor t) (lexCell R T) (K.tensor T.range) =
      Matrix.fromBlocks (rk T.range • feeCell s R K) 0 0 (rk K • sumCell t T) := by
  obtain ⟨B,c,_,e,p⟩ := shares hs ht r u
  have reg : (s.tensor t).reg (B.pull (K.tensor T.range)) := by
    rw [p K le]; exact bFace hk r.hi u.lo u.hi
  refine ⟨(c.reg (hs.tensor ht) _).mp reg, ?_⟩
  rw [← c.fee (hs.tensor ht) reg, feeCell,e,p K le]
  have k := Belt.size r.single rfl (show Belt R.range from ⟨K,bot_le,le⟩)
  rw [Belt.ranks] at k
  change rk (R.pull K) - rk R.ker = rk K at k
  rw [← k, ← u.size, feeCell, sumCell, ← hs.diffFace ht r.lo hk u.lo u.hi
    (R.flip.mulVal_le_push _) T.ker_le_dom]
  have h := R.flip.push_le_range K
  unfold face
  rw [bStripe hk r.hi u.lo u.hi h T.ker_le_dom,
    bStripe r.lo r.hi u.lo u.hi R.ker_le_dom T.ker_le_dom,
    bStripe r.lo hk u.lo u.hi (R.flip.mulVal_le_push _) T.ker_le_dom]
  abel

set_option backward.isDefEq.respectTransparency.types false in
lemma call_cyl (hs : Board s) (ht : Board t)
    (r : Cell s R) (u : Cell t T) (hw : Nonempty s.slot)
    (rd : R.range = D) (te : T.range = E) (eq : D.tensor E = F)
    {P : M.Sq s.slot} (hp : M.PSD P)
    (J : CutTilt (Belt D)) (hJ : J.Uses (cellPrice s R D P).reg) (z : ℝ) :
    (cellPrice (s.tensor t) (lexCell R T) F (Matrix.fromBlocks P 0 0 0)).call
        (J.refMap (Belt.cyl eq)) z =
      (cellPrice s R D P).call J z * rk E := by
  subst D E F
  obtain ⟨B,c,d,e,p⟩ := shares hs ht r u
  let l := s.inc.push_mono R.ker_le_dom
  let m := t.inc.push_mono T.ker_le_dom
  let pair := S.cells s.w t.w s.E t.E
  have hrect (a b c d) :
      (s.tensor t).inc.push (face a b c d) =
      pair.rect (s.inc.push a) (t.inc.push d) ⊔ pair.rect (s.inc.push b) (t.inc.push c) := by
    rw [face, Mor.push_sup, pushBoard, pushBoard]
    simp only [pair,S.cells_rect]
    rfl
  let Q : M.Sq (s.tensor t).slot := Matrix.fromBlocks P 0 0 0
  obtain ⟨f,hf,fval⟩ := r.room hs rfl P
  obtain ⟨g,hg,gval⟩ := c.room (hs.tensor ht) (lexCell.range r.single u.single)
    (by rw [e,hrect]) (by rw [d,pushBoard]; exact (S.cells_rect ..).symm)
    (pair.cell_le l m) Q
  have sq : g ∘ (Belt.cyl (rfl : R.range.tensor T.range = _)) =
      (pair.slice l m).left ∘ f := by
    funext x
    apply RankIcc.ext
    simp only [Function.comp_apply,gval,Belt.cyl,p _ x.upper,hrect,
      pair.val_left_slice,fval]
  have rk' : rk T.range = rk (t.inc.push T.dom) - rk (t.inc.push T.ker) := by
    rw [ht.rkPush,ht.rkPush,u.size]
  rw [← hg.call, ← CutTilt.refMap_comp, sq, ← hf.call, rk']
  erw [J.refMap_comp (pair.slice l m).left f]
  exact Booth.stable.call_left r.lo r.hi u.lo u.hi l m hw hp _ ((hf.uses J).mpr hJ) z

end Cell
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
