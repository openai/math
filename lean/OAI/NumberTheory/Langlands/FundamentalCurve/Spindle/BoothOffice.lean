module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellRoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeEcho

/-!
# Interval prices and a spectator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X Y : C} {s : Sheet S X} {t : Sheet S Y}
variable {a b : Sb X} {c d : Sb Y} (h : a ≤ b) (k : c ≤ d)

def shelf (s : Sheet S X) (h : a ≤ b) (Z : M.Sq s.slot) : Office (RankIcc h) where
  reg v := s.reg v.val
  d v := M.eval (s.g v.val) Z - M.eval (s.g a) Z

variable [Measured C]

omit [Tensor C] in
lemma interval_link {f : Mor X Y} (hf : f.Monic)
    (l : f.push a = c) (u : f.push b = d)
    (p : Office (RankIcc h)) (q : Office (RankIcc k))
    (eq : ∀ x y, f.push (RankIcc.val x) = y.val →
      (q.reg y ↔ p.reg x) ∧ (p.reg x → q.d y = p.d x)) :
    ∃ F, p.Link q F ∧ ∀ x, f.push (RankIcc.val x) = (F x).val := by
  subst c d
  let F (x : RankIcc h) : RankIcc k :=
    ⟨_,f.push_mono x.lower,f.push_mono x.upper⟩
  refine ⟨F, ⟨?_,fun {_ _} => hf.push_le_push,?_,
    fun x => (eq x _ rfl).1,fun x => (eq x _ rfl).2⟩,fun _ => rfl⟩
  · intro y
    have e : f.push (f.pull y.val) = y.val := by
      rw [Mor.push_pull, inf_eq_left.mpr (y.upper.trans (f.push_le_range _))]
    exact ⟨⟨_,hf.push_le_push.mp (e.symm ▸ y.lower),
      hf.push_le_push.mp (e.symm ▸ y.upper)⟩, RankIcc.ext e⟩
  · intro x; simp [F, RankIcc.rk_eq, Sb.rk_eq,(len C).sb_push_monic hf]

lemma Board.call (hs : Board s)
    {A B} (l : s.inc.push a = A) (u : s.inc.push b = B) (k : A ≤ B)
    (Z) (t) :
    (shelf s h Z).call [] t = S.call Z k [] t := by
  obtain ⟨_, p,_⟩ := interval_link h k hs.monic l u (shelf s h Z) (roomPrice k Z)
    (fun x y e => by
      simp [shelf,roomPrice, Sheet.reg, Sheet.g, e, l, Stage.d])
  exact (p.simpleCall t).symm

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

set_option backward.isDefEq.respectTransparency.types false in
lemma shelf_spectator (hs : Board s) (ht : Board t)
    (ha : s.reg a) (hb : s.reg b)
    (ne : Nonempty s.w.pos) {Z} (hz : M.PSD Z)
    (r) :
    (shelf (s.tensor t) (Sb.tensor_mono h (le_refl ⊤))
      (Matrix.fromBlocks Z 0 0 0)).call [] r =
      (shelf s h Z).call [] r * len C Y := by
  let l := s.inc.push_mono h
  let k := t.inc.push_mono (show (⊥ : Sb Y) ≤ ⊤ from bot_le)
  let p := S.cells s.w t.w s.E t.E
  rw [Board.call h hs rfl rfl l,
    Board.call _ (hs.tensor ht) _ _ (p.cell_le l k)]
  · have hb0 := bBot t
    have e := Booth.stable.call_left ha hb hb0 ht.top l k ne hz [] (by simp) r
    simp only [ht.rkPush,Sb.rk_top,Sb.rk_bot,sub_zero] at e
    exact e
  · simp [pushBoard,p,Stage.cells_rect]
  · exact (pushBoard ..).trans (S.cells_rect _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
