module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm

/-!
# # Hoisting a palette probe via Palm
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Mint Lamp

namespace Channel

variable {R : Roster} [ReelBase R] {S S' : Shape R} {D : Setting R}
  {a b : ℕ} {q p : Eon} {lo : q.Valid S' a} {hi : p.Valid S b} {i : R.I}
  {A : Space R.k} {G : GD A} {n : ℕ} {r : Reed S}
  (C : Channel G r S' n) (le : (q.l : ℕ∞) ≤ n)
  (m : r.Map (hi.reed i Unit))

def high := (hi.node i Unit).fromOver (C.upper.trans m.eqv.map)

def target {l : ℕ∞} (le : l ≤ n) := C.lower.trans (S'.forgetMap le)

def Handy (lo : q.Valid S' a) (hi : p.Valid S b) (i : R.I)
    (dot : Bows S S') (δ : ℤ) : Prop :=
  ∀ m : r.Map (hi.reed i Unit),
    Nonempty (lo.Palm hi i dot δ (C.high m) (C.target le))

lemma palm_hoist [Subsingleton R.I] [GlowAPI R] [DarkAPI R]
    {dot : Bows S S'} {δ : ℤ} (h : C.Handy le lo hi i dot δ)
    {x y : D.Dye Unit} (hx : lo.Clear x) (hy : hi.Clear y)
    (e : y.Reads 1 δ some x (R.keystone q.t))
    (s : Scan D r) (read : m.Reads s (hi.light i y)) :
    Nonempty (Hoist C dot s (lo.light i x)) := by
  obtain ⟨P⟩ := h m
  refine ⟨le,P.low.f,P.low.map,P.over,?_,?_⟩
  · intro B z
    have w := congrArg (fun f => (f.app z).actor) P.arr
    exact (Actor.lower_refl _).symm.trans w
  intro K _ _ _ _ z u u' d met hit base
  have hit' : (C.high m).f.app z = (hi.light i y).pick u d :=
    (congrArg m.f.app hit).trans (read u d)
  have g := congrArg (fun f => f.app z) P.over
  have v : (C.lo ≫ S'.forget le).app z = (S'.forget le_top).app u'.x := by
    rw [comp_app,base,Shape.forget_forget]
  rcases met with ⟨B,B',hd,rfl,rfl⟩ | dark
  · have hb : B.low _ = (hi.ground i (C.high m)).app z := by
      rw [Eon.Valid.ground,comp_app,hit',Scan.base]
      rfl
    obtain ⟨link,sector⟩ := P.linked (Field.toIsField K) z v.symm hb hd
    rw [hit'] at link
    refine GlowAPI.transfer hx hy e link (g.trans v).symm ?_
    intro k
    rw [one_mul,Badge.sector_smul,Badge.sector_smul,sector]
    omega
  · exact DarkAPI.unique dark (g.trans v) (Scan.base ..)

end Channel
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
