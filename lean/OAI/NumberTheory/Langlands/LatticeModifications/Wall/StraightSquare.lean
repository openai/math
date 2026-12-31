module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Together
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Window.Square

/-!
# Squares along an arrow and width inclusion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Lamp Mint

namespace Lamp

open Lab

variable {R : Roster} {S : Shape R} {σ τ : Type} [Finite σ]
  {P : Counter S σ} {Q : Counter S τ}
  {g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)} {t : P.M.Transplant Q.M}

lemma straight_tunnel
    (hg : ∀ {w}, 0 ≤ w → 0 ≤ rx g w) (h : t.OK)
    (k : ∀ w, Q.L (rx g w) = EPicR.pull t.map (P.L w)) :
    (⟨g,t.fee⟩ : P.Map Q).Tunnel t.map.roof where
  zar _ _ := .of_forall fun _ => ⟨_,rfl⟩
  nonneg := hg
  rational := h.rational
  eff := h.eff
  scalar := h.scalar
  supp {d} hd := by
    have e : ptMap (𝟙 Q.M.special.space) = id := funext ptMap_id
    simp only [GD.Map.roof, e, Set.preimage_id]
    exact h.supp hd
  cl d := (congrArg _ (h.cl d)).trans (EPicR.pull_comp _ t.map _).symm
  hor w := (congrArg _ (k w)).trans (EPicR.pull_comp _ t.map _).symm

lemma straight_square
    (hg : ∀ {w}, 0 ≤ w → 0 ≤ rx g w) (h : t.OK)
    (k : ∀ w, Q.L (rx g w) = EPicR.pull t.map (P.L w))
    {N N' : Node R.k} {u : N'.Map N}
    {w : Window N P} {z : Window N' Q}
    (e : Together (t.map.trans w.map) (z.map.trans u.map)) :
    w.Square z u.roof ⟨g,t.fee⟩ := by
  let φ := t.map.roof.forget
  refine ⟨_,straight_tunnel hg h k,z.f,(φ.trans z.map).lift z.f rfl, ⟨.ofEq rfl rfl⟩, ?_⟩
  have m := e.symm.pre φ
  exact ⟨.ofEq m.obj m.arr⟩

end Lamp

namespace Ordnance.Edition

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {O P : Layer S} {X : A.Cell O} {Y : A.Cell P}
  {σ τ : Type} [Finite σ]
  {E : A.Edition σ} {F : A.Edition τ}
  (b : A.Body) (v : E.Valid)

include b v in
lemma Into.token_square {N N' : Node R.k} {u : N'.Map N} {g} (i : E.Into F g)
    (x : E.ok X) (y : F.ok Y) (a : X.Arrow Y)
    {w : Window N (E.q X)} {z : Window N' (F.q Y)}
    (e : Together (a.transplant.map.trans w.map) (z.map.trans u.map)) :
    w.Square z u.roof (E.token F g a) :=
  straight_square i.nonneg (b.ok a) (i.token_price v x y a) e

end Ordnance.Edition

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
