module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Spots
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Ink

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

lemma pattern_inj (b : SetFlat S) (h : Spots r.Y) :
    Function.Injective (b.pattern (D := D) (r := r)) := by
  intro q q' e
  have eq := diagram_eq
    (IsLocallyConstant.iff_isOpen_fiber.mpr (q.lc b.inspector))
    (IsLocallyConstant.iff_isOpen_fiber.mpr (q'.lc b.inspector))
    (fun _ => congrFun e _)
  have t : @q.pick = @q'.pick := by
    funext A i x d
    refine h.detect b x _ _ ?_
    intro P φ f j m
    rw [q.map,q'.map,m,q.shift,q'.shift,← q.map,← q'.map,eq]
  cases q; cases q'; cases t; rfl

namespace Ink
variable {b : SetFlat S} (c : Ink b D r)

structure Lives (x : Inspector S A) (z : D.Stone → r.Y A) : Prop where
  lc : IsLocallyConstant z
  on (P : Prism R.k) (φ : A ⟶ P.R) (f : b.H ⟶ P.R) (j : R.JAll)
    (m : x.map φ = j • b.inspector.map f) d :
      r.Y.map φ (z d) = r.Y.map f (c.σ (op j • d))

namespace Lives

variable {c} {x : Inspector S A} {z w : D.Stone → r.Y A}

lemma map (l : c.Lives x z) (g : A ⟶ B) : c.Lives (x.map g) (fun d => r.Y.map g (z d)) :=
  ⟨l.lc.comp _, fun P φ f j m d => by
    rw [← Space.map_comp]; exact l.on _ _ _ _ (by rwa [Inspector.map_comp]) _⟩

variable [PerfectRing A R.p]

lemma unique (l : c.Lives x z) (l' : c.Lives x w) (h : Spots r.Y) (d) :
    z d = w d :=
  h.detect b x _ _ (fun _ _ _ _ m => (l.on _ _ _ _ m d).trans (l'.on _ _ _ _ m d).symm)

lemma base (l : c.Lives x z) (h : Spots (S.atlas r.level)) (d) :
    r.base.app (z d) = (S.forget le_top).app x.x := by
  refine h.detect b x _ _ ?_
  intro P φ f j m
  rw [← r.base.naturality,l.on _ _ _ _ m,r.base.naturality,c.base]
  rw [← (S.forget _).naturality,← (S.forget _).naturality]
  exact congrArg _ (congrArg Inspector.x m).symm

lemma shift (k : R.JAll) (l : c.Lives x z) (l' : c.Lives (k • x) w)
    (h : Spots r.Y) (d) :
    w d = z (op k • d) := by
  refine h.detect b x _ _ ?_
  intro P φ f j m
  have m' : (k • x).map φ = (k*j) • b.inspector.map f := by
    rw [Inspector.map_smul,m,mul_smul]
  rw [l'.on _ _ _ _ m',l.on _ _ _ _ m,op_mul,mul_smul]

lemma act {a : S.Actor ⊤ A} (ha : a.Fits 0)
    (l : c.Lives x z) (l' : c.Lives (ha.actInspector x) w) (h : Spots r.Y) (d) :
    r.act.act (Actor.lower le_top a) (z d) (ha.lower _) = w d := by
  refine h.detect b x _ _ ?_
  intro P φ f₀ j m₀
  obtain ⟨Q,ψ,g,k,n⟩ := b.beam P ((ha.actInspector x).map φ)
  rw [← Inspector.map_comp] at n
  let t := φ ≫ ψ
  let f := f₀ ≫ ψ
  have m : x.map t = j • b.inspector.map f := by
    rw [Inspector.map_comp,m₀,Inspector.map_smul,← Inspector.map_comp]
  apply h.beam _ Q ψ
  erw [← Space.map_comp,← Space.map_comp,l'.on _ _ _ _ n,r.act.map_act]
  have nx := n
  rw [Inspector.map_actInspector,m,Inspector.act_smul_eq] at nx
  have matchEq :
      b.inspector.map g = (k⁻¹ * j) • (ha.map_zero t).actInspector (b.inspector.map f) := by
    rw [mul_smul,nx,inv_smul_smul]
  rw [c.overlap _ _ _ _ _ _ matchEq, ← mul_smul, ← op_mul, mul_inv_cancel_left]
  exact r.act.act_congr (Actor.lower_map ..).symm (l.on _ _ _ _ m d)

end Lives

lemma scan
    (h : Spots r.Y) (hb : Spots (S.atlas r.level))
    (all : ∀ {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A), ∃ z, c.Lives x z) :
    ∃ q : Scan D r, ∀ d, q.pick b.inspector d = c.σ d := by
  choose z l using @all
  refine ⟨⟨z,fun x d => (l x).base hb d,
    fun f x _ => ((l x).map f).unique (l _) h _,
    fun _ _ _ ha => Lives.act ha (l _) (l _) h _,
    fun _ _ k => Lives.shift k (l _) (l _) h _,
    fun x => (l x).lc.isOpen_fiber⟩, ?_⟩
  intro d
  refine h.detect b b.inspector _ _ (fun P φ _ _ _ => ?_)
  simpa only [op_one,one_smul] using
    (l b.inspector).on P φ φ 1 (one_smul ..).symm d

end Ink
end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
