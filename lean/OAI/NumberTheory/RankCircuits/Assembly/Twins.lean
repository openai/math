/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.DuoGrade
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

set_option synthInstance.maxSize 4096


/-- Raw flags carried to an approximate direct sum by k. -/
structure Twins (g : Scale) (k : X ≃ₕ (Y ×ₕ Z)) (A : X.Flag) (B : Y.Flag) (D : Z.Flag) :
    Prop where
  selfFits : A.Fits g
  leftFits : B.Fits g
  rightFits : D.Fits g
  error : (k.move A).d₁ (B.prod D) ≺ₐ[G.res g.v] 1

namespace Twins

variable {k : X ≃ₕ (Y ×ₕ Z)} {A A' : X.Flag} {B B' : Y.Flag} {D D' : Z.Flag}
variable (p : Twins g k A B D) (q : Twins g k A' B' D')
include p q

theorem sup : Twins g k (A ⊔ A') (B ⊔ B') (D ⊔ D') where
  selfFits := p.selfFits.sup q.selfFits
  leftFits := p.leftFits.sup q.leftFits
  rightFits := p.rightFits.sup q.rightFits
  error := by
    rw [k.move_sup,← sup_prod]
    have n : 0 ≤ (k.move A ⊔ k.move A').d₁ (B.prod D ⊔ B'.prod D') := d₁_nonneg ..
    trop [p.error,q.error,(k.move A).d₁_sup_sup (B.prod D) (k.move A') (B'.prod D')]

omit q in
theorem shift {x : ℝˢ} (m : g.Mod x) {h : G.Mod x} :
    Twins g k (A.shift x h) (B.shift x h) (D.shift x h) where
  selfFits := p.selfFits.shift m
  leftFits := p.leftFits.shift m
  rightFits := p.rightFits.shift m
  error := by rw [k.move_shift,← shift_prod,d₁_shift]; exact p.error


theorem pair (hg : g ≤ G) : A.pair A' =ₐ[G.res g.v] B.pair B' + D.pair D' := by
  have t (x y z : (Y ×ₕ Z).Flag) (h : x.d₁ y ≺ₐ[G.res g.v] 1) (f : z.Fits g) :
      x.pair z =ₐ[G.res g.v] y.pair z := by
    obtain ⟨b,m,c⟩ := f
    have m' : G.res b ≼ₐ[G.res g.v] 1 := by rtrop only [hg,m]
    trop only [m',h,c.pair_lip x y (by trop)]
  rw [← k.pair_move, ← pair_prod]
  apply (t _ _ _ p.error (q.selfFits.map k.cutMap)).trans
  rw [pair_comm, pair_comm (B.prod D)]
  exact t _ _ _ q.error (p.leftFits.prod p.rightFits)

theorem squared (hg : g ≤ G) :
    A.d A'^2 =ₐ[G.res g.v] B.d B'^2 + D.d D'^2 := by
  rw [d_sq_pair,d_sq_pair,d_sq_pair]
  trop only [p.pair p hg,p.pair q hg,q.pair q hg]

theorem tails (hg : g ≤ G) (a : G.R) (ma : g.Mod a.val) :
    A.tail A' a^2 =ₐ[G.res g.v] B.tail B' a^2 + D.tail D' a^2 := by
  rw [tail_eq_val,tail_eq_val,tail_eq_val]
  exact ((p.shift ma).sup q).squared q hg


theorem taxicab : A.d₁ A' =ₐ[G.res g.v] B.d₁ B' + D.d₁ D' := by
  have t (x y z : (Y ×ₕ Z).Flag) (h : x.d₁ y ≺ₐ[G.res g.v] 1) :
      x.d₁ z =ₐ[G.res g.v] y.d₁ z := by
    trop only [h,x.d₁_triangle y z,y.d₁_triangle x z,y.d₁_comm x]
  rw [← k.d₁_move,← d₁_prod]
  apply (t _ _ _ p.error).trans
  rw [d₁_comm,d₁_comm (B.prod D)]
  exact t _ _ _ q.error

omit q in
theorem move {f : X.Aut} {l : Y.Aut} {r : Z.Aut}
    (h : k.comp f.hom = (l.prod r.hom).comp k.hom) :
    Twins g k (f.move A) (l.move B) (r.move D) := by
  refine ⟨p.selfFits.map f.cutMap, p.leftFits.map l.cutMap, p.rightFits.map r.cutMap,?_⟩
  let i := k.symm.trans (f.trans k)
  have w : i.hom = l.prod r.hom := by
    simp only [i,Iso.hom_trans,h,Hom.comp_assoc]
    ext <;> simp
  have m : i.move (B.prod D) = (l.move B).prod (r.move D) := by
    ext1
    simp only [Iso.cut_move,cut_prod,w]
    ext x
    simp only [Sub.mem_prod,Hom.mem_image]
    constructor
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨⟨_,a,by simp⟩,⟨_,b,by simp⟩⟩
    · rintro ⟨⟨y,a,e⟩,⟨z,b,d⟩⟩

      exact ⟨y.pair z, by simp [a,b], by simp [e,d]⟩
  rw [← m,show k.move (f.move A) = i.move (k.move A) by simp [i],i.d₁_move]
  exact p.error

omit p q in
private theorem trace {U V : X.Flag} (hg : g ≤ G) (u : U.Fits g) (v : V.Fits g)
    (h : ∀ t, (U.cut t).dim =ₐ[G.res g.v] (V.cut t).dim) :
    U.tr =ₐ[G.res g.v] V.tr := by
  layer t ht
  by_cases m : g.Mod t
  · exact Or.inr ⟨by trop only [h t],by rtrop⟩
  · left
    obtain ⟨a,m₁,b₁⟩ := u
    obtain ⟨b,m₂,b₂⟩ := v
    rcases le_total t 0 with n|n
    · rw [b₁.low (by trop),b₂.low (by trop)]
    · rw [b₁.high (by trop),b₂.high (by trop)]

omit p q in
theorem forge (hg : g ≤ G) (f₀ : A.Fits g) (f₁ : B.Fits g) (f₂ : D.Fits g)
    (j : k.move A ≤ B.prod D)
    (h : ∀ t, (A.cut t).dim =ₐ[G.res g.v] (B.cut t).dim + (D.cut t).dim) :
    Twins g k A B D := by
  refine ⟨f₀,f₁,f₂,?_⟩
  rw [d₁_of_le j]
  apply AlmostEq.symm
  refine trace hg (f₀.map k.cutMap) (f₁.prod f₂) ?_
  intro t
  rw [k.cut_move,k.dim_image,cut_prod,Sub.dim_prod]
  exact h t
