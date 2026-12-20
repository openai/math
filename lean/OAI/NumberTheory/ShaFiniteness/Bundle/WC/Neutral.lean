module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Rebate

/-! Neutral exactness. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


/-- Projection inequality in product coordinates. -/
theorem deg_le_split (Z : (A.obj ×ₒ B.obj).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((A.obj.inl B.obj).comap Z) + B.deg ((A.obj.snd B.obj).map Z) := by
  have e : Z ⊓ (A.obj.snd B.obj).ker = ((A.obj.inl B.obj).comap Z).prod ⊥ := by
    ext ⟨x,y⟩
    change ((x,y) ∈ Z ∧ y = 0) ↔ ((x,0) ∈ Z ∧ y = 0)
    constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨h,rfl⟩
  have t := (A.integral_snd B).map Z
  rwa [e,deg_prod,deg_bot,add_zero] at t

variable {A B}

theorem Semistable.prod (ha : A.Semistable) (hb : B.Semistable) : (A.prod B).Semistable where
  top := by rw [Neutral,deg_top,mass_prod,ha.mass,hb.mass,add_zero,WithBot.coe_zero]
  le _ := (A.deg_le_split B _).trans
    ((add_le_add (ha.le _) (hb.le _)).trans (add_zero _).le)

theorem Neutral.prod {X Y} (hx : A.Neutral X) (hy : B.Neutral Y) :
    (A.prod B).Neutral (X.prod Y) := by rw [Neutral,deg_prod,hx,hy,add_zero]


theorem Semistable.sub (ha : A.Semistable) {X} (hx : A.Neutral X) :
    (A.sub X hx.good).Semistable where
  top := by rw [Neutral,deg_top,mass_sub,hx.price,WithBot.coe_zero]
  le _ := by rw [deg_sub]; exact ha.le _

theorem Semistable.quot (ha : A.Semistable) {X} (hx : A.Neutral X) :
    (A.quot X hx.good).Semistable where
  top := by rw [Neutral,deg_top,mass_quot,ha.mass,hx.price,sub_zero,WithBot.coe_zero]
  le _ := by rw [deg_quot,hx.price,neg_zero,WithBot.coe_zero,add_zero]; exact ha.le _

theorem Semistable.interval (ha : A.Semistable) {D N} (dn : D ≤ N)
    (hd : A.Neutral D) (hn : A.Neutral N) :
    (A.interval D N dn hd.good hn.good).Semistable where
  top := by rw [Neutral,deg_top,mass_interval,hd.price,hn.price,sub_zero,WithBot.coe_zero]
  le _ := by rw [deg_interval,hd.price,neg_zero,WithBot.coe_zero,add_zero]; exact ha.le _

theorem Semistable.isClosed_neutral (ha : A.Semistable) : IsClosed {X | A.Neutral X} := by
  have e : {X | A.Neutral X} = {X | 0 ≤ A.deg X} :=
    Set.ext fun X => ⟨fun hx => le_of_eq (Eq.symm hx), le_antisymm (ha.le X)⟩
  rw [e]
  exact A.usc 0


namespace Semistable

variable {f : A.obj ⟶ₒ B.obj} {v} {g : A.loc v ⟶ₜ B.loc v}
variable (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
include ha hb hf

theorem neutral_graph : (A.prod B).Neutral f.graph :=
  le_antisymm ((ha.prod hb).le _) (by
    rw [← ha.top]
    simpa [Fee] using hf)

variable {X : A.obj.Cut} {Y : B.obj.Cut}

theorem grade (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := hf.grade X Y
  rw [hx,hy,add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩

theorem defect (p : A.Spec B f v g) (hx : A.Neutral X) (hy : B.Neutral Y) (d) :
    p.defect X Y d = 0 := by
  obtain ⟨hs,hp⟩ := ha.grade hb hf hx hy
  have t := hf.test p X Y d
  rw [hx,hy,hs,hp,add_zero,zero_add,zero_add,WithBot.coe_le_coe] at t
  exact le_antisymm (nonpos_of_mul_nonpos_right t (W.pos v)) (p.defect_nonneg ..)


theorem trace_grade (p : A.Spec B f v g) (hx : A.Neutral X) (hy : B.Neutral Y)
    {d} (hd : 0 ≤ d) :
    A.trace v d (X ⊓ f.comap Y) =
      A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) =
      (p.bar d).map (A.trace v d X) ⊔ B.trace v d Y :=
  p.exact_of_zero X Y hd (ha.defect hb hf p hx hy d)

theorem map (hx : A.Neutral X) : B.Neutral (f.map X) := by
  simpa using (ha.grade hb hf hx B.neutral_bot).2

theorem comap (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  simpa using (ha.grade hb hf ha.top hy).1

theorem range : B.Neutral f.range := ha.map hb hf ha.top

theorem ker : A.Neutral f.ker := ha.comap hb hf B.neutral_bot

theorem trace_map (p : A.Spec B f v g) (hx : A.Neutral X) {d} (hd : 0 ≤ d) :
    B.trace v d (f.map X) = (p.bar d).map (A.trace v d X) := by
  simpa using (ha.trace_grade hb hf p hx B.neutral_bot hd).2

theorem trace_comap (p : A.Spec B f v g) (hy : B.Neutral Y) {d} (hd : 0 ≤ d) :
    A.trace v d (f.comap Y) = (p.bar d).comap (B.trace v d Y) := by
  simpa using (ha.trace_grade hb hf p ha.top hy hd).1


omit hb hf
variable {X' : A.obj.Cut}

theorem inf (hx : A.Neutral X) (hy : A.Neutral X') : A.Neutral (X ⊓ X') := by
  simpa using (ha.grade ha A.integral_id hx hy).1

theorem sup (hx : A.Neutral X) (hy : A.Neutral X') : A.Neutral (X ⊔ X') := by
  simpa using (ha.grade ha A.integral_id hx hy).2

end OAI.NumberTheory.ShaFiniteness.WC.Bundle.Semistable
