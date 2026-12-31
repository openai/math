module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free
public import OAI.NumberTheory.Langlands.LatticeModifications.Payload
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.PaintFee

/-!
# Tariffs year by year

A dollar (eval payload) is sent into an additional word and ballast.
Two squares: acting by arbitrary payload commutes with a disjointly
supported kick; the mixed tariff commutes with the kick on its second cut.
Using these, estimate one cell of a priced shot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Tariff

theorem grade {A B C : Tokens} (h : CatWords A B C) : deg A + deg B = deg C :=
  (deg_union h.disj).symm.trans (congrArg _ h.eq)
variable {i : I} {X Y : M.N i} {A B C D : Tokens}

/-- General stage kick. -/
def kick (p : Lamp (M.bench i)) (A C) (f : EntryCoin M i B) :=
  p.eye.map (put M i A B C f)

variable {p : Lamp (M.bench i)}

def act (A C) (f : Mor (p.eval X) (p.eval (M.V i B ⊗ₒ Y))) :=
  Payload.act p.eye.active f ((M.book i).mul A B C)

theorem kick_carry (A C) (f : EntryCoin M i B) (X) :
    p.eye.active.wr (kick p A C f) X =
      act A C (Payload.carry p.eye.active (p.eye.map f) X) := by
  simp [act,Payload.act_carry,kick,put]

/-- Supports disjoint suffice. -/
theorem fee {AB AD E} {f : EntryCoin M i D}
    {g : Mor (p.eval X) (p.eval (M.V i B ⊗ₒ Y))} (l : p.eye.active.Commute (p.eye.map f) g)
    (d : deg A + deg D = deg AD) (b : deg AD + deg B = deg E)
    (a : deg A + deg B = deg AB) (e : deg AB + deg D = deg E) :
    p.eye.active.wr (kick p A AD f) X ≫ₐ act AD E g =
      act A AB g ≫ₐ p.eye.active.wr (kick p AB E f) Y := by
  rw [kick_carry,kick_carry]
  unfold act
  rw [M.mul_grade i d,M.mul_grade i b,M.mul_grade i a,M.mul_grade i e]
  exact Payload.fee_swap l d b a e

variable (m : p.Full)
include m

theorem rect_push {U : p.Cut X} (h : p.Free U) (V : p.Cut Y) {Z}
    (f : Mor (p.eval Y) (p.eval Z)) :
    p.rectangle U (f.push V) =
      (p.eye.active.wl X f).push (p.rectangle U V) := by
  obtain ⟨_,rfl,_⟩ := Lamp.Free.rectangle_def m.rich U V
  obtain ⟨w⟩ := m.runs
  rw [← Mor.range_seq,Lamp.Free.rectangle_range m.rich w h,
    Lamp.Free.rectangle_range m.rich w h,p.eye.active.wl_seq,Mor.seq_push]

omit m in
def product (C) (U : p.Cut (M.V i A)) (V : p.Cut (M.V i B)) :=
  (p.eval.map ((M.book i).mul A B C)).push (p.rectangle U V)

theorem fee_product {AB BD E} {U : p.Cut (M.V i A)} (h : p.Free U)
    (V : p.Cut (M.V i B)) (f : EntryCoin M i D)
    (a : CatWords A B AB) (d : CatWords AB D E)
    (b : CatWords B D BD) (e : CatWords A BD E) :
    product E U ((kick p B BD f).push V) =
      (kick p AB E f).push (product AB U V) := by
  have q := congrArg p.eye.map (put_merge a d b e f)
  simp only [Bench.Eye.map_seq, Bench.Eye.map_wl,Bench.Eye.map_passive] at q
  rw [product,product,rect_push m h,← Mor.seq_push,← Mor.seq_push]
  unfold kick
  rw [q]

theorem product_act {U : p.Cut (M.V i A)} (h : p.Free U)
    (C) (V : p.Cut (M.V i B))
    (f : Mor (p.eval X) (p.eval (M.V i B ⊗ₒ Y))) (r : f.range ≤ p.wr V Y) :
    (act A C f).push (p.wr U X) ≤ p.wr (product C U V) Y := by
  obtain ⟨w⟩ := m.runs
  rw [act,Payload.act,Mor.seq_push,← Lamp.Free.rectangle_range m.rich w h]
  refine (Mor.push_mono _ (Lamp.Free.rectangle_mono m.rich w h r)).trans ?_
  rw [← Lamp.Free.rectangle_assoc m.rich w h,← Mor.seq_push,← p.eval.map_seq,
    IsoA.hom_inv_seq,product,m.bright.wr_push,p.eye.active.wr_passive]

/-- Three paths: prefix receipt then payload; or payload then prefix;
or product then suffix fee then prefix, wr. -/
theorem chase {A₀ B₀ R S H K C : Tokens} {U : p.Cut (M.V i A₀)} (h : p.Free U)
    {e : EntryCoin M i R}
    {f : Mor (p.eval X) (p.eval (M.V i B ⊗ₒ Y))}
    (l : p.eye.active.Commute (p.eye.map e) f)
    (V : p.Cut (M.V i B₀)) (t : EntryCoin M i S)
    (r : f.range ≤ p.wr ((kick p B₀ B t).push V) Y)
    (ah : CatWords A₀ B₀ H) (ak : CatWords A₀ B K)
    (a : CatWords A₀ R A) (b : CatWords B₀ S B)
    (hk : CatWords H S K) (kc : CatWords K R C) (c : CatWords A B C) :
    (act A C f).push (p.wr ((kick p A₀ A e).push U) X) ≤
      p.wr ((kick p K C e).push ((kick p H K t).push (product H U V))) Y := by
  rw [m.bright.wr_push,← Mor.seq_push,fee l (grade a) (grade c) (grade ak) (grade kc),Mor.seq_push,
    m.bright.wr_push, ← fee_product m h V t ah hk b ak]
  exact Mor.push_mono _ (product_act m h _ _ f r)



omit m

theorem act_map (A C) (f : (M.bench i).Arr X (M.V i B ⊗ₒ Y)) :
    act A C (p.eye.map f) =
      p.eye.map (Payload.act (M.bench i).A f ((M.book i).mul A B C)) := by
  simp [act,Payload.act]

variable {t : Scalar p.C}

theorem scalar_nat {D : Ac.{0}} (t : Scalar D) {X Y} (f : Mor X Y) :
    f ≫ₐ t.app _ = t.app _ ≫ₐ f := t.natural _

theorem wl_scalar (c : p.Compatible t) (X Y) :
    p.eye.active.wl X (t.app (p.eval Y)) = t.app _ := by
  rw [Active.wl,← c, ← scalar_nat,← Mor.seq_assoc,
    ← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]
  rfl

/-- Scalar leakage after prefixes. -/
theorem act_leak (c : p.Compatible t) (A C)
    (f g : Mor (p.eval X) (p.eval (M.V i B ⊗ₒ Y))) :
    act A C (f - g ≫ₐ t.app _) =
      act A C f - act A C g ≫ₐ t.app _ := by
  simp only [act,Payload.act,sub_eq_add_neg,Active.wl_add,Active.wl_neg,
    Active.wl_seq,Mor.add_seq,Mor.neg_seq,Mor.seq_assoc]
  erw [wl_scalar c (M.V i A) (M.V i B ⊗ₒ Y),← scalar_nat]
  rfl

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
