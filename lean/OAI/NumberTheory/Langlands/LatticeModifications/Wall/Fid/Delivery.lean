module

public import OAI.NumberTheory.Langlands.AG.Functor

public import OAI.NumberTheory.Langlands.AG.Op.Composition

import OAI.NumberTheory.Langlands.AG.Pullback

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  {X Y Z U V : Space k}

/-- The Chow classes x and y are related by a bivariant. -/
private def Moved [Good X] (f : Y ⟶ X) (x : CH X) (y : CH Y) : Prop :=
  ∃ α : Op f, Op.eval α x = y

omit [ChartChow k] in
private lemma Moved.comp [Good X] [Good Y] [Good Z]
    {f : Y ⟶ X} {g : Z ⟶ Y} {x : CH X} {y : CH Y} {z : CH Z}
    (h : Moved f x y) (i : Moved g y z) : Moved (g ≫ f) x z := by
  obtain ⟨α,rfl⟩ := h
  obtain ⟨β,rfl⟩ := i
  exact ⟨_, Op.thenAs_eval α β rfl (.of_good _) _⟩

variable [ChartChowAPI k]

private lemma Moved.et [Good X] {f : Y ⟶ X} (hx : PerfectQP X) (hy : PerfectQP Y)
    (hf : Etale f) (x) : Moved f x (etPull f x) := by
  obtain ⟨α,-,hα⟩ := ChartChowAPI.exists_op hx hy hf
  exact ⟨α, by rw [Op.eval,hα hx]⟩

variable [ChartedAPI k] {f : Y ⟶ X} {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}

private lemma move
    (hf : PQPRep f) (hu : PQPChart u) (hv : PQPChart v)
    (e : v ≫ f = g ≫ u) [Good U]
    {x : CH U} {y : CH V} {z : CH (pb f u)}
    (hz : Moved (pb.snd f u) x z)
    (hy : ∀ a : V ⟶ pb f u, a ≫ pb.fst f u = v → Etale a → etPull a z = y) :
    Moved g x y := by
  have s := pb.isPullback f u
  let a := s.lift v g e
  have p := hu.base hf s
  have := p.good
  have := hv.good
  have h : Etale a := hv.etale_of p (s.lift_fst v g e)
  rw [← s.lift_snd v g e, ← hy a (s.lift_fst v g e) h]
  exact hz.comp (.et p.domain hv.domain h _)

private lemma move_cap [Good U] (hf : PQPRep f)
    {α : Op f} {m n : ℤ} {x : ECy X n} {y : ECy Y m} (h : ECy.CapGraph α x y)
    (hu : PQPChart u) (hv : PQPChart v) (e : v ≫ f = g ≫ u) :
    Moved g (ECy.eval u x) (ECy.eval v y) :=
  move hf hu hv e
    ⟨α.base (pb.isPullback ..), by rw [Op.base_eval, ← h hu]⟩
    (fun a t _ => ECy.compat hv (hu.base hf (pb.isPullback ..)) a t y)

private lemma move_eval [Good X] [Good U] (hx : PerfectQP X) (hy : PerfectQP Y)
    (α : Op f) (x : CH X)
    (hu : PQPChart u) (hv : PQPChart v) (e : v ≫ f = g ≫ u) :
    Moved g (etPull u x) (etPull v (α.eval x)) := by
  have hf : PQPRep f := hy.rep hx.charted _
  have t := pb.isPullback f u
  have p := hu.base hf t
  apply move hf hu hv e (z := etPull (pb.fst f u) (α.eval x)) _ _
  · refine ⟨α.base t,?_⟩
    rw [Op.base_eval,Op.eval,etPull_act hx hy hu.domain α (.id_horiz _) hu.etale t]
  · intro a e ha
    rw [← etPull_comp hv.domain p.domain hy ha p.etale,e]

/-- Deliver a bivariant for the compound action:
 * cap y := α x,
 * restrict to chart b,
 * operate by β,

after also restricting to charts u and i. -/
public lemma delivery [Good U] (hx : Charted X) (hf : PQPRep f)
    {α : Op f} {m n : ℤ} {x : ECy X n} {y : ECy Y m} (h : ECy.CapGraph α x y)
    {B H : Space k} [Good B] {b : B ⟶ Y} (hb : PQPChart b)
    (hq : PerfectQP H) {p : H ⟶ B} (β : Op p)
    {i : V ⟶ H} (hi : PQPChart i) (hu : PQPChart u)
    (e : i ≫ p ≫ b ≫ f = g ≫ u) :
    ∃ γ : Op g, γ.eval (ECy.eval u x) =
      etPull i (β.eval (ECy.eval b y)) := by
  have s := pb.isPullback (b ≫ f) u
  have ht := hu.base (hb.domain.rep hx _) s
  have := ht.good
  have := hi.good
  have e₁ : (i ≫ p) ≫ b ≫ f = g ≫ u := by rw [Category.assoc,e]
  have h₁ := move_cap hf h hu (ht.comp hb.etale) (by rw [Category.assoc]; exact s.w)
  have h₂ := move_eval hb.domain hq β (ECy.eval b y) ht hi (s.lift_fst _ _ e₁).symm
  rw [ECy.compat (ht.comp hb.etale) hb _ rfl] at h₂
  have hh := h₁.comp h₂
  rw [s.lift_snd] at hh
  exact hh

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
