module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Lineup.Echo
public import OAI.NumberTheory.Langlands.Fidelity
public import OAI.NumberTheory.Langlands.ULPlan.RawFam.EchoUL

/-!
# From a wind to an embedding on echoes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter

variable [Serre.Available.{0}]

namespace Vendor.Lineup

variable {I : Type} {U : UFrame I} (R : Lineup U)
  {S : Ac.{0}} [Tensor S]
  (g : ∀ i, TFun S (R.B i).N)

abbrev pipe (i) := (R.s i).port.pull (g i)

abbrev Bdd : Prop := WireSys.Bdd U (fun i => (R.pipe g i).sys)

variable (hb : R.Bdd g)

@[instance_reducible] def rail : TFun S R.W :=
  (U.spoolSub' _).liftT (TFun.pi g) (by
    intro X
    obtain ⟨c, hc⟩ := hb X
    refine ⟨c, ?_⟩
    filter_upwards [hc] with i hi
    rw [Porthole.mass_eq] at hi
    change (R.B i).rank (g i X) ≤ c
    rw [← (R.s i).fit.rank]
    exact hi)

@[instance_reducible] def raw : R.P.RawFam S where
  cell i := (g i).toAF.seq (R.e i).eval
  ok X := R.batch.ok (R.rail g hb X)

def echoUL : WireSys.UL U (fun i => (R.pipe g i).sys) (R.port.pull (R.rail g hb)).sys :=
  (R.raw g hb).echoUL _ _ ((R.raw g hb).keepsSize _ _ R.batch.transfers) (by
    intro X Y p
    let W := R.rail g hb
    change (R.eval.map (W.mul X Y).hom).push (R.batch.echo.cylSb (W Y)
      (R.P.sub (R.eval (W X)) p)) = _
    erw [R.batch.cylSb_sub, R.batch.eval_map]
    exact (R.P.sub_push (R.eval (W X ⊗ₒ W Y)) (R.eval (W (X ⊗ₒ Y))) _ _).symm)

end Vendor.Lineup

namespace Vendor

/-- Data needed for a raw lens. -/
structure Bridge {I : Type} (U : UFrame I) where
  A : Armor
  v : A.View
  R : Lineup U
  S : Ac.{0}
  [tensor : Tensor S]
  a : TFun S A.B.N
  onto : Function.Surjective a.toAF.obj
  b : TFun S R.W
  m : ((A.port v).pull a).Emb (R.port.pull b)

attribute [instance] Bridge.tensor

namespace Bridge
variable {I : Type} {U : UFrame I} (l : Bridge U)

abbrev B := l.A.B
abbrev e := l.A.eye l.v
abbrev H := (l.A.socket l.v).H
abbrev F := l.a.toAF.seq l.e.eval
abbrev G := l.b.toAF.seq l.R.eval

def Guards (r : l.B.S.Region) (q : l.R.store.Region) : Prop :=
  ∀ (X) (p : Sb (l.F X)), (l.A.ctrl l.v).Supports (X := l.a X) r p →
    l.R.ctrl.Supports (X := l.b X) q (l.m.sb p)

end Bridge
end Vendor

open Vendor

namespace Costume.Spine.Wind

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)

abbrev targets (y : Costume.Yearly E T) (w : ∀ i, (y i).View) (U : UFrame I) :
    Lineup U := ⟨fun i => (y i).a, w⟩

variable (hv : h.Valid U)

@[instance_reducible] def bridge : Bridge U where
  A := x.a
  v := v
  R := targets y w U
  S := s.C
  a := s.inc
  onto := s.bij.surjective
  b := (targets y w U).rail h.along hv.bdd
  m := hv.emb ((targets y w U).echoUL h.along hv.bdd)

lemma bridge_iff (X : s.C) (p : Sb ((x.eye v).eval (s.inc X)))
    (q : ∀ i, Sb (((y i).eye (w i)).eval (h.along i X))) :
    h.blow.rel ((s.port v).tag p) (fun i => (h.sees i).tag (q i)) ↔
    (h.bridge U hv).m.sb (X := X) p =
      (h.bridge U hv).R.P.sub ((h.bridge U hv).G X) q :=
  (hv.rel_iff ((targets y w U).echoUL h.along hv.bdd)).trans eq_comm

lemma bridge_guards {r d} (hg : h.Guards U r d) :
    (h.bridge U hv).Guards r (U.cls d) := by
  intro X p hp
  obtain ⟨q, hq, hs⟩ := hg X p hp
  rw [(h.bridge_iff U hv X p q).mp hq]
  exact (h.bridge U hv).R.supports_sub ((h.bridge U hv).b X) q d hs

lemma bridge_bottom (hf : h.Fidelity U) : (h.bridge U hv).Guards ⊥ ⊥ := by
  let R := (h.bridge U hv).R
  have g (r) (hr : R.store.Bank r) : (h.bridge U hv).Guards ⊥ r := by
    obtain ⟨r, rfl⟩ := U.cls_surjective r
    exact h.bridge_guards U hv (hf r ((U.store_bank R.S r).mp hr))
  obtain ⟨r, t, hr, ht, -, -, hd⟩ := R.store.bank_top.split
  intro X p hp
  exact ((g r hr X p hp).inf (g t ht X p hp)).mono hd.eq_bot.le

end Costume.Spine.Wind
end OAI.NumberTheory.Langlands.LatticeModifications
