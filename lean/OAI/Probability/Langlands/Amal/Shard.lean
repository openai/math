module

public import OAI.Probability.Langlands.Amal.Clean
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Linarith

/-!
# Splitting an environment by a PP cut
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

section
variable {B : Ac.{0}} [Abel B] [Measured B] {X Y Z : B}

theorem reads_le (f : Mor X Y) (p : Sb X) (q : Sb Y) (hf : f.push p ≤ q) :
    subRead p f + quoRead q f ≤ (len B).rk f := by
  rw [subRead_eq, quoRead, ← (len B).rk_seq_add f q.proj, q.ker_proj, add_comm]
  refine add_le_add le_rfl ((len B).sb_mono (le_inf ?_ hf))
  rw [← p.range_incl, ← Mor.range_seq]
  exact Mor.range_seq_le _ _

theorem seq_le_reads (f : Mor X Y) (g : Mor Y Z) (p : Sb Y) :
    (len B).rk (f ≫ₐ g) ≤ subRead p g + quoRead p f := by
  let l := len B
  change l.rk _ ≤ _ + l.rk _
  rw [subRead_eq]
  have h₁ := l.sb_push_add g (f.range ⊓ p)
  have h₂ := l.rk_seq_add f p.proj
  rw [p.ker_proj] at h₂
  have h₃ : l.sb ((f.range ⊓ p) ⊓ g.ker) ≤ l.sb (f.range ⊓ g.ker) :=
    l.sb_mono (inf_le_inf inf_le_left le_rfl)
  change _ ≤ l.sb _ + _
  linarith only [h₁,h₂,h₃,l.rk_seq_add f g,
    l.sb_mono (g.push_mono (inf_le_right (a := f.range) (b := p)))]

end

namespace Env

variable {E : Type} [Monoid E]

section
variable {B : Ac.{0}} [Abel B] (T : Env E B) (p : Sb T.obj)

def Inv := ∀ e, (T.act e).push p ≤ p

theorem Inv.send {T : Env E B} {p} (hp : T.Inv p) (e) :
    (T.act e).Sends p p := Mor.sends_iff_push.mpr (hp e)

@[instance_reducible] def shard (hp : T.Inv p) : Env E B where
  obj := p.obj
  act e := (hp.send e).restrict
  one := p.incl_monic.cancel.mp (by simp)
  mul e d := p.incl_monic.cancel.mp (by
    rw [Mor.seq_assoc, Mor.Sends.restrict_incl, Mor.Sends.restrict_incl,
      ← Mor.seq_assoc (Mor.Sends.restrict _), Mor.Sends.restrict_incl, mul, Mor.seq_assoc])

@[instance_reducible] def shardQ (hp : T.Inv p) : Env E B where
  obj := p.quot
  act e := (hp.send e).onQuot
  one := p.proj_epic.cancel.mp (by simp)
  mul e d := p.proj_epic.cancel.mp (by
    rw [Mor.Sends.proj_onQuot, ← Mor.seq_assoc, Mor.Sends.proj_onQuot,
      Mor.seq_assoc, Mor.Sends.proj_onQuot, mul, Mor.seq_assoc])

theorem inter_shard (hp : T.Inv p) : (T.shard p hp).Inter T p.incl :=
  fun e => (hp.send e).restrict_incl

theorem inter_shardQ (hp : T.Inv p) : T.Inter (T.shardQ p hp) p.proj :=
  fun e => (hp.send e).proj_onQuot.symm

end

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  (W : World A) (T : Env E W.B) (p : Sb T.obj) (hp : T.Inv p)
  {X Y Z : A}

theorem rk_shard (f : Arr E X Y) :
    (T.shard p hp).rk W f = subRead ((tRight (W.j X)).sub p) (T.eval W.j f) := by
  have h : (p.incl ▷ₐ W.j Y).Monic := (tRight_exact _).map_monic p.incl_monic
  rw [rk, ← (len W.B).rk_seq_monic _ h,
    (T.inter_shard p hp).eval W.j f, Length.rk, Mor.range_seq, subRead_eq]
  rfl

theorem rk_shardQ (f : Arr E X Y) :
    (T.shardQ p hp).rk W f = quoRead ((tRight (W.j Y)).sub p) (T.eval W.j f) := by
  have h : (p.proj ▷ₐ W.j X).Epic := (tRight_exact _).map_epic p.proj_epic
  have he : (p.proj ▷ₐ W.j Y).ker = (tRight (W.j Y)).sub p :=
    ((tRight_exact _).sub_eq_ker_proj p).symm
  rw [rk, ← (len W.B).rk_epic_seq h, ← (T.inter_shardQ p hp).eval W.j f,
    quoRead_eq, ← (len W.B).ker_add_rk (T.eval W.j f ≫ₐ p.proj ▷ₐ W.j Y),
    Mor.ker_seq, he, add_sub_cancel_left]

theorem shards_rk_le (f : Arr E X Y) :
    (T.shard p hp).rk W f + (T.shardQ p hp).rk W f ≤ T.rk W f := by
  rw [rk_shard, rk_shardQ]
  apply reads_le
  change (T.eval W.j f).push (p.incl ▷ₐ W.j X).range ≤ (p.incl ▷ₐ W.j Y).range
  rw [← Mor.range_seq, ← (T.inter_shard p hp).eval W.j f]
  exact Mor.range_seq_le _ _

theorem rk_seq_le_shards (f : Arr E X Y) (g : Arr E Y Z) :
    T.rk W (f ≫ₐ g) ≤ (T.shard p hp).rk W g + (T.shardQ p hp).rk W f := by
  rw [rk_shard, rk_shardQ, rk, eval_seq]
  exact seq_le_reads ..

end Env

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ

/-- Shearing PP formula. No length hypothesis. -/
structure Shear (Λ κ : Type) (A : Ac.{0}) where
  x : A
  y : A
  z : A
  f : Arr (Slots Λ κ) x z
  g : Arr (Slots Λ κ) y z

namespace Shear

variable (s : Shear Λ κ A) (W : World A) (T : Env (Slots Λ κ) W.B)
    {X Y : A}

/-- Odd action on the extended battery. -/
@[instance_reducible] def extended : Env S W.B :=
  (T.pull od).right (W.j s.x)

/-- Even cut. -/
def cut : Sb (s.extended W T).obj :=
  ((T.pull ev).evalAF W.j).preRange s.f s.g

theorem cut_len :
    (len W.B).sb (s.cut W T) = (len W.B).sb ((T.evalAF W.j).preRange s.f s.g) := by
  have h {U V : Alg S A} (f : Mor U V) :
      (len W.B).rk (((T.pull ev).evalAF W.j).map f) =
      (len W.B).rk ((T.evalAF W.j).map f) := by
    cases U using objInd; cases V using objInd
    change (T.pull ev).rk W f = T.rk W f
    rw [← Env.rk_push, Env.rk_ev]
  rw [cut, Amal.cut_len, Amal.cut_len, h, h, h]

theorem inv : (s.extended W T).Inv (s.cut W T) := by
  intro e
  let F := (T.pull ev).evalAF W.j
  let a (X : A) := T.act (od e) ▷ₐ W.j X
  have he : (T.pull ev).Inter (T.pull ev) (T.act (od e)) := by
    intro d
    rw [Env.act_pull, ← T.mul, ← T.mul, eo_comm]
  have ha {X Y : A} (h : Arr S X Y) : a X ≫ₐ F.map h = F.map h ≫ₐ a Y :=
    (he.eval W.j h).symm
  change (a s.x).push ((F.map s.f).pull (F.map s.g).range) ≤
    (F.map s.f).pull (F.map s.g).range
  rw [Mor.push_le_iff, ← Mor.seq_pull, ha, Mor.seq_pull]
  apply (F.map s.f).pull_mono
  rw [← Mor.push_le_iff, ← Mor.range_seq, ← ha]
  exact Mor.range_seq_le _ _

theorem move_even (P : A) (f : Arr S X Y) :
    (tRight (W.j P)).map (((T.pull ev).evalAF W.j).map f) ≫ₐ (T.move W.j Y P).hom =
      (T.move W.j X P).hom ≫ₐ ((T.weave W).right (obj S P)).map f := by
  change (T.pull ev).eval W.j f ▷ₐ W.j P ≫ₐ _ = _ ≫ₐ T.eval W.j (zip f (aid _))
  rw [zip, Alg.push_aid, aid_eq, ← T.move_nat, T.eval_push, W.j.map_aid]

set_option backward.isDefEq.respectTransparency.types false in
theorem move_odd (f : Arr S X Y) :
    (s.extended W T).eval W.j f ≫ₐ (T.move W.j s.x Y).hom =
      (T.move W.j s.x X).hom ≫ₐ (T.weave W).map (aid (obj S s.x)) f := by
  induction f using Alg.ind with
  | add =>
    simp [*, BiAF.map_add, Mor.seq_add, Mor.add_seq]
  | atom e a =>
    rw [Env.weave_map, aid_eq, zip_atom, map_one, one_mul, Env.eval_atom, Env.eval_atom]
    have h := ((ActionA.regular W.B).restrict W.j).assoc_nat
      (T.act (od e)) (aid s.x) a
    change (T.act (od e) ⊗ₐ W.j.map (aid s.x)) ⊗ₐ W.j.map a ≫ₐ _ = _ at h
    rw [W.j.map_aid] at h
    exact h

theorem move_cut (P : A) :
    (T.move W.j s.x P).hom.pull
      (((T.weave W).right (obj S P)).preRange s.f s.g) =
      (tRight (W.j P)).sub (s.cut W T) := by
  rw [cut, AF.preRange, AF.preRange, (tRight_exact _).sub_pull, (tRight_exact _).sub_range]
  exact cut_pull_iso _ _ _ (move_even W T P s.f) (move_even W T P s.g)

@[instance_reducible] def sub : Env S W.B :=
  (s.extended W T).shard _ (s.inv W T)

@[instance_reducible] def quo : Env S W.B :=
  (s.extended W T).shardQ _ (s.inv W T)

theorem mass_sub :
    (s.sub W T).mass = (len W.B).sb ((T.evalAF W.j).preRange s.f s.g) :=
  cut_len ..

theorem mass_add :
    (s.sub W T).mass + (s.quo W T).mass = T.mass * len A s.x :=
  ((len W.B).add (s.cut W T).short).symm.trans (T.len_eval W _)

theorem mass_quo :
    (s.quo W T).mass = len W.B ((T.evalAF W.j) (obj S s.x)) -
      (len W.B).sb ((T.evalAF W.j).preRange s.f s.g) := by
  rw [← mass_sub, eq_sub_iff_add_eq, add_comm, mass_add]
  exact (T.len_eval W _).symm

theorem rk_sub (h : Arr S X Y) :
    (s.sub W T).rk W h =
      subRead (((T.weave W).right (obj S X)).preRange s.f s.g)
        ((T.weave W).map (aid (obj S s.x)) h) := by
  rw [sub, Env.rk_shard]
  exact subRead_iso _ _ (s.move_cut W T X) (s.move_odd W T h)

theorem rk_quo (h : Arr S X Y) :
    (s.quo W T).rk W h =
      quoRead (((T.weave W).right (obj S Y)).preRange s.f s.g)
        ((T.weave W).map (aid (obj S s.x)) h) := by
  rw [quo, Env.rk_shardQ]
  exact quoRead_iso _ _ (s.move_cut W T Y) (s.move_odd W T h)

theorem rk_extended (h : Arr S X Y) :
    (s.extended W T).rk W h = T.rk W h * len A s.x := by
  rw [extended, Env.rk_right, ← Env.rk_push, Env.rk_od, W.scales.len_eq]

theorem rk_le (h : Arr S X Y) :
    (s.sub W T).rk W h + (s.quo W T).rk W h ≤ T.rk W h * len A s.x :=
  (Env.shards_rk_le W _ _ (s.inv W T) h).trans_eq (s.rk_extended W T h)

theorem rk_seq_le {Z : A} (h : Arr S X Y) (k : Arr S Y Z) :
    T.rk W (h ≫ₐ k) * len A s.x ≤ (s.sub W T).rk W k + (s.quo W T).rk W h := by
  rw [← rk_extended]
  exact Env.rk_seq_le_shards W _ _ (s.inv W T) h k

end Shear

structure Fork (Λ κ : Type) (A : Ac.{0}) [Abel A] [Measured A] where
  s : Shear Λ κ A
  p : A
  one : len A s.x * len A p = 1

namespace Fork

variable (a : Fork Λ κ A) (W : World A) (T : Env (Slots Λ κ) W.B)

def child : Bool → Env S W.B
 | false => (a.s.sub W T).right (W.j a.p)
 | true => (a.s.quo W T).right (W.j a.p)

theorem mass :
    (a.child W T false).mass + (a.child W T true).mass = T.mass := by
  rw [child, child, Env.mass_right, Env.mass_right, ← add_mul,
    W.scales.len_eq, Shear.mass_add, mul_assoc, a.one, mul_one]

theorem rk_le {X Y : A} (f : Arr S X Y) :
    (a.child W T false).rk W f + (a.child W T true).rk W f ≤ T.rk W f := by
  rw [child, child, Env.rk_right, Env.rk_right, ← add_mul, W.scales.len_eq]
  apply (mul_le_mul_of_nonneg_right (a.s.rk_le W T f) ((len A).nonneg _)).trans_eq
  rw [mul_assoc, a.one, mul_one]

theorem rk_seq_le {X Y Z : A} (f : Arr S X Y) (g : Arr S Y Z) :
    T.rk W (f ≫ₐ g) ≤ (a.child W T false).rk W g + (a.child W T true).rk W f := by
  rw [child, child, Env.rk_right, Env.rk_right, ← add_mul, W.scales.len_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.s.rk_seq_le W T f g) ((len A).nonneg _))
  rw [mul_assoc, a.one, mul_one]

end Fork

theorem clean_of_child [TensorMeasured A] [AllLengths A]
    (W : World A) (T : Env S W.B) (hn : T.mass = 1)
    (h : ∀ (a : Fork Λ κ A) (b : Bool) (t : Test S A),
      (a.child W T b).rk W t.f = (a.child W T b).mass * T.rk W t.f) :
    T.Clean W := by
  have step (s : Shear Λ κ A) {X Y} (f : Arr S X Y) :
      (s.sub W T).rk W f = (s.sub W T).mass * T.rk W f ∧
      (s.quo W T).rk W f = (s.quo W T).mass * T.rk W f := by
    rcases ((len A).nonneg s.x).eq_or_lt with hz | hp
    · have hs := s.mass_add W T
      rw [← hz, mul_zero] at hs
      have pair := (add_eq_zero_iff_of_nonneg (Env.mass_nonneg _) (Env.mass_nonneg _)).mp hs
      have lem (R : Env S W.B) (hR : R.mass = 0) :
          R.rk W f = R.mass * T.rk W f := by
        have := R.rk_le W f
        rw [hR, zero_mul] at this ⊢
        exact this.antisymm (R.rk_nonneg W f)
      exact ⟨lem _ pair.1,lem _ pair.2⟩
    obtain ⟨p,hp'⟩ := AllLengths.exists_len (C := A) (len A s.x)⁻¹ (inv_nonneg.mpr hp.le)
    let a : Fork Λ κ A := ⟨s,p,by rw [hp', mul_inv_cancel₀ hp.ne']⟩
    obtain ⟨t,c,ht⟩ := exists_test f
    have lem (b) (R : Env S W.B) (hr : a.child W T b = R.right (W.j p)) :
        R.rk W f = R.mass * T.rk W f := by
      have ht' := h a b t
      rw [hr, Env.rk_right, Env.mass_right, W.scales.len_eq, hp',
        mul_right_comm R.mass] at ht'
      rw [ht, ht, mul_right_cancel₀ (inv_ne_zero hp.ne') ht', mul_assoc]
    exact ⟨lem false _ rfl, lem true _ rfl⟩
  refine ⟨hn, ?_⟩
  constructor
  · intro X Y Z U V f g k
    cases X using objInd; cases Y using objInd; cases Z using objInd
    cases U using objInd; cases V using objInd
    have h' := (step ⟨_,_,_,f,g⟩ k).1
    rw [Shear.rk_sub, Shear.mass_sub] at h'
    exact h'
  · intro X Y Z U V f g k
    cases X using objInd; cases Y using objInd; cases Z using objInd
    cases U using objInd; cases V using objInd
    have h' := (step ⟨_,_,_,f,g⟩ k).2
    rw [Shear.rk_quo, Shear.mass_quo] at h'
    exact h'

end OAI.Probability.Langlands.Amal
