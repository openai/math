module

public import OAI.NumberTheory.Langlands.Plug
public import Mathlib.Basic.Finite.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectApprox
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Rigs and propagation of approximate naturality

We have plugs at all left wires after some left padding. Suppose they
fit together as an approximate natural isomorphism on a finite diagram
of wires. We propagate to estimates on rectangular masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

abbrev WireArrow (A : Ac) := Σ X Y : A, Mor X Y

/-- Plug families between two realizations, working after padding. -/
structure Rig (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] where
  env : Ac.{0}
  [abel : Abel env]
  [measured : Measured env]
  action : ActionA env A
  m : action.IsMeasured
  i : ModFun (regular A) action
  j : ModFun (regular A) action
  hi : i.toAF.Exact
  hj : j.toAF.Exact
  pad : A
  plug : ∀ X, Plug i j (pad ⊗ₒ X)

attribute [instance] Rig.abel Rig.measured

namespace Rig

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {X X' Y Y' : A} {U V : Sb (X ⊗ₒ Y)}

def glitch (r : Rig A) (a : WireArrow A) : ℝ :=
  (r.plug a.1).defect (r.plug a.2.1) (r.pad ◁ₐ a.2.2)

def bias (r : Rig A) (U : Sb (X ⊗ₒ Y)) : ℝ :=
  ((r.plug X).extend Y).gap (padL r.pad U)


def Enforce (P : Rig A → Prop) : Prop :=
  ∃ (L : List (WireArrow A)) (δ : ℝ), 0 < δ ∧
    ∀ r : Rig A, (∀ a ∈ L, r.glitch a ≤ δ) → P r

namespace Enforce

open CategoryTheory.Langlands

variable {P Q R : Rig A → Prop}

lemma all (h : ∀ r, P r) : Enforce P :=
  ⟨[], 1, one_pos, fun r _ => h r⟩

lemma mono (p : Enforce P) (h : ∀ r, P r → Q r) : Enforce Q := by
  obtain ⟨_, _, d, k⟩ := p
  exact ⟨_, _, d, fun r hr => h r (k r hr)⟩

lemma two (p : Enforce P) (q : Enforce Q) (h : ∀ r, P r → Q r → R r) :
    Enforce R := by
  obtain ⟨l, _, d, k⟩ := p
  obtain ⟨m, _, e, g⟩ := q
  exact ⟨l++m, _, lt_min d e, fun r hr =>
    h r (k r fun a ha => le_trans (hr a (by simp [ha])) (min_le_left ..))
      (g r fun a ha => le_trans (hr a (by simp [ha])) (min_le_right ..))⟩

lemma finite {ι : Type*} [Finite ι] {P : ι → Rig A → Prop} (h : ∀ i, Enforce (P i)) :
    Enforce fun r => ∀ i, P i r := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Enforce fun r => ∀ i ∈ s, P i r by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact all (by simp)
  | @insert i _ _ ih =>
    refine two (h i) ih fun r a b j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact a
    · exact b j hj

lemma defect (f : Mor X X') (g : Mor Y Y') {ε : ℝ} (e : 0 < ε) :
    Enforce fun r : Rig A =>
      ((r.plug X).extend Y).defect ((r.plug X').extend Y') ((r.pad ◁ₐ f) ⊗ₐ g) ≤ ε := by
  let a : WireArrow A := ⟨_, _, f⟩
  have nn := (len A).nonneg Y
  have pos : 0 < len A Y + 1 := by linarith
  refine ⟨[a], _, div_pos e pos, fun r hr => ?_⟩
  apply (Plug.defect_extend _ _ r.m _ _).trans
  apply (mul_le_mul_of_nonneg_left (hr a (by simp)) nn).trans
  rw [← mul_div_assoc]
  exact (div_le_iff₀ pos).mpr (by linarith)

lemma bias [TensorExact A] (h : Rect U) {ε : ℝ} (e : 0 < ε) :
    Enforce fun r : Rig A => r.bias U ≤ ε := by
  unfold Rig.bias
  induction h generalizing ε with
  | bot =>
    apply all
    intro
    rw [padL_bot, Plug.gap_bot]
    exact e.le
  | top =>
    apply all
    intro
    rw [padL_top, Plug.gap_top]
    exact e.le
  | inf _ _ hu hv =>
    refine two (hu (half_pos e)) (hv (half_pos e)) fun r a b => ?_
    rw [padL_inf]
    exact (Plug.gap_inf _ r.hi r.hj _ _).trans ((add_le_add a b).trans_eq (add_halves _))
  | sup _ _ hu hv =>
    refine two (hu (half_pos e)) (hv (half_pos e)) fun r a b => ?_
    rw [padL_sup]
    exact (Plug.gap_sup _ r.hi r.hj _ _).trans ((add_le_add a b).trans_eq (add_halves _))
  | pull f g _ hu =>
    refine two (defect f g (half_pos (half_pos e))) (hu (half_pos e)) fun r a b => ?_
    rw [padL_pull]
    exact (Plug.gap_pull _ _ r.hi r.hj _ _).trans
      ((add_le_add (mul_le_mul_of_nonneg_left a (by norm_num)) b).trans (by linarith))
  | push f g _ hu =>
    refine two (defect f g (half_pos (half_pos e))) (hu (half_pos e)) fun r a b => ?_
    rw [padL_push]
    exact (Plug.gap_push _ _ r.hi r.hj _ _).trans
      ((add_le_add (mul_le_mul_of_nonneg_left a (by norm_num)) b).trans (by linarith))

end Enforce
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Pair

end

/-!
# Amplifying a realization on the left
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA.ModFun

open scoped Ac

variable {A : Ac} [Tensor A] {C D : Ac} [Abel C] [Abel D]
  {T : ActionA C A} {U : ActionA D A}
  (i : ModFun (regular A) T) {X : A}

/-- A left cylinder (padding on the left rather than on the right). -/
def front (B : A) (K : Sb (i X)) : Sb (i (B ⊗ₒ X)) :=
  (i.map (tBraid X B).hom).push (i.cyl B K)

lemma seq_cyl {z : ModFun T U} (h : z.toAF.Exact)
    (B : A) (ex : (T.right B).Exact) (K : Sb (i X)) :
    (i.seq z).cyl B (z.toAF.sub K) = z.toAF.sub (i.cyl B K) := by
  let e : AI (z.toAF.seq (U.right B)) ((T.right B).seq z.toAF) :=
    ⟨(z.move · B), fun f => z.natural f (aid B)⟩
  have eq := e.push_sub K
  rw [h.seq_sub, ex.seq_sub] at eq
  change (z.move _ _).hom.push _ = _ at eq
  unfold cyl
  change ((z.move (i X) B).hom ≫ₐ z.map (i.move X B).hom).push ((U.right B).sub (z.sub K)) =
    z.sub _
  rw [Mor.seq_push, eq, h.sub_push]

set_option backward.isDefEq.respectTransparency.types false in
lemma seq_front {z : ModFun T U} (h : z.toAF.Exact)
    (B : A) (ex : (T.right B).Exact) (K : Sb (i X)) :
    (i.seq z).front B (z.toAF.sub K) = z.toAF.sub (i.front B K) := by
  rw [front, front, seq_cyl i h _ ex, h.sub_push]
  rfl

lemma cyl_iso {X B B' : A} (e : IsoA B B') (K : Sb (i X)) :
    (i.map (X ◁ₐ e.hom)).push (i.cyl B K) = i.cyl B' K := by
  apply le_antisymm (i.cyl_nat e.hom K)
  have le : (i.map (X ◁ₐ e.inv)).push (i.cyl B' K) ≤ i.cyl B K := i.cyl_nat e.inv K
  have t := (i.map (X ◁ₐ e.hom)).push_mono le
  rwa [← Mor.seq_push, ← i.map_seq, ← wl_seq, e.inv_hom, tMap_aid, i.map_aid, Mor.aid_push] at t

open LatticeModifications.Pair in
private lemma perm (X L B : A) :
    ((tBraid X L).hom ▷ₐ B) ≫ₐ (tBraid (L ⊗ₒ X) B).hom =
      (tAssoc X L B).hom ≫ₐ X ◁ₐ (tBraid L B).hom ≫ₐ
        (tBraid X (B ⊗ₒ L)).hom ≫ₐ (tAssoc B L X).hom := by
  rw [tBraid_nat, ← cross_braid]
  apply (tBraid B (X ⊗ₒ L)).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, tSymmetry, Mor.aid_seq, ← Mor.seq_assoc, ← cross_braid,
    Mor.seq_assoc, ← Mor.seq_assoc (X ◁ₐ _), ← wl_seq, tSymmetry,
    tMap_aid, Mor.aid_seq, ← Mor.seq_assoc, cross_cross, Mor.aid_seq]

lemma front_assoc (B L : A) (b : (T.right B).Exact) (l : (T.right L).Exact) (K : Sb (i X)) :
    (i.map (tAssoc B L X).hom).push (i.front (B ⊗ₒ L) K) =
      i.front B (i.front L K) := by
  unfold front
  rw [i.cyl_push b]
  conv =>
    rhs
    rw [← Mor.seq_push, ← i.map_seq]
  rw [← i.cyl_iso (tBraid L B), ← i.cyl_assoc l b]
  rw [← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push, ← i.map_seq, ← i.map_seq, ← i.map_seq]
  exact congrArg (fun f => (i.map f).push _) (perm X L B).symm

end OAI.NumberTheory.Langlands.ActionA.ModFun

end

/-!
# Offering a mask cut on literal wires
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {C : Ac.{0}} [Abel C] [Measured C]

/-- Target category where a rig gets realized. -/
structure Dock (T : ActionA C A) where
  env : Ac.{0}
  [abel : Abel env]
  [measured : Measured env]
  action : ActionA env A
  m : action.IsMeasured
  z : ModFun T action
  raw : ModFun (regular A) action
  hz : z.toAF.Scales 1
  hr : raw.toAF.Scales 1

attribute [instance] Dock.abel Dock.measured

variable {T : ActionA C A} {X : A} {i : ModFun (regular A) T}

namespace Dock

variable (d : Dock T)

abbrev Socket (i : ModFun (regular A) T) (X : A) :=
  Plug (i.seq d.z) d.raw X

@[instance_reducible]
def rig (h : i.toAF.Scales 1) (B : A) (p : ∀ X, d.Socket i (B ⊗ₒ X)) : Rig A where
  env := d.env
  action := d.action
  m := d.m
  i := i.seq d.z
  j := d.raw
  hi := (h.seq_one d.hz).exact
  hj := d.hr.exact
  pad := B
  plug := p

variable {B : A}

def Offers (p : d.Socket i (B ⊗ₒ X)) (K : Sb (i X)) : Prop :=
  ∃ V, p.hom.push (d.z.sub (i.front B K)) = d.raw.sub V

def score (p : d.Socket i (B ⊗ₒ X)) {Y} (U : Sb (X ⊗ₒ Y)) : ℝ :=
  (p.extend Y).gap (padL B U)


set_option backward.isDefEq.respectTransparency.types false in
lemma compose {L : A} {p : d.Socket i (B ⊗ₒ L ⊗ₒ X)}
    (m : T.IsMeasured) {K : Sb (i X)} (h : d.Offers p (i.front L K)) :
    d.Offers (p.via (tAssoc B L X).symm) K := by
  obtain ⟨V, hv⟩ := h
  let e := tAssoc B L X
  refine ⟨e.inv.push V, ?_⟩
  have eq : (i.map e.inv).push (i.front B (i.front L K)) = i.front (B ⊗ₒ L) K := by
    rw [← i.front_assoc B L (m.right_exact _) (m.right_exact _), ← Mor.seq_push,
      ← i.map_seq, show (tAssoc B L X).hom ≫ₐ e.inv = _ from e.hom_inv, i.map_aid, Mor.aid_push]
  rw [d.hr.exact.sub_push, ← hv, ← eq, d.hz.exact.sub_push,
    ← Mor.seq_push]
  erw [← Mor.seq_push]
  exact congrArg (fun f => Mor.push f _) (p.via_eq e.symm)

variable [TensorMeasured A] (hi : i.toAF.Scales 1)
include hi

lemma combo {L : A} (p : d.Socket i (B ⊗ₒ L ⊗ₒ X))
    {Y} (U : Sb (X ⊗ₒ Y)) :
    d.score (p.via (tAssoc B L X).symm) U = d.score p (padL L U) := by
  unfold score
  rw [padL_assoc]
  let e := (tRight Y).iso (tAssoc B L X)
  change Plug.gap _ (e.hom.pull _) = _
  rw [e.pull_eq_push]
  exact Plug.gap_push_iso _ _ (hi.seq_one d.hz).exact d.hr.exact e.symm
    (p.extend_via (tAssoc B L X).symm Y) _

lemma restore {L R : A} (b : len A B = 1) (r : len A R = 1)
    (p : d.Socket i (B ⊗ₒ L ⊗ₒ X)) {Y} (U : Sb (X ⊗ₒ Y)) (V) :
    d.score (p.via (tAssoc B L X).symm) U ≤
      d.score p V + 2 * (len A).sbDist (padR R (padL L U)) V := by
  rw [d.combo hi]
  have iz : (i.seq d.z).toAF.Scales 1 := hi.seq_one d.hz
  have le := Plug.gap_change (p.extend (Y ⊗ₒ R))
    (padL B (padR R (padL L U))) (padL B V) iz d.hr
  rw [padL_dist, b, one_mul, ← pad_comm, Plug.gap_padR _ iz.exact d.hr.exact d.m,
    r, one_mul] at le
  exact le

end Dock

/-- Ingredient from finite diagram realization and coupling. -/
def Splice (h : i.toAF.Scales 1) : Prop :=
  ∀ {X} (K : Sb (i X)) (l : List (WireArrow A)) (δ : ℝ), 0 < δ →
    ∃ (d : Dock T) (B : A) (p : ∀ Y, d.Socket i (B ⊗ₒ Y)),
      len A B = 1 ∧ d.Offers (p X) K ∧ ∀ a ∈ l, (d.rig h B p).glitch a ≤ δ

theorem Splice.offer [TensorMeasured A]
    (m : T.IsMeasured) {hi : i.toAF.Scales 1} (h : Splice hi)
    (K : Sb (i X)) {ι : Type} [Finite ι] {v : ι → A}
    {U : ∀ k, Sb (X ⊗ₒ v k)} {r : ι → ℝ}
    (hu : ∀ k, RectApprox (U k) (r k)) {ε : ℝ} (e : 0 < ε) :
    ∃ (d : Dock T) (B : A) (p : d.Socket i (B ⊗ₒ X)),
      len A B = 1 ∧ d.Offers p K ∧ ∀ k, d.score p (U k) ≤ 2 * r k + ε := by
  obtain ⟨L, R, l, s, u⟩ :=
    RectApprox.common (e := fun k => r k + ε/4) hu (fun _ => by linarith)
  unfold RectPair RectNear at u
  choose V g err using u
  obtain ⟨list, δ, δ0, bias⟩ :=
    Rig.Enforce.finite fun k => Rig.Enforce.bias (g k) (half_pos e)
  obtain ⟨d, B, p, b, offers, fit⟩ := h (i.front L K) list δ δ0
  refine ⟨d, B ⊗ₒ L, _, by simp [b,l], d.compose m offers, fun k => ?_⟩
  have score : d.score (p _) (V k) ≤ ε/2 := bias _ fit k
  apply (d.restore hi b s (p _) (U k) (V k)).trans
  linarith [err k]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
