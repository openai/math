module

import Mathlib.Order.Filter.AtTopBot.Basic

public import OAI.NumberTheory.Langlands.Wires.MatMap
import OAI.NumberTheory.Langlands.Wires.Extension
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# The extension theorem for matrix maps
-/

noncomputable section

/-!
## Simultaneous presentations

For the extension theorem for a rank-scaling map of through matrices:
present an object and its image together as respective quotients of windows,
allowing all sufficiently large widths.
-/

namespace OAI.NumberTheory.Langlands.Wires.MatMap.Mural

open scoped Ac
universe u v

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {W : Wires N C} {V : Wires M D} {F : AF N M}
variable {f : W.MatMap V F} {r d e : ℝ} {X Y Z : N}

theorem paint [W.Rich] (p : Sb (W.eval d X)) :
    ∃ Y, ∃ a : W.Mat Y X, (W.coeff a d).range = p := by
  obtain ⟨Y,q,hq⟩ := W.cover_at ((W.killed_eval d X).monic p.incl_monic)
  obtain ⟨a,ha⟩ := W.lift (q ≫ₐ p.incl)
  exact ⟨Y,a,by rw [ha, hq.range_seq, p.range_incl]⟩

theorem pigment (h : f.Scales r) (d) (X : N) :
    len D (V.eval d (F X)) = len C (W.eval d X) * r := by
  simpa using h d (aid (W.wire X))

theorem wash (h : f.Scales r) (a : W.Mat X Y) (ha : W.coeff a d = 0) :
    V.coeff (f.app a) d = 0 :=
  (len_faithful D).rk_eq_zero.mp (by rw [h, ha, Length.rk_zero, zero_mul])

private theorem rowRange {P : Ac} {Q : Ac} [Abel Q] (G : AF P Q) {x y z : P}
    (a : Mor x z) (b : Mor y z) :
    (G.map (bip.desc a b)).range = (G.map a).range ⊔ (G.map b).range := by
  apply le_antisymm
  · let R := (G.map a).range ⊔ (G.map b).range
    suffices (G.map (bip.desc a b)).range ≤ R.proj.ker by rwa [Sb.ker_proj] at this
    have ha : (G.map a).range ≤ R.proj.ker := by rw [Sb.ker_proj]; exact le_sup_left
    have hb : (G.map b).range ≤ R.proj.ker := by rw [Sb.ker_proj]; exact le_sup_right
    rw [Mor.range_le_ker_iff] at ha hb ⊢
    simp [bip.desc, Mor.add_seq, ha, hb]
  · refine sup_le ?_ ?_
    · simpa [← AF.map_seq] using Mor.range_seq_le (G.map bip.inl) (G.map (bip.desc a b))
    · simpa [← AF.map_seq] using Mor.range_seq_le (G.map bip.inr) (G.map (bip.desc a b))

theorem mixed (h : f.Scales r) (a : W.Mat X Z) (b : W.Mat Y Z) :
    (len D).sb ((V.coeff (f.app a) d).range ⊔ (V.coeff (f.app b) d).range) =
      (len C).sb ((W.coeff a d).range ⊔ (W.coeff b d).range) * r := by
  let U := W.win d
  let U' := f.functor.seq (V.win d)
  change (len D).sb ((U'.map a).range ⊔ (U'.map b).range) =
    (len C).sb ((U.map a).range ⊔ (U.map b).range) * r
  rw [← rowRange, ← rowRange]
  exact h d (X := bip X Y) (Y := Z) (bip.desc a b)

theorem darken (h : f.Scales r) (a : W.Mat X Z) (b : W.Mat Y Z)
    (hp : (W.coeff a d).range ≤ (W.coeff b d).range) :
    (V.coeff (f.app a) d).range ≤ (V.coeff (f.app b) d).range := by
  apply sup_eq_right.mp
  symm
  apply (len_faithful D).sb_eq le_sup_right
  rw [mixed h, sup_eq_right.mpr hp]
  exact h d b

/-- Paired presentation with a relation condition (killing suffices:
the converse up to scale follows from length). -/
structure Pair (f : W.MatMap V F) (r : ℝ) (x : C) where
  obj : D
  size : len D obj = len C x * r
  wire : N
  span : ℝ
  first : Mor (W.eval span wire) x
  last : Mor (V.eval span (F wire)) obj
  epic : first.Epic
  epic' : last.Epic
  respects {X : N} (a : W.Mat X wire) :
    W.coeff a span ≫ₐ first = 0 → V.coeff (f.app a) span ≫ₐ last = 0

theorem inhabited [W.Rich] (h : f.Scales r) (x : C) : Nonempty (Pair f r x) := by
  obtain ⟨d,X,p,hp⟩ := Rich.cover (W := W) x
  obtain ⟨Y,b,hb⟩ := paint p.ker
  let S := (V.coeff (f.app b) d).range
  refine ⟨⟨S.quot,?_,X,d,p,S.proj,hp,S.proj_epic,?_⟩⟩
  · have hS : (len D).sb S = (len C).sb p.ker * r := by rw [← hb]; exact h d b
    have hl := congrArg (· * r) ((len C).ker_add_rk p)
    simp only [Length.rk_epic _ hp, add_mul, ← hS, ← pigment h] at hl
    have hm := (len D).ker_add_rk S.proj
    rw [Sb.ker_proj, Length.rk_epic _ S.proj_epic] at hm
    exact add_left_cancel (hm.trans hl.symm)
  · intro Z a ha
    rw [← Mor.range_le_ker_iff] at ha ⊢
    rw [Sb.ker_proj]
    exact darken h a b (hb.symm ▸ ha)

abbrev plain (h : f.Scales r) (d : ℝ) (X : N) : Pair f r (W.eval d X) where
  obj := V.eval d (F X)
  size := pigment h d X
  wire := X
  span := d
  first := aid _
  last := aid _
  epic := fun b => ⟨b, by simp⟩
  epic' := fun b => ⟨b, by simp⟩
  respects a := by rw [Mor.seq_aid, Mor.seq_aid]; exact wash h a

namespace Pair
variable {x : C} (A : Pair f r x)

def p (h : A.span ≤ d) : Mor (W.eval d A.wire) x :=
  W.down h _ ≫ₐ A.first

def q (h : A.span ≤ d) : Mor (V.eval d (F A.wire)) A.obj :=
  V.down h _ ≫ₐ A.last

theorem ep (h : A.span ≤ d) : (A.p h).Epic :=
  (W.down_epic h _).seq A.epic

theorem eq' (h : A.span ≤ d) : (A.q h).Epic :=
  (V.down_epic h _).seq A.epic'

theorem dp (h : A.span ≤ d) (k : d ≤ e) :
    W.down k _ ≫ₐ A.p h = A.p (h.trans k) := by
  rw [p,← Mor.seq_assoc,down_seq]; rfl

theorem dq (h : A.span ≤ d) (k : d ≤ e) :
    V.down k _ ≫ₐ A.q h = A.q (h.trans k) := by
  rw [q,← Mor.seq_assoc,down_seq]; rfl

theorem kill (h : A.span ≤ d) (a : W.Mat X A.wire) :
    W.coeff a d ≫ₐ A.p h = 0 → V.coeff (f.app a) d ≫ₐ A.q h = 0 := by
  rw [p, q, ← Mor.seq_assoc, coeff_down, Mor.seq_assoc,
    ← Mor.seq_assoc (V.coeff ..), coeff_down, Mor.seq_assoc]
  intro ha
  have hh := A.respects a ((W.down_epic h X).cancel.mp (by rw [ha, Mor.seq_zero]))
  rw [hh, Mor.seq_zero]

theorem equal (h : A.span ≤ d) (a b : W.Mat X A.wire) :
    W.coeff a d ≫ₐ A.p h = W.coeff b d ≫ₐ A.p h →
      V.coeff (f.app a) d ≫ₐ A.q h = V.coeff (f.app b) d ≫ₐ A.q h := by
  have hh := A.kill h (a-b)
  rw [app_sub] at hh
  rw [← sub_eq_zero, ← Mor.sub_seq]
  conv => rhs; rw [← sub_eq_zero, ← Mor.sub_seq]
  exact hh

variable (hr : f.Scales r)
include hr

theorem sb (h : A.span ≤ d) :
    (len D).sb (A.q h).ker = (len C).sb (A.p h).ker * r := by
  have h₁ := congrArg (· * r) ((len C).ker_add_rk (A.p h))
  have h₂ := (len D).ker_add_rk (A.q h)
  simp only [Length.rk_epic _ (A.ep h), add_mul, ← pigment hr] at h₁
  rw [Length.rk_epic _ (A.eq' h), A.size] at h₂
  exact add_right_cancel (h₂.trans h₁.symm)

theorem ker (h : A.span ≤ d) (a : W.Mat X A.wire)
    (ha : (W.coeff a d).range = (A.p h).ker) :
    (V.coeff (f.app a) d).range = (A.q h).ker := by
  have hl := Mor.range_le_ker_iff.mpr (A.kill h a (Mor.range_le_ker_iff.mp ha.le))
  apply (len_faithful D).sb_eq hl
  rw [sb _ hr, ← ha]
  exact hr d a

omit hr [Depths C] in
private theorem codim {x y z : C} (a : Mor x y) (b : Mor y z) (h : b.Epic) :
    (len C).sb (a.range ⊔ b.ker) = (len C).rk (a ≫ₐ b) + (len C).sb b.ker := by
  rw [← b.pull_push, Length.sb_pull, h.range, inf_top_eq, Length.rk, Mor.range_seq]

theorem rk [W.Rich] (h : A.span ≤ d) (a : W.Mat X A.wire) :
    (len D).rk (V.coeff (f.app a) d ≫ₐ A.q h) =
      (len C).rk (W.coeff a d ≫ₐ A.p h) * r := by
  obtain ⟨Y,b,hb⟩ := paint (A.p h).ker
  have hh := mixed hr (d := d) a b
  rw [hb,A.ker hr h b hb,codim _ _ (A.eq' h),codim _ _ (A.ep h),add_mul,A.sb hr h] at hh
  exact add_right_cancel hh

end Pair

end OAI.NumberTheory.Langlands.Wires.MatMap.Mural

/-!
## Lifting arrows between presentations
-/

namespace OAI.NumberTheory.Langlands.Wires.MatMap.Mural

open scoped Ac
universe u v

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {W : Wires N C} {V : Wires M D} {F : AF N M}
variable {f : W.MatMap V F} {r d e : ℝ} {X Y Z : N}

open Filter

/-- Paired arrows admit a simultaneous matrix lift. -/
def Trace {x y : C} (A : Pair f r x) (B : Pair f r y)
    (g : Mor x y) (k : Mor A.obj B.obj) : Prop :=
  ∀ᶠ d in atTop, ∃ (ha : A.span ≤ d) (hb : B.span ≤ d) (m : W.Mat A.wire B.wire),
    A.p ha ≫ₐ g = W.coeff m d ≫ₐ B.p hb ∧
    A.q ha ≫ₐ k = V.coeff (f.app m) d ≫ₐ B.q hb

namespace Trace

variable {x y z : C} {A : Pair f r x} {B : Pair f r y} {J : Pair f r z}
variable {g g' : Mor x y} {k k' : Mor A.obj B.obj}

theorem mk (ha : A.span ≤ d) (hb : B.span ≤ d) (m : W.Mat A.wire B.wire)
    (hp : A.p ha ≫ₐ g = W.coeff m d ≫ₐ B.p hb)
    (hq : A.q ha ≫ₐ k = V.coeff (f.app m) d ≫ₐ B.q hb) :
    Trace A B g k := by
  filter_upwards [eventually_ge_atTop d] with e he
  refine ⟨ha.trans he, hb.trans he, m, ?_, ?_⟩
  · rw [← A.dp ha he, ← B.dp hb he, Mor.seq_assoc, hp,
      ← Mor.seq_assoc (W.coeff ..), coeff_down, Mor.seq_assoc]
  · rw [← A.dq ha he, ← B.dq hb he, Mor.seq_assoc, hq,
      ← Mor.seq_assoc (V.coeff ..), coeff_down, Mor.seq_assoc]

protected theorem id (A : Pair f r x) : Trace A A (aid x) (aid A.obj) :=
  mk le_rfl le_rfl (aid _) (by simp) (by simp)

theorem add (h : Trace A B g k) (h' : Trace A B g' k') : Trace A B (g+g') (k+k') := by
  filter_upwards [h,h'] with d ⟨ha,hb,m,hp,hq⟩ ⟨_,_,n,hp',hq'⟩
  refine ⟨ha,hb,m+n,?_,?_⟩
  · rw [Mor.seq_add,hp,hp',coeff_add,Mor.add_seq]
  · rw [Mor.seq_add,hq,hq',app_add,coeff_add,Mor.add_seq]

theorem seq {g' : Mor y z} {k' : Mor B.obj J.obj}
    (h : Trace A B g k) (h' : Trace B J g' k') : Trace A J (g ≫ₐ g') (k ≫ₐ k') := by
  filter_upwards [h,h'] with d ⟨ha,hb,m,hp,hq⟩ ⟨_,hj,n,hp',hq'⟩
  refine ⟨ha,hj,m ≫ₐ n,?_,?_⟩
  · rw [← Mor.seq_assoc,hp,Mor.seq_assoc,hp',coeff_seq,Mor.seq_assoc]
  · rw [← Mor.seq_assoc,hq,Mor.seq_assoc,hq',app_seq,coeff_seq,Mor.seq_assoc]

theorem uniq (h : Trace A B g k) (h' : Trace A B g' k') (e : g = g') : k = k' := by
  obtain ⟨d,⟨ha,hb,m,hp,hq⟩,_,_,n,hp',hq'⟩ := (Eventually.and h h').exists
  apply (A.eq' ha).cancel.mp
  rw [hq,hq']
  apply B.equal
  rw [← hp,← hp',e]

variable (hr : f.Scales r)

theorem coeff (m : W.Mat X Y) (d : ℝ) :
    Trace (plain hr d X) (plain hr d Y) (W.coeff m d) (V.coeff (f.app m) d) :=
  mk le_rfl le_rfl m (by simp [Pair.p,plain,down_refl]) (by simp [Pair.q,plain,down_refl])

theorem down (h : e ≤ d) (X : N) :
    Trace (plain hr d X) (plain hr e X) (W.down h X) (V.down h (F X)) :=
  mk le_rfl h (aid _) (by simp [Pair.p,plain,down_refl]) (by simp [Pair.q,plain,down_refl])

variable [W.Rich]
include hr

theorem rk (h : Trace A B g k) : (len D).rk k = (len C).rk g * r := by
  obtain ⟨d,ha,hb,m,hp,hq⟩ := Eventually.exists h
  rw [← Length.rk_epic_seq _ (A.ep ha), ← Length.rk_epic_seq _ (A.eq' ha),hp,hq,B.rk hr]

theorem lift (A : Pair f r x) (B : Pair f r y) (g : Mor x y) :
    ∃ k, Trace A B g k := by
  let d := max A.span B.span
  have ha : A.span ≤ d := le_max_left _ _
  have hb : B.span ≤ d := le_max_right _ _
  obtain ⟨u,hu⟩ := W.projective (W.killed_eval d B.wire) (B.ep hb) (A.p ha ≫ₐ g)
  obtain ⟨m,rfl⟩ := W.lift u
  obtain ⟨X,b,hb'⟩ := paint (A.p ha).ker
  have hp : W.coeff (b ≫ₐ m) d ≫ₐ B.p hb = 0 := by
    rw [coeff_seq, Mor.seq_assoc, hu, ← Mor.seq_assoc, Mor.range_le_ker_iff.mp hb'.le, Mor.zero_seq]
  have hq : (A.q ha).ker ≤ (V.coeff (f.app m) d ≫ₐ B.q hb).ker := by
    rw [← A.ker hr ha b hb', Mor.range_le_ker_iff,
      ← Mor.seq_assoc, ← coeff_seq, ← app_seq]
    exact B.kill hb _ hp
  obtain ⟨k,hk⟩ := (A.eq' ha).exists_desc _ hq
  exact ⟨k,mk ha hb m hu.symm hk⟩

end Trace

theorem extend [W.Rich] (hr : f.Scales r) : Nonempty f.Extension := by
  let P (x : C) := (inhabited hr x).some
  let send {x y} (A : Pair f r x) (B : Pair f r y) (g : Mor x y) :=
    (Trace.lift hr A B g).choose
  have T {x y} (A : Pair f r x) (B : Pair f r y) (g : Mor x y) :
      Trace A B g (send A B g) := (Trace.lift hr A B g).choose_spec
  let G : AF C D :=
    { obj x := (P x).obj
      map {x y} := send (P x) (P y)
      map_aid _ := (T _ _ _).uniq (.id _) rfl
      map_add _ _ := (T _ _ _).uniq ((T _ _ _).add (T _ _ _)) rfl
      map_seq _ _ := (T _ _ _).uniq ((T _ _ _).seq (T _ _ _)) rfl }
  let E d X : IsoA (G (W.eval d X)) (V.eval d (F X)) :=
    { hom := send (P _) (plain hr d X) (aid _)
      inv := send (plain hr d X) (P _) (aid _)
      hom_inv := ((T _ _ _).seq (T _ _ _)).uniq (.id _) (Mor.aid_seq _)
      inv_hom := ((T _ _ _).seq (T _ _ _)).uniq (.id _) (Mor.aid_seq _) }
  have TG {x y} (g : Mor x y) : Trace (P x) (P y) g (G.map g) := T _ _ _
  have TE d X : Trace (P _) (plain hr d X) (aid _) (E d X).hom := T _ _ _
  refine ⟨⟨G,E,?_,?_,?_⟩⟩
  · intro d X Y a
    exact ((TG _).seq (TE _ _)).uniq ((TE _ _).seq (.coeff hr a d)) (by simp)
  · intro d e h X
    exact ((TG _).seq (TE _ _)).uniq ((TE _ _).seq (.down hr h X)) (by simp)
  · rw [AF.exact_iff]
    intro x y z a b he
    rw [(len_faithful C).exact_iff] at he
    apply (len_faithful D).exact_of_rk_add
    · rw [← AF.map_seq,he.1,AF.map_zero]
    rw [(TG a).rk hr,(TG b).rk hr,← add_mul,he.2]
    exact (P y).size.symm

variable (K : f.Extension) [W.Rich]

theorem subLen (hr : f.Scales r) (p : Sb (W.eval d X)) :
    (len D).sb (K.fn.sub p) = (len C).sb p * r := by
  rw [← Length.sb_push_monic _ (K.e d X).hom_monic, ← Extension.sub]
  obtain ⟨Y,m,rfl⟩ := paint p
  rw [Extension.sub_range,Extension.arr_coeff]
  exact hr d m

theorem size (hr : f.Scales r) (x : C) : len D (K.fn x) = len C x * r := by
  obtain ⟨d,X,p,hp⟩ := Rich.cover (W := W) x
  have h₁ := congrArg (· * r) ((len C).ker_add_rk p)
  have h₂ := (len D).ker_add_rk (K.fn.map p)
  simp only [Length.rk_epic _ hp, add_mul] at h₁
  rw [Length.rk_epic _ (K.exact.map_epic hp), ← K.exact.sub_ker, subLen K hr,
    Length.iso _ (K.e d X), pigment hr] at h₂
  exact add_left_cancel (h₂.trans h₁.symm)

omit [W.Rich] in
theorem shadow (h : e ≤ d) (X : N) :
    K.fn.sub (Depths.D e (W.eval d X)) = Depths.D e (K.fn (W.eval d X)) := by
  have H : K.sub (Depths.D e (W.eval d X)) = (K.e d X).hom.push (Depths.D e _) := by
    rw [Depths.push_D _ (K.e d X).hom_epic,
      ← W.down_ker h, Extension.sub_ker, Extension.arr_down, V.down_ker]
  rw [Extension.sub] at H
  simpa only [(K.e d X).hom_monic.pull_push] using congrArg (K.e d X).hom.pull H

theorem depth (t) (x : C) : K.fn.sub (Depths.D t x) = Depths.D t (K.fn x) := by
  obtain ⟨d,X,p,hp⟩ := Rich.cover (W := W) x
  have h := (W.down_epic (le_max_left d t) X).seq hp
  rw [← Depths.push_D t h, K.exact.sub_push, shadow K (le_max_right d t),
    Depths.push_D t (K.exact.map_epic h)]

theorem unique (J : f.Extension) (p : Sb (W.eval d X)) : K.sub p = J.sub p := by
  obtain ⟨Y,m,rfl⟩ := paint p
  simp

public theorem kit : ExtensionKit where
  existence _ _ h := extend h
  properties K := ⟨fun hr => size K hr, depth K, fun J _ _ => unique K J⟩
  presents W _ _ _ := ⟨fun _ => W.lift, paint⟩

end OAI.NumberTheory.Langlands.Wires.MatMap.Mural
