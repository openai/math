module

public import OAI.NumberTheory.Langlands.Law.Binder.PP
public import OAI.NumberTheory.Langlands.Law.Low
import OAI.NumberTheory.Langlands.ActionA.CoherentOn

/-!
# PP observations

Internal to an additive shape. Keep both numerator and denominator arbitrary.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C D A B : Ac.{0}}

/-- PP subquotient: image of num modulo den. -/
structure PPObs (C : Ac.{0}) where
  x : C
  num : Binder x
  den : Binder x

/-- Pair of functors with a natural transformation. -/
structure Rail (C D : Ac.{0}) where
  left : AF C D
  right : AF C D
  wire : AT left right

abbrev running {F G : AF C D} (t : AT F G) : Rail C D := ⟨_,_,t⟩

namespace Rail

abbrev post (r : Rail C D) (F : AF D A) : Rail C A :=
  running (r.wire.post F)

abbrev pre (r : Rail C D) (F : AF A C) : Rail A D :=
  running (r.wire.pre F)

end Rail

variable [Abel A] [Measured A] [Abel B] [Measured B]

def RanksSame (F : AF C A) (G : AF C B) : Prop :=
  ∀ ⦃x y⦄ (f : Mor x y), (len A).rk (F.map f) = (len B).rk (G.map f)

namespace RanksSame

variable {F : AF C A} {G : AF C B}

theorem rfl : RanksSame F F := fun _ _ _ => Eq.refl _

theorem symm (h : RanksSame F G) : RanksSame G F :=
  fun _ _ f => (h f).symm

theorem trans {K : Ac.{0}} [Abel K] [Measured K] {H : AF C K}
    (h : RanksSame F G) (k : RanksSame G H) : RanksSame F H :=
  fun _ _ f => (h f).trans (k f)

theorem pre (h : RanksSame F G) (j : AF D C) : RanksSame (j.seq F) (j.seq G) :=
  fun _ _ _ => h _

theorem of_iso {H : AF C A} (i : AI F H) : RanksSame F H :=
  fun _ _ f => (len A).respectsSplit.sq _ _ (i.natural f)

theorem cut (h : RanksSame F G) {x : C} (V : Binder x) :
    (len A).sb (V.cut F) = (len B).sb (V.cut G) := by
  rw [V.len_cut,V.len_cut,h,h,h]

end RanksSame

namespace PPObs
variable (o : PPObs C)

@[instance_reducible]
def map (j : AF C D) : PPObs D :=
  ⟨_,o.num.map j, o.den.map j⟩

/-- Dimension in subquotient. -/
def width (F : AF C A) := gap (o.num.cut F) (o.den.cut F)

theorem width_same {F : AF C A} {G : AF C B} (h : RanksSame F G) :
    o.width F = o.width G := by
  unfold width gap
  simp only [Sb.rk_eq,← Binder.meet_cut,h.cut]

/-- Rank of induced map. -/
def pay (r : Rail C A) :=
  gap ((r.wire.app o.x).push (o.num.cut r.left)) (o.den.cut r.right)

theorem pay_gap (r : Rail C A) :
    o.pay r = gap (o.num.cut r.left) ((r.wire.app o.x).pull (o.den.cut r.right)) :=
  Mor.gap_gc ..

theorem pay_pre (j : AF C D) (r : Rail D A) : o.pay (r.pre j) = (o.map j).pay r :=
  rfl

variable (r : Rail C D)

/-- Kernel constraint. -/
def meet : Binder (r.left o.x) :=
  (o.num.map r.left).meet ((o.den.map r.right).pull (r.wire.app o.x))

/-- Scoreboard arrow. -/
def board := bip.desc (o.meet r).leg (o.meet r).var

/-- Fixed-side contribution. -/
def dues (F G : AF C A) :=
  (len A).rk (F.map (bip.desc o.num.leg o.num.var)) + (len A).rk (G.map o.den.var)

theorem dues_same {F G : AF C A} {H K : AF C B}
    (l : RanksSame F H) (r : RanksSame G K) : o.dues F G = o.dues H K := by
  rw [dues,dues,l,r]

theorem board_rk (F : AF D A) :
    (len A).rk (F.map (o.board r)) =
      o.dues (r.left.seq F) (r.right.seq F) + o.pay (r.post F) := by
  rw [pay_gap,gap,Sb.rk_eq,Sb.rk_eq]
  have h : (o.meet r).cut F =
      o.num.cut (r.post F).left ⊓ ((r.post F).wire.app o.x).pull (o.den.cut (r.post F).right) := by
    rw [meet, Binder.meet_cut, Binder.pull_cut,Binder.map_cut,Binder.map_cut]; rfl
  rw [← h, o.num.len_cut, (o.meet r).len_cut]
  have k : (len A).rk (F.map (o.meet r).var) =
      (len A).rk ((r.left.seq F).map o.num.var) + (len A).rk ((r.right.seq F).map o.den.var) := by
    rw [← Length.rk_map]
    exact (len A).respectsSplit.sq _ _
      (F.bipIso_natural (r.left.map o.num.var) (r.right.map o.den.var))
  rw [k,(r.post F).left.map_aid,F.map_aid,board,dues]
  ring!

theorem pay_same {F : AF D A} {G : AF D B} (h : RanksSame F G) :
    o.pay (r.post F) = o.pay (r.post G) := by
  have x := h (o.board r)
  rw [board_rk,board_rk,o.dues_same (h.pre _) (h.pre _)] at x
  exact add_left_cancel x

end PPObs
end OAI.NumberTheory.Langlands.Law

/-! ## Rails and pay -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C A B : Ac.{0}}

namespace Rail

structure JointIso (r s : Rail C A) where
  l : AI r.left s.left
  rgt : AI r.right s.right
  sq x : r.wire.app x ≫ₐ (rgt.app x).hom = (l.app x).hom ≫ₐ s.wire.app x

variable {r s : Rail C A}

def JointIso.post (i : JointIso r s) (F : AF A B) : JointIso (r.post F) (s.post F) where
  l := i.l.post F
  rgt := i.rgt.post F
  sq x := (F.map_seq _ _).symm.trans (by rw [i.sq, F.map_seq]; rfl)

end Rail

variable [Abel A]

theorem Binder.cut_iso {F G : AF C A} {x : C} (V : Binder x) (i : AI F G) :
    (i.app x).hom.push (V.cut F) = V.cut G := by
  apply le_antisymm (Mor.push_le_iff.mpr (V.maps i.hom))
  intro v hv
  exact ⟨_, V.maps i.inv hv, by simp⟩

variable [Measured A]

theorem push_iso_gap {x y : A} (i : IsoA x y) (S T : Sb x) :
    gap (i.hom.push S) (i.hom.push T) = gap S T := by
  rw [Mor.gap_gc,i.hom_monic.pull_push]

namespace PPObs
variable (o : PPObs C)

theorem pay_iso {r s : Rail C A} (i : r.JointIso s) : o.pay r = o.pay s := by
  rw [pay,pay,← push_iso_gap (i.rgt.app _),← Mor.seq_push,i.sq,Mor.seq_push,
    Binder.cut_iso,Binder.cut_iso]

variable [Abel B] [Measured B] {j : AF A B} {c : ℝ}

theorem dues_scale (F G : AF C A) (hj : j.Scales c) :
    o.dues (F.seq j) (G.seq j) = c * o.dues F G := by
  simp only [dues,AF.seq_map,hj.rk_mul,mul_add]

theorem pay_post (r : Rail C A) (hj : j.Scales c) :
    o.pay (r.post j) = c * o.pay r := by
  have u : (len A).rk (o.board r) = o.dues r.left r.right + o.pay r :=
    o.board_rk r (.id A)
  have v := hj.rk_mul (o.board r)
  rw [u,board_rk,o.dues_scale _ _ hj,mul_add] at v
  exact add_left_cancel v

end PPObs
end OAI.NumberTheory.Langlands.Law

/-! ## The PP upper bound -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

namespace PPObs

variable {C D A B : Ac.{0}} [Abel A] [Measured A] [Abel B] [Measured B]
variable (o : PPObs C)

def cost (F G : AF C A) (V : Binder o.x) :=
  gap (o.num.cut F) (V.cut F) + gap (V.cut G) (o.den.cut G)

theorem cost_same {F G : AF C A} {F' G' : AF C B}
    (l : RanksSame F F') (r : RanksSame G G') (V : Binder o.x) :
    o.cost F G V = o.cost F' G' V :=
  congrArg₂ (· + ·)
    (width_same ⟨_,o.num,V⟩ l) (width_same ⟨_,V,o.den⟩ r)

theorem pay_le (r : Rail C A) (V : Binder o.x) :
    o.pay r ≤ o.cost r.left r.right V :=
  (gap_triangle _ (V.cut r.right) _).trans
    (add_le_add_left (by
      rw [Mor.gap_gc]
      exact gap_anti_right (V.maps r.wire) _) _)

theorem cost_iso (F G : AF D A) {j k : AF C D} (i : AI j k) (V : Binder (j o.x)) :
    (o.map j).cost F G V = (o.map k).cost F G (V.push (i.app o.x).hom) := by
  change gap (o.num.cut (j.seq F)) _ + gap _ (o.den.cut (j.seq G)) = _
  rw [← push_iso_gap ((i.post F).app _) (o.num.cut _),
    ← push_iso_gap ((i.post G).app _) _ (o.den.cut _),
    Binder.cut_iso,Binder.cut_iso,cost,V.push_cut,V.push_cut]
  rfl

variable [Tensor A] (S : ActionA C A) (F G : AF C A)

/-- All costs at least d, normalized for coefficient lengths. -/
def Low (d : ℝ) :=
  ∀ (a : A) (V : Binder (S o.x a)), d * len A a ≤ (o.map (S.right a)).cost F G V

theorem Low.map [TensorMeasured A] {o : PPObs C} {S F G} {d : ℝ}
    (h : o.Low S F G d) (a : A) :
    (o.map (S.right a)).Low S F G (d * len A a) := by
  intro b V
  change _ ≤ (o.map ((S.right a).seq (S.right b))).cost F G V
  rw [o.cost_iso _ _ (S.assocAI a b),mul_assoc,← len_tObj]
  exact h _ _

/-- No room below any bound. -/
def Covers (r : Rail C B) :=
  ∀ (o : PPObs C) {d}, o.Low S F G d → d ≤ o.pay r

/-- All optima. -/
def Optimal (r : Rail C B) :=
  ∀ (o : PPObs C) (d : ℝ), d ≤ o.pay r ↔ o.Low S F G d

theorem Low.mono {o : PPObs C} {S : ActionA C A} {F G : AF C A} {d d' : ℝ}
    (h : o.Low S F G d) (l : d' ≤ d) : o.Low S F G d' :=
  fun a V => (mul_le_mul_of_nonneg_right l ((len A).nonneg _)).trans (h a V)

theorem low_pay (r : Rail C B)
    (l : RanksSame F r.left) (m : RanksSame G r.right)
    (k : ∀ a : A, (o.map (S.right a)).pay r = o.pay r * len A a) :
    o.Low S F G (o.pay r) := by
  intro a V
  rw [← k,cost_same _ l m]
  exact pay_le ..

end PPObs
end OAI.NumberTheory.Langlands.Law
