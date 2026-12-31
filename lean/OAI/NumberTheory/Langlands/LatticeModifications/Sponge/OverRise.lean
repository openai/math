module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
public import OAI.NumberTheory.Langlands.ULPlan.TotalJump
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Cast
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Deficit
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Burn
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weave

/-!
# Transport through enlargement

The annual packet evaluations on old admissible inventory agree,
including multiplication. Again use unary drifts; no need to cross
new arbitrary packets in the reverse direction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
## Revisions preserve knots and multiplication
-/

section
open PIT Supply
open scoped Ac

private lemma same_lift {J : Type} [Finite J] {C : Ac.{0}} {A B : C}
    {X Y : J → C} {f : ∀ j, Mor A (X j)} {g : ∀ j, Mor B (Y j)}
    (a : A = B) (h : ∀ j, ArrowEq (f j) (g j)) :
    ArrowEq (bipro.lift f) (bipro.lift g) := by
  cases a
  cases show X = Y from funext fun j => (h j).tgt
  cases show f = g from funext fun j => (h j).eq
  exact .refl _

private lemma same_inter {C : Ac.{0}} [Tensor C] {A B D E F G : C}
    (x : B = F) (y : E = G) :
    ArrowEq (tInterchange A B D E).hom (tInterchange A F D G).hom := by
  cases x
  cases y
  exact .refl _

private lemma same_batten {B : Bench} (p : Lamp B) {X Y Z X' Y' Z' : B.N}
    {q : Mor (X ⊗ₒ Y) Z} {r : Mor (X' ⊗ₒ Y') Z'}
    (x : X = X') (y : Y = Y') (z : ArrowEq q r) (U : p.Cut X) :
    (ULPlan.jump _ _).push (batten p q U) =
      batten p r ((ULPlan.jump _ _).push U) := by
  cases x
  cases y
  cases z.tgt
  rw [z.eq, ULPlan.jump_self, ULPlan.jump_self, Mor.aid_push, Mor.aid_push]

variable {I : Type} {M : Machine I} {i : I} {R : M.Revision}
variable {B : Tokens} (e : (M.R i).Covers (R i) B)
variable {s t : Pkt (M.N i) PIT.Grade} (xs : s.Housed B) (yt : t.Housed B)
include e xs yt

theorem same_knot (j k) :
    ArrowEq ((M.R i).knot (s.term j) (t.term k)) ((R i).knot (s.term j) (t.term k)) :=
  (same_inter (e.obj (xs j)) (e.obj (yt k))).seq
    ((e.mul rfl (xs j) (yt k)).wl rfl)

theorem same_mult :
    ArrowEq (M.mult i s t) ((M.revise R).mult i s t) := by
  unfold Machine.mult
  refine same_lift (congrArg₂ (· ⊗ₒ ·) (Machine.same_wire e xs) (Machine.same_wire e yt)) ?_
  rintro ⟨j,k⟩
  exact ((Machine.same_off e xs j).tensor (Machine.same_off e yt k)).seq
    (same_knot e xs yt j k)

theorem revise_batten (p : Lamp (M.bench i)) (U : p.Cut (M.wire i s)) :
    (ULPlan.jump _ _).push (batten p (M.mult i s t) U) =
      batten p ((M.revise R).mult i s t) ((ULPlan.jump _ _).push U) :=
  same_batten p (Machine.same_wire e xs) (Machine.same_wire e yt)
    (same_mult e xs yt) U

end

/-!
## Annual arm correspondence on a climb
-/

section
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m n : L.Records} {X Y : Batch (e.machine m).N}

open ULPlan

def Steps (U : UFrame I) (A : Arm (e.lamp m) X) (B : Arm (e.lamp n) X) : Prop :=
  ∀ᶠ i in U.f, (jump _ _).push (A i) = B i

lemma steps_right (U : UFrame I) (n : L.Records) (A : Arm (e.lamp m) X) :
    ∃ B : Arm (e.lamp n) X, Steps U A B :=
  ⟨fun i => (jump _ _).push (A i), .of_forall fun _ => rfl⟩

private lemma jump_rev {C : Ac} [Abel C] {x y : C} (a : x = y) (b : Sb y) :
    (jump x y).push ((jump y x).push b) = b := by
  cases a
  rw [jump_self, Mor.aid_push, Mor.aid_push]

lemma steps_left (h : climbs e m n U X) (B : Arm (e.lamp n) X) :
    ∃ A : Arm (e.lamp m) X, Steps U A B :=
  ⟨fun i => (jump _ _).push (B i), h.mono fun i a => jump_rev a (B i)⟩

variable {A : Arm (e.lamp m) X} {B : Arm (e.lamp n) X}

lemma Steps.fringe (c : Collars e U m n) (x : Homes e U m X) (y : Homes e U m Y)
    (s : Steps U A B) :
    Steps U ((fusion (e.machine m) X Y).fringe A)
      ((fusion (e.machine n) X Y).fringe B) := by
  unfold Steps Pattern.fringe at *
  filter_upwards [s, c, x, y] with i a g l r
  rw [← a]
  exact revise_batten (M := e.machine m) (R := (e.machine n).R) g l r _ _

variable [Serre.Available.{0}]

local notation "P" => plank U (e.lamp m)

lemma Steps.push (h : climbs e m n U X) (k : (P).ok (glow (e.lamp m) X)) (s : Steps U A B) :
    (climb h).hom.push ((P).totalSub _ A) = (P).totalSub _ B := by
  have l : (P).ok (glow (e.lamp n) X) := ranked_ok_congr h k
  have t := (P).totalSub_push _ _ k l (fun _ => jump _ _) A
  refine t.symm.trans ?_
  rw [totalSub_eq _ _ l, totalSub_eq _ _ l]
  exact congrArg _ (sub_congr_ae _ _ s)

theorem Cushion.climb_iff
    (c : Collars e U m n) (x : Homes e U m X) (y : Homes e U m Y)
    (z : climbs e m n U (X.mul Y))
    (k : Lined U (e.lamp m) (fusion (e.machine m) X Y))
    {D : Sb (meal U (e.lamp m) (X.mul Y))}
    {D' : Sb (meal U (e.lamp n) (X.mul Y))}
    (matchK : (climb z).hom.push D = D') (t r : ℝ) :
    Cushion (fusion (e.machine m) X Y) D t r ↔
      Cushion (fusion (e.machine n) X Y) D' t r := by
  have h := c.climbs x
  have move {A : Arm (e.lamp m) X} {B : Arm (e.lamp n) X} (s : Steps U A B) :
      (t * rk ((P).totalSub _ A) ≤
        gap ((P).totalSub _ ((fusion (e.machine m) X Y).fringe A)) D + r) ↔
      (t * rk ((P).totalSub _ B) ≤
        gap ((P).totalSub _ ((fusion (e.machine n) X Y).fringe B)) D' + r) := by
    rw [← matchK, ← s.push h k.fit, rk_monic (climb h).hom_monic,
        ← (s.fringe c x y).push z k.fitZ, Mor.gap_gc, (climb z).hom_monic.pull_push]
  constructor
  · intro p B
    obtain ⟨A,s⟩ := steps_left h B
    exact (move s).mp (p A)
  · intro p A
    obtain ⟨B,s⟩ := steps_right U n A
    exact (move s).mpr (p B)

end

/-!
## PG invariant on changing to a larger face
-/

section
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m n : L.Records} {X Y : Batch (e.machine m).N}

variable {S T : Finset ℕ} {F G : Face} {x y : Qty} {a b : ℝ}

lemma Beat.homes (h : Beat (e.machine m) (m.station U F) S T x y a b X Y) :
    Homes e U m X ∧ Homes e U m Y ∧ Homes e U m (X.mul Y) := by
  obtain ⟨_,_,l⟩ := h.left
  obtain ⟨_,_,r⟩ := h.right
  obtain ⟨_,_,_,both⟩ := h.both
  exact ⟨homes_swell ((onSlots_restart U m rfl).swell l),
         homes_swell ((onSlots_restart U m rfl).swell r), homes_swell both⟩

variable [Serre.Available.{0}]

lemma cast_climb (h : climbs e m n U X)
    (k : (plank U (e.lamp m)).ok (glow (e.lamp m) X)) :
    Cast id U U (e.lamp m) (e.lamp n) X X where
  code := .of_forall fun _ => Set.Subset.rfl
  fits := ULPlan.ranked_ok_congr h k
  length := (len _).iso (climb h)

variable {Z : Type} {r : Recipe U (e.lamp m) Z} {r' : Recipe U (e.lamp n) Z}
variable {z : Z} {w : Qty → Prop} {t δ : ℝ}
variable (j : Jacquard (e.harbor U F m) S T x y)
variable (k : Jacquard (e.harbor U G n) S T x y)

private lemma price_climb
    (f : Follow (m.station U F) (n.station U G) id)
    (c : Collars e U m n) (o : RiseCross e F m n w r r') (wide : w (x+y))
    (h : Beat (e.machine m) (m.station U F) S T x y a b X Y) (z : Z) (t δ : ℝ) :
    Beat (e.machine n) (n.station U G) S T x y (a * j.rateX k) (b * j.rateY k) X Y ∧
    (Physical (p := e.lamp m) X Y (r.k (x+y) _ z) t δ ↔
      Physical (p := e.lamp n) X Y (r'.k (x+y) _ z) t δ) := by
  have l := h.lined j.fabric
  obtain ⟨hx,hy,hz⟩ := h.homes
  have tx := cast_climb (c.climbs hx) l.fit
  have ty := cast_climb (c.climbs hy) l.fitY
  have tz := cast_climb (c.climbs hz) l.fitZ
  refine ⟨castBeat j k f h tx ty tz, ?_⟩
  unfold Physical
  rw [tx.length, ty.length]
  obtain ⟨_,_,_,both⟩ := h.both
  exact Cushion.climb_iff c hx hy (c.climbs hz) l (o wide both _ z) _ _

include j k

theorem pg_rise {p : e.Buttons} {d : ℕ → ℕ}
    (hx : Primed U p d F m) (hy : Primed U p d G n)
    (dr : Drifts (n.station U G) r' S T x y)
    (s : Rise U F m G n) (o : RiseCross e F m n w r r') (wide : w (x+y)) :
    PG (m.station U F) r z S T x y t δ ↔
    PG (n.station U G) r' z S T x y t δ := by
  have f := s.follow hy
  have c := s.collars hx hy
  have rx := j.rateX_pos k
  have ry := j.rateY_pos k
  constructor
  · intro pg
    refine PG.via k.fabric dr ?_
    intro a b ha hb
    have a' := div_pos ha rx
    have b' := div_pos hb ry
    obtain ⟨X,Y,h⟩ := j.duets.exists a' b'
    obtain ⟨g,i⟩ := price_climb j k f c o wide h z t δ
    rw [div_mul_cancel₀ _ rx.ne', div_mul_cancel₀ _ ry.ne'] at g
    exact ⟨_, _, g, i.mp (pg a' b' h)⟩
  · intro pg a b X Y ha hb h
    obtain ⟨g,i⟩ := price_climb j k f c o wide h z t δ
    exact i.mpr (pg (mul_pos ha rx) (mul_pos hb ry) g)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
