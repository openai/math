module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.TraceSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Squeeze
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Test
import OAI.NumberTheory.Langlands.GaloisReciprocity.BoxScaling.Packing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Evaluated codimensions through restriction and deleting morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {v : Place R} {X Y Z X' : R.C}
variable {a b c d : ℝ} {x : Sb (v.reduce a b X)} {y : Sb (v.reduce c d X)}

lemma PlainPair.translate (h : PlainPair x y) (k : width a b = width c d) :
    v.translate k X x = y := by
  rcases h with ⟨t,rfl,rfl⟩
  induction t with
  | var x => exact x.elim
  | top => exact map_top (v.translate k _)
  | bot => exact map_bot (v.translate k _)
  | @sup X f g s t =>
    let x : Sb (v.reduce a b _) := (plain v a b).term f
    let y : Sb (v.reduce a b _) := (plain v a b).term g
    change _ = ((plain v c d).term f ⊔ (plain v c d).term g)
    rw [← s, ← t]
    have e := map_sup (β := Sb (v.reduce c d X)) (v.translate k X) x y
    exact e
  | @inf X f g s t =>
    let x : Sb (v.reduce a b _) := (plain v a b).term f
    let y : Sb (v.reduce a b _) := (plain v a b).term g
    change _ = ((plain v c d).term f ⊓ (plain v c d).term g)
    rw [← s, ← t]
    have e := map_inf (β := Sb (v.reduce c d X)) (v.translate k X) x y
    exact e
  | map f _ t => exact (v.translate_push k f _).trans (congrArg _ t)
  | pre f _ t => exact (v.translate_pull k f _).trans (congrArg _ t)

lemma Halo.translate (h : Halo x y) (k : width a b = width c d) :
    v.translate k X x = y := by
  have r (x) : rk (v.translate k X x) = rk x := v.deg_translate k x
  have i : Isometry (v.translate k X) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    change rdist _ _ = rdist _ _
    simp only [rdist, gap, ← map_inf, r]
  rcases h with ⟨_,_,p,q,u⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (i.continuous.continuousAt.tendsto.comp p) q (.of_forall fun n => (u n).translate k)


variable (e : v.Eval)
namespace EvalGap
variable (hx : v.IsLocal X) (hy : v.IsLocal Y) (hz : v.IsLocal Z) (hx' : v.IsLocal X')
include hx

lemma sum (x y : Sb X) :
    e.gap ⊤ y = e.gap x y + e.gap ⊤ (y ⊔ x) := by
  rw [e.gap_eq hx, e.gap_eq hx, e.gap_eq hx, top_sup_eq, top_sup_eq, sup_comm x]
  ring

include hy
lemma range (f : Mor X Y) (y) :
    e.gap f.range y = e.gap ⊤ (f.pull y) := by rw [← Mor.push_top,e.gap_gc hx hy]

lemma iso {f : Mor X Y} (i : f.IsIso) {x y} (p : f.push x = y) :
    e.gap ⊤ x = e.gap ⊤ y := by
  rw [← p, ← i.epic.range, range e hx hy,Mor.pull_push,i.monic.ker,sup_bot_eq]

include hz
lemma short {f : Mor X Y} {g : Mor Y Z} (s : ShortExactA f g) (y) :
    e.gap ⊤ y = e.gap ⊤ (f.pull y) + e.gap ⊤ (g.push y) := by
  rw [sum e hy f.range y, range e hx hy, ← s.epic.range,
    range e hy hz, Mor.pull_push, s.exact.range]

lemma halves (f : Mor X Z) (g : Mor Y Z) (sp : ⊤ ≤ f.range ⊔ g.range) (z) :
    e.gap ⊤ z ≤ e.gap ⊤ (f.pull z) + e.gap ⊤ (g.pull z) := by
  rw [sum e hz f.range z,range e hx hz,← range e hy hz]
  have t : g.range ⊔ (z ⊔ f.range) = ⊤ :=
    top_unique (sp.trans (sup_le (le_sup_right.trans le_sup_right) le_sup_left))
  have d : e.gap ⊤ (z ⊔ f.range) = e.gap g.range (z ⊔ f.range) := by
    rw [e.gap_eq hz,e.gap_eq hz,t,top_sup_eq]
  rw [d]
  gcongr
  exact e.gap_mono hz le_rfl le_sup_left

include hx'
lemma deletion (f : Mor X Y) (g : Mor X' Z) (del : Mor Y Z)
    (k : f.range ≤ del.ker) (m : g.range ≤ del.range)
    {y z} (send : del.push y ≤ z) :
    e.gap ⊤ (f.pull y) + e.gap ⊤ (g.pull z) ≤ e.gap ⊤ y := by
  rw [sum e hy f.range y, range e hx hy, ← range e hx' hz]
  gcongr
  refine (e.gap_mono hz m (le_refl z)).trans ?_
  rw [range e hy hz]
  exact e.gap_mono hy le_rfl (sup_le (Mor.push_le_iff.mp send)
    (k.trans (by rw [← Mor.pull_bot]; exact del.pull_mono bot_le)))

end EvalGap

open Filter MeasureTheory
open scoped Topology

structure EvalBeat (f : v.Eval → ℝ) (a : ℝ) : Prop where
  cont : Continuous f
  good : Integrable f v.law
  avg : (∫ e, f e ∂v.law) = a

namespace EvalBeat
variable {f g : v.Eval → ℝ}

lemma add (h : EvalBeat f a) (k : EvalBeat g b) :
    EvalBeat (f+g) (a+b) :=
  ⟨h.cont.add k.cont,h.good.add k.good,by rw [← h.avg, ←k.avg]; exact integral_add h.good k.good⟩

lemma sub (h : EvalBeat f a) (k : EvalBeat g b) :
    EvalBeat (f-g) (a-b) :=
  ⟨h.cont.sub k.cont,h.good.sub k.good,by rw [← h.avg, ←k.avg]; exact integral_sub h.good k.good⟩

lemma len (h : v.IsLocal X) : EvalBeat (fun e : v.Eval => e.len X) (v.len X) :=
  ⟨Place.Eval.continuous_len v X,v.integrable_len _,v.integral_len h⟩

lemma eq (h : EvalBeat f a) (k : EvalBeat g b) (le : f ≤ g) (rev : b ≤ a) : f = g := by
  funext e
  by_contra ne
  have d := k.sub h
  have p := integral_pos_of_integrable_nonneg_nonzero (x := e)
    d.cont d.good (sub_nonneg.mpr le) (sub_ne_zero.mpr (Ne.symm ne))
  rw [d.avg] at p
  exact rev.not_gt (sub_pos.mp p)

lemma merge (h : EvalBeat f a) (k : EvalBeat g b) (eq : a = b) (c : ℝ)
    (approach : ∀ t, 0 < t → ∃ u, EvalBeat u (a+t*c) ∧ f ≤ u ∧ g ≤ u) : f = g := by
  let r := ∫ e, (f ⊔ g) e ∂v.law
  have m : EvalBeat (f ⊔ g) r := ⟨h.cont.sup k.cont,h.good.sup k.good,rfl⟩
  have le (t) (p : 0 < t) : r ≤ a+t*c := by
    obtain ⟨u,z,e,d⟩ := approach t p
    rw [← z.avg]
    exact integral_mono m.good z.good (sup_le e d)
  have lo : r ≤ a := by
    simpa using ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const c |>.const_add a)
      (eventually_nhdsWithin_of_forall le)
  exact (h.eq m le_sup_left lo).trans (k.eq m le_sup_right (eq ▸ lo)).symm

end EvalBeat

lemma EvalBeat.cauchy {f : ℝ → ℝ} (nn : ∀ x, 0 < x → 0 ≤ f x)
    (add : ∀ x y, 0 < x → 0 < y → f (x+y) = f x + f y)
    (x) (hx : 0 < x) : f x = x * f 1 := by
  obtain ⟨c, -, -, h⟩ := BoxScaling.Plus.rate (fun x y a b => (add x y a b).ge) nn
  have val (z) (hz : 0 < z) : f z / z = c := by
    have pos (n : ℕ) : 0 < z / 2^n := by positivity
    have t : Tendsto (fun n : ℕ => z / 2^n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),.of_forall pos⟩
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (h.comp t)
      (.of_forall fun n => ?_)
    change f z / z = f (z / 2^n) / (z / 2^n)
    induction n with
    | zero => simp
    | succ n ih =>
      let y := z / 2^(n+1)
      have u : z / 2^n = y + y := by unfold y; rw [pow_succ]; ring
      rw [ih,u,add y y (pos _) (pos _)]
      change _ = f y / y
      have : 0 < y := pos _
      field_simp
  rw [mul_comm, ← div_eq_iff hx.ne',val x hx, ← val _ one_pos,div_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Duration, age and band laws of evaluated cuts
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T : ETape P L} {p : Nat.Primes}

structure Drum (t : Terrain) (T : ETape P L) (p : Nat.Primes) where
  valid : T.Valid
  test : Slot.Test t T p
  flat : Slot.Flat test
  low (X : t.Frame L) (w) {a b c} : a ≤ b → b ≤ c →
    ((P.place p).slide a c b c (T.S X w).obj).push (test X w a c) = test X w b c
  halo (X : t.Frame L) (w) {a b c d} : a ≤ b → d - c = b - a → Halo (test X w a b) (test X w c d)
  away (X : t.Frame L) {q u w a b} : q ≠ p → u ≤ w → a ≤ b →
    (T.radSR p q X u w a b).push (test X w a b) = test X u a b
  send (X : t.Frame L) {u w a b} : u ≤ w → a ≤ b →
    (T.radSR p p X u w a b).push (test X w a b) ≤ test X u a b
  r : ℝ
  len (X : t.Frame L) (w) {a b} : a ≤ b →
    (P.place p).len (test X w a b).obj = r * ((b - a) * X.val.mass)


namespace Drum
variable (D : Drum t T p) (e : (P.place p).Eval)
variable (X : t.Frame L) {a b c d : ℝ}

def hit (w a b) := e.gap ⊤ (D.test X w a b)
def beat := D.hit e X 0 0 1

local notation "loc" => Place.isLocal_reduce _ _ _ _

lemma nn (w a b) : 0 ≤ D.hit e X w a b := e.gap_nonneg loc ..

lemma repeat_hit (w) (ab : a ≤ b) (k : d-c = b-a) :
    D.hit e X w c d = D.hit e X w a b := by
  have u := e.gap_translate (show width a b = width c d by simp [width,k]) ⊤ (D.test X w a b)
  rwa [map_top,(D.halo X w ab k).translate] at u

lemma add_hit (w) (ab : a ≤ b) (bc : b ≤ c) :
    D.hit e X w a c = D.hit e X w a b + D.hit e X w b c := by
  have s := (P.place p).slide_short ab bc (T.S X w).obj
  have u := EvalGap.short e loc loc loc s (D.test X w a c)
  rwa [D.flat.pre X w ab bc, D.low X w ab bc] at u

lemma width_hit (u w) (ab : a ≤ b) :
    D.hit e X w a b = D.hit e X u a b := by
  obtain ⟨q,ne⟩ := exists_ne p
  wlog le : u ≤ w generalizing w u
  · exact (this w u (le_of_not_ge le)).symm
  exact EvalGap.iso e loc loc (D.valid.fit.radR_iso ne X le ..) (D.away X ne le ab)

lemma hit_eq (w) (ab : a ≤ b) :
    D.hit e X w a b = (b-a) * D.beat e X := by
  rcases ab.eq_or_lt with rfl|ab
  · linarith [D.add_hit e X w (le_refl a) (le_refl a)]
  rw [D.width_hit e X 0 w ab.le,
    ← D.repeat_hit e X 0 ab.le (sub_zero _)]
  unfold beat
  refine EvalBeat.cauchy (fun x _ => D.nn e X 0 0 x) (fun x y hx hy => ?_) _ (sub_pos.mpr ab)
  rw [D.add_hit e X 0 hx.le (le_add_of_nonneg_right hy.le),
    D.repeat_hit e X 0 hy.le (show x+y-x = _ by ring)]

lemma gap_hit (w) (ab : a ≤ b) :
    D.hit e X w a b =
      (b-a) * (T.mult * X.val.mass) - e.len (D.test X w a b).obj := by
  have u : e.len (⊤ : Sb (P.reduce p a b (T.S X w).obj)).obj =
      e.len (P.reduce p a b (T.S X w).obj) := e.subrank_top loc
  rw [hit,e.gap_eq loc, top_sup_eq, u, e.len_reduce,← Bundle.rank_eq_rk,D.valid.rankS,width,max_eq_left (sub_nonneg.mpr ab)]

lemma pulse : EvalBeat (fun e => D.beat e X) ((T.mult-D.r)*X.val.mass) := by
  let y := D.test X 0 0 1
  let M := P.reduce p 0 1 (T.S X 0).obj
  have a := EvalBeat.len (show (P.place p).IsLocal M from loc)
  have b := EvalBeat.len ((show (P.place p).IsLocal M from loc).of_monic y.incl_monic)
  have eq : (fun e => D.beat e X) = (fun e : (P.place p).Eval => e.len M) -
      (fun e => e.len y.obj) := by
    funext e
    rw [beat, hit,e.gap_eq loc, top_sup_eq,Pi.sub_apply]
    exact congrArg₂ _ (e.subrank_top loc) rfl
  have rank : (T.mult-D.r)*X.val.mass = (P.place p).len M - (P.place p).len y.obj := by
    unfold y M
    rw [D.len X 0 zero_le_one, Place.len_reduce, ← Bundle.rank_eq_rk,D.valid.rankS]
    norm_num [Arith.width,sub_mul]
  rw [eq,rank]
  exact a.sub b

lemma halves {X Y Z : t.Frame L} (s : SplitFrame X Y Z) :
    D.beat e X = D.beat e Y + D.beat e Z := by
  refine congrFun ((D.pulse X).eq ((D.pulse Y).add (D.pulse Z)) ?_ ?_) e
  · intro u
    have sep := D.valid.fit.sep_red s 0 p zero_le_one
    have h := EvalGap.halves u loc loc loc _ _ sep.span.ge (D.test X 0 0 1)
    have hy : (T.resR p X Y 0 0 1).pull (D.test X 0 0 1) = _ :=
      D.flat.res 0 s.cle zero_le_one
    have hz : (T.resR p X Z 0 0 1).pull (D.test X 0 0 1) = _ :=
      D.flat.res 0 s.dle zero_le_one
    rwa [hy,hz] at h
  · rw [s.mass,mul_add]

lemma mono {X Y : t.Frame L} (le : X ≤ Y) : D.beat e X ≤ D.beat e Y := by
  unfold beat hit
  rw [← D.flat.res 0 le zero_le_one, ← EvalGap.range e loc loc]
  exact e.gap_mono loc le_top le_rfl

end Drum

end OAI.NumberTheory.Langlands.GaloisReciprocity
