module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Recite

/-!
# Adapting nudge scripts to finer tags
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed
open Polynomial

structure Tag (T : Trait S) (N : Precision S) where
  u : Trait S
  n : Precision S
  a : S.Panel → Polynomial R.k
  b : S.Panel → Polynomial R.k
  diff (i) : u.q i - T.q i = Precision.power X (N i) * a i
  lift (i) : Precision.power X (n i) = Precision.power X (N i) * b i

def Tag.refl (T : Trait S) (N : Precision S) : Tag T N :=
  ⟨T,N,fun _ => 0,fun _ => 1,
    fun _ => by rw [sub_self, mul_zero],
    fun _ => (mul_one _).symm⟩

namespace Adapt

lemma cancel {C : Type*} [CommRing C] [IsReduced C] {x y z : C}
    (hx : z ∣ x) (hy : z ∣ y) (e : x*z=y*z) : x = y := by
  rw [← sub_eq_zero, ← sq_eq_zero_iff]
  obtain ⟨a,h⟩ := dvd_sub hx hy
  calc
    _ = (x-y)*(z*a) := by rw [← h,sq]
    _ = 0 := by rw [← mul_assoc,sub_mul,e,sub_self,zero_mul]

variable (u : Tag T N) (m : ℕ) {A B : R.Alg} (t : R.Coord A) (e : S.inputs A)

lemma dvd (n) : R.margin m t ∣ R.relaxed m t n := by
  cases n with
  | none => exact dvd_zero _
  | some n =>
    have h : 1 < R.p ^ (m+1) * (n : ℕ) :=
      (one_lt_pow₀ (Fact.out : R.p.Prime).one_lt (Nat.succ_ne_zero _)).trans_le
        (Nat.le_mul_of_pos_right _ n.pos)
    exact dvd_pow_self _ (Nat.sub_pos_of_lt h).ne'

lemma eval_power (n) :
    aeval t (Precision.power (X : Polynomial R.k) n) = Precision.power t n := by
  cases n <;> simp [Precision.power]

lemma relaxed_lift (i) :
    R.relaxed m t (N i) * aeval t (u.b i) = R.relaxed m t (u.n i) := by
  have : IsReduced (R.Coord A) :=
    (isReduced_iff_pow_one_lt R.p R.prime.out.one_lt).mpr fun _ hx =>
      (PerfectRing.bijective_frobenius (R := R.Coord A) («p» := R.p)).injective
        (hx.trans (zero_pow R.prime.out.ne_zero).symm)
  refine cancel (dvd_mul_of_dvd_left (dvd m t _) _) (dvd ..) ?_
  rw [mul_right_comm, R.relaxed_mul, R.relaxed_mul]
  simpa only [map_mul,eval_power] using congrArg (aeval t) (u.lift i).symm

def adjust : S.inputs A :=
  fun i => R.margin m t * aeval t (u.a i) + aeval t (u.b i) * e i

lemma adjust_head (i) :
    T.input.app t i + R.relaxed m t (N i) * (R.margin m t * aeval t (u.a i)) =
      u.u.input.app t i := by
  rw [← mul_assoc,R.relaxed_mul,← eq_sub_iff_add_eq']
  simpa only [map_mul,map_sub,eval_power] using! congrArg (aeval t) (u.diff i).symm

lemma adjust_nudge :
    T.nudge N m t (adjust u m t e) = u.u.nudge u.n m t e := by
  funext i
  change T.input.app t i + R.relaxed m t (N i) * (_+_) = _
  rw [mul_add,← add_assoc,adjust_head,← mul_assoc,relaxed_lift]
  rfl

lemma map_adjust (f : A ⟶ B) :
    S.inputs.map f (adjust u m t e) =
      adjust u m (R.line.map f t) (S.inputs.map f e) := by
  funext i
  unfold adjust
  rw [← Ground.map_margin]
  let g := (core.map R.p f).hom
  change g (_ + _) = g _ * aeval (g t) _ + aeval (g t) _ * _
  simp only [map_add,map_mul,aeval_algHom_apply]
  rfl

lemma adjust_zero : adjust u m (0 : R.Coord A) 0 = 0 := by
  funext i
  change R.margin m 0 * _ + _ * 0 = 0
  rw [Ground.margin_zero,zero_mul,mul_zero,add_zero]

variable (Y : O.job.Lift)

def adaptWind : wind Y ⟶ wind Y where
  app x := (x.1, adjust u m (Y.job.t.app x.1) x.2)
  naturality f x := by
    refine Prod.ext rfl ?_
    change adjust u m (Y.job.t.app (Y.space.map f x.1)) _ =
      S.inputs.map f (adjust u m _ _)
    erw [map_adjust, Y.job.t.naturality]
    rfl

lemma adapt_gust (x : wind Y A) :
    (gust T N Y m).app ((adaptWind u m Y).app x) = (gust u.u u.n Y m).app x :=
  adjust_nudge ..

def adapt : sway u.u u.n Y m ⟶ sway T N Y m where
  app z := ⟨(adaptWind u m Y).app z.src,z.actor,by rw [adapt_gust]; exact z.fits⟩
  naturality _ _ := Reframe.Arrow.ext ((adaptWind ..).naturality ..) rfl

lemma adapt_rocked :
    adapt u m Y ≫ rocked .. = rocked u.u u.n Y m := by
  ext
  exact O.lift_congr (adapt_gust ..) rfl rfl

variable {Y m}

def retag (s : Script T N Y m) : Script u.u u.n Y m where
  dst := adapt u m Y ≫ s.dst
  over := by rw [Category.assoc,s.over,adapt_rocked]

end Adapt

open Adapt

structure Program (T : Trait S) (N : Precision S) (Y : O.job.Lift) (m : ℕ) extends Script T N Y m where
  theater (T : Trait S) : TheaterOf O T
  noble : Y.Noble

namespace Program

variable [LiftAPI R.toGround] {Y : O.job.Lift} {m : ℕ} (p : Program T N Y m)
  (u v : Tag T N)

abbrev play : Model O u.u :=
  (retag u p.toScript).model (p.theater _) p.noble

lemma loose : (p.play u).Loose u.n := Script.loose ..

abbrev gs := (p.play u).special.gd

def via : (p.play u).gd.arr ⟶ sway T N Y m :=
  Script.silence .. ≫ adapt u m Y

lemma tgt : p.via u ≫ p.dst = (p.play u).gd.tgt := rfl

abbrev set (Y : O.job.Lift) := pb Y.map O.spIncl
abbrev setting (Y : O.job.Lift) : set Y ⟶ S.inputs :=
  pb.snd .. ≫ S.zeroInput _
abbrev part (Y : O.job.Lift) := Reframe.arrows O.level (setting Y)

def cue : part Y ⟶ sway T N Y m :=
  (p.play u).gdSp.arr ≫ p.via u

lemma cue_src {A} (x : part Y A) :
    ((p.cue u).app x).src = (x.src.1.1,0) := by
  refine Prod.ext rfl ?_
  change adjust u m (O.t.app (Y.map.app x.src.1.1)) 0 = 0
  have e : Y.map.app x.src.1.1 = x.src.1.2.1 := x.src.2
  rw [e, x.src.1.2.2, adjust_zero]


lemma cue_actor {A} (x : part Y A) : ((p.cue u).app x).actor = x.actor :=
  Actor.lower_refl _

lemma cue_same {A} (x : part Y A) :
    (p.cue u).app x = (p.cue v).app x :=
  Reframe.Arrow.ext ((p.cue_src u x).trans (p.cue_src v x).symm)
    ((p.cue_actor u x).trans (p.cue_actor v x).symm)

def finale : Reframe O.level (setting Y) :=
  (p.play u).special.act

lemma fst {A} (x : part Y A) :
    ((p.finale u).tgt.app x).1.1 = p.dst.app ((p.cue u).app x) := rfl

lemma snd {A} (x : part Y A) :
    ((p.finale u).tgt.app x).1.2 = O.spAct.act x.actor x.src.1.2 x.fits := rfl

lemma end_same {A} (x : part Y A) :
    (p.finale u).tgt.app x = (p.finale v).tgt.app x := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [fst, fst, p.cue_same u v]
  · rw [snd, snd]

lemma equiv : (p.finale u).Equivariant (p.finale v) (𝟙 _) :=
  Reframe.equivariant_mk (fun _ => rfl) (fun a x h => p.end_same u v ⟨x,a,h⟩)

def swap :
    Special.Map (.refl O) (p.play u).special (p.play v).special where
  map := 𝟙 (set Y)
  over := rfl
  equivariant := p.equiv u v

lemma arr {A} (x : part Y A) :
    ((p.swap u v).gdMap.arr.app x : part Y A) = x :=
  Reframe.Arrow.ext rfl (Actor.lower_refl _)

end Program
end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
