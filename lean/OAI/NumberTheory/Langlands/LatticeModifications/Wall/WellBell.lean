module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Magnet

/-!
# The magnet from one bid

The default price shifts in one tier hierarchy suffice to draw magnet
charge to terminal signals. In this use no GEN or chamber labels are
needed. All pitches, across a plaid and across epochs, can use one
fixed system of shifts. Thus also the quality parameter is fixed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Insertion

structure Bell (I : Type*) where
  T : Unit → I → ℝ
  B : ℝ
  P : ℝ
  r : ℝ

namespace Bell
variable {I : Type*} [LinearOrder I] (s : Bell I)

structure Works (K boost : ℝ) : Prop where
  tone : Hierarchy s.T 0 K
  cash (i) : Till.Cash (s.T () i)
  cashB : Till.Cash s.B
  big : 1 ≤ s.B
  lo (i) : 1 ≤ s.T () i
  hi (i) : s.T () i + 1 ≤ s.B
  cross i j : i < j → 2*K*s.P*s.T () j ≤ s.T () i
  prec : K^2 < s.P
  pitch : boost < s.P
  pos : 0 < s.r
  shallow (u) : u ≤ s.r → ∀ i, K*(s.P*s.T () i*u) ≤ 1

variable [Fintype I]

private def place (i : I) : ℕ := (Finset.univ.filter (i < ·)).card

private lemma drop {i j : I} (h : i < j) : place j < place i := by
  refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ (fun _ _ hm => h.trans hm), ?_⟩
  intro sub
  have := @sub j
  simp [h] at this

variable (I)

lemma exists_works {K : ℝ} (h : 1 ≤ K) (boost : ℝ) : ∃ s : Bell I, s.Works K boost := by
  let P := max (K^2) boost + 1
  have ks : K^2 < P := lt_add_of_le_of_pos (le_max_left ..) one_pos
  have Pp : 0 < P := lt_of_le_of_lt (sq_nonneg _) ks
  have Kp : 0 < K := one_pos.trans_le h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*K*P) 4)
  have n4 := (max_lt_iff.mp hn).2.le
  have n1 : 1 ≤ (n : ℝ) := by linarith only [n4]
  let T : Unit → I → ℝ := fun _ i => n ^ place i
  let B : ℝ := n ^ Fintype.card I + 1
  have big : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have bp := one_pos.trans_le big
  have lo (i) : 1 ≤ T () i := one_le_pow₀ n1
  have pos (i) := one_pos.trans_le (lo i)
  have hi (i) : T () i + 1 ≤ B := by
    exact add_le_add_left
      (pow_le_pow_right₀ n1 (Finset.card_le_univ (Finset.univ.filter (i < ·)))) _
  have cross {i j : I} (lt : i < j) {x} (small : x ≤ (n : ℝ)) :
      x*T () j ≤ T () i := by
    refine (mul_le_mul_of_nonneg_right small (pos j).le).trans ?_
    unfold T
    rw [← pow_succ']
    exact pow_le_pow_right₀ n1 (drop lt)
  have tone : Hierarchy T 0 K :=
    ⟨h,le_rfl,fun _ i => pos i,fun _ i => by simpa using (pos i).le,
      fun _ _ _ lt => cross lt n4,fun ne => (ne (Subsingleton.elim ..)).elim⟩
  have cash (m : ℕ) : Till.Cash ((n : ℝ)^m) := ⟨n^m,by norm_cast⟩
  let r := 1/(K*P*B)
  have den : 0 < K*P*B := by positivity
  have rp : 0 < r := div_pos one_pos den
  refine ⟨⟨T,B,P,r⟩,tone,(fun _ => cash _),(cash _).add .one,big,lo,hi,
    (fun _ _ lt => cross lt (max_lt_iff.mp hn).1.le),ks,
    lt_add_of_le_of_pos (le_max_right ..) one_pos,rp, ?_⟩
  intro u small i
  change K * (P * T () i * u) ≤ 1
  rw [← mul_assoc, ← mul_assoc]
  calc
    _ ≤ K*P*T () i*r := mul_le_mul_of_nonneg_left small (by have := pos i; positivity)
    _ ≤ K*P*B*r := by gcongr; exact (le_add_of_nonneg_right zero_le_one).trans (hi i)
    _ = 1 := mul_div_cancel₀ _ den.ne'

end Bell
namespace Bell

variable {X Z B I : Type*} [Fintype B]
variable {R : Roster} {S : Shape R} (s : Bell I)

def forge (w : Bean X B I) (π : Z → X) (m : Unit → B → ℝ) (u : ℝ) :
    Forge Z Unit I :=
  ⟨fun z => ⟨fun v i => w.blend m u (π z) v i + (s.B - s.T v i)⟩⟩

variable [Fintype I] [LinearOrder I] [Nonempty I]
variable {s} {w : Bean X B I} {π : Z → X} {m : Unit → B → ℝ} {u boost : ℝ}

omit [LinearOrder I] in
private lemma active (z : Z) (i : I) (h : i ∈ ((s.forge w π m u).grid z).close 0 ()) :
    ((),i) ∈ Forest.near s.T (w.blend m u (π z)) 0 := by
  rw [Forest.mem_near]
  intro j
  have a := (Grid.active.mp h).le.trans (Grid.bid_le _ _ j)
  change w.blend m u (π z) () i + (s.B - s.T () i) ≤
      w.blend m u (π z) () j + (s.B - s.T () j) at a
  linarith only [a]

structure Cast (F : Forge Z Unit I) (D : Till S Z) (H : D.Horizon) (w : Bean X B I)
    (π : Z → X) (s : Bell I) (u : ℝ) : Prop where
  good : F.Good D (fun _ => H) 0
  bounds (z) : F.bid () z ∈ Set.Icc 1 s.B
  reach (z) : w.F.r ≤ ties ((F.grid z).close 0) →
    ∃ n, w.F.dim n = 0 ∧ s.P * u ≤ w.reach (π z) n
variable {D : Till S Z} {L : B → D.Horizon}

lemma Works.cast (g : s.Works w.K boost) (hw : w.Law) (h : D.Good)
    (pos : 0 < u) (small : u ≤ s.r)
    (etched : w.Etched D π u L) (mix : Bean.Mix m) :
    Cast (s.forge w π m u) D (∑ b, m () b • L b) w π s u := by
  let F := s.forge w π m u
  change Cast F _ _ _ _ _ _
  have trial : w.Trial s.T 0 s.P u :=
    ⟨g.tone,pos,g.prec,fun _ => g.shallow u small,fun _ _ => g.cross⟩
  let y z := w.blend m u (π z)
  have test z : w.F.Test s.T 0 w.K (y z) (w.ready s.T s.P u (π z)) :=
    hw.test trial (mix.between pos _)
  constructor
  · refine ⟨le_rfl,fun v i => ?_⟩
    cases v
    have near := etched.near mix hw trial () i
    have t := near.add (h.etch_const (g.cashB.sub (g.cash i)))
    rw [add_zero] at t
    exact t.mono fun z hz => active z i hz
  · intro z
    obtain ⟨i,zero⟩ := (test z).unit ()
    obtain ⟨j,best⟩ := (F.grid z).best ()
    refine ⟨?_, ((F.grid z).bid_le () i).trans ?_⟩
    · rw [Forge.bid,←best]
      change 1 ≤ y z () j + (s.B - s.T () j)
      linarith only [(test z).values () j,g.hi j]
    · change y z () i + (s.B - s.T () i) ≤ s.B
      linarith only [zero,g.lo i]
  · intro z size
    let c := (F.grid z).close 0 ()
    have cp : 0 < c.card := Finset.card_pos.mpr (Grid.close_nonempty _ le_rfl _)
    have many : w.F.r + Fintype.card Unit ≤ c.card := by
      have little : w.F.r ≤ c.card - 1 := by simpa [ties] using size
      simp; omega
    have incl : c.card ≤ (Forest.near s.T (y z) 0).card :=
      Finset.card_le_card_of_injOn (Prod.mk ()) (fun i hi => active z i hi)
        (fun _ _ _ _ e => congrArg Prod.snd e)
    obtain ⟨n,term,r,-⟩ := (test z).maximal
      (le_antisymm (test z).card_near (many.trans incl))
    have pp := trial.K_pos.trans trial.prec
    exact ⟨n,term,(mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right pp.le (g.lo _)) pos.le).trans (r ())⟩

end Bell
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG Avenue Batch Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- A fixed singer (finite colors and strata) has been etched on
a rig and got the fixed broad ping wells measured. -/
structure Resound {X I : Type*} [LinearOrder I] (P : S.Plaid) (w : Bean X P.B I)
    (v : Avenue A.D S) (p : Birch A) (boost : ℝ)
    (Y : A.Rig) (π : Y.Fingers → X) (ping : v.Spot → Y.Notes) : Prop where
  etched {u} : 0 < u → Till.Cash u →
    w.Etched (Y.till u) π u (fun b => Y.hangs (Y.farm.hrz b.val))
  records : v.ping.Receipted (fun _ => A.ceiling) ping p
  loud (n) : w.F.dim n = 0 → ∀ y, ∃ i, w.reach (π y) n ≤ boost * y.eval (ping i)

namespace Epoch
variable (e : A.Epoch) {X Y : A.Rig}

lemma charge_nonneg {w} {f : X.Notes} (fee : Rig.GoodFee w f) j :
    0 ≤ e.charge w f j :=
  (e.seedHonest X).load_nonneg (Farm.mild_of_weak fee.earn _)

lemma paid_with {u} {f : X.Notes} (fee : Rig.GoodFee u f) (g : X.Arrow Y)
    (j) (h : e.charge u (g.transplant.fee f) j ≠ 0) :
    ∃ i, e.charge u f i ≠ 0 ∧ ∀ d, Rig.value (g.transplant.fee d) ((e.seed Y).row j)
      = Rig.value d ((e.seed X).row i) := by
  classical
  let key i d := Rig.value d ((e.seed X).row i)
  let μ i d := Rig.value (g.transplant.fee d) ((e.seed Y).row i)
  let test z := if μ j = z then (1:ℝ) else 0
  by_contra! bad
  have nn := e.charge_nonneg (fee.pull e.armed g)
  have pos := (nn j).lt_of_ne (Ne.symm h)
  let line := Rig.cropLine u f
  have eq : ∑ i, test (μ i) * (e.seed Y).load (g.chime line) i =
      ∑ i, test (key i) * e.charge u f i :=
    e.paid.load g.move line test
  unfold line at eq
  rw [e.armed.chimeCrop] at eq
  have zero (i) : test (key i) * e.charge u f i = 0 := by
    by_cases ne : e.charge u f i ≠ 0
    · obtain ⟨d,b⟩ := bad i ne
      have diff : μ j ≠ key i := fun e => b (congrFun e d)
      rw [show test (key i) = 0 from ite_eq_right diff,zero_mul]
    · rw [not_ne_iff.mp ne,mul_zero]
  have sum : 0 < ∑ i, test (μ i) * e.charge u (g.transplant.fee f) i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (by unfold test; split <;> simp) (nn i))
      ⟨j,Finset.mem_univ _,mul_pos (by simp [test]) pos⟩
  exact (not_le_of_gt sum) (eq.trans (Finset.sum_eq_zero fun _ _ => zero _)).le

end Epoch

variable {X I : Type*} [LinearOrder I] [Fintype I] [Nonempty I]
variable {P : S.Plaid} {w : Bean X P.B I}
variable {v : Avenue A.D S} {p : Birch A} {boost : ℝ}
variable {Y : A.Rig} {π : Y.Fingers → X} {ping : v.Spot → Y.Notes}
variable {s : Bell I} {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
variable (hw : w.Law) (dim : w.F.r = S.dim) (g : s.Works w.K boost)
variable (c : Resound P w v p boost Y π ping)

omit [Fintype I] [Nonempty I] in
private lemma chooseMoney (g : s.Works w.K boost) {ε x : ℝ} (pos : 0 < ε) (xp : 0 < x)
    (A : Ordnance S) (t : A.Tuned) :
    ∃ u : ℝ, Till.Cash u ∧ 0 < u ∧ u ≤ s.r ∧
      Arcade.Allows (R := R) A.ceiling (A.depth*u) ∧
      x * (A.depth*u*s.B) ≤ ε := by
  have dp := A.positive
  have bp := one_pos.trans_le g.big
  obtain ⟨u,up,lt⟩ := exists_rat_btwn
    (lt_min (lt_min g.pos (by norm_num : (0:ℝ) < 1/4))
      (div_pos pos (show 0 < x*A.depth*s.B by positivity)))
  obtain ⟨r,dep⟩ := t.note
  rw [lt_min_iff,lt_min_iff] at lt
  refine ⟨u,.cast _,up,lt.1.1.le,
    ⟨⟨r*u, by rw [dep,Rat.cast_mul]; ring⟩,mul_pos dp up, ?_⟩, ?_⟩
  · unfold ceiling
    rw [← mul_one_div A.depth]
    exact mul_le_mul_of_nonneg_left lt.1.2.le dp.le
  · refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp lt.2.le)
    exact le_of_eq (by ring)

include hw dim g c

lemma Resound.magnets
    (k : A.Klavier) (t : A.Tuned)
    (sell : p.Sells e μ a) (det : ∀ X, (e.seed X).Detailed)
    (boost_pos : 0 < boost)
    {w₀} (paints : P.Admits w₀) {ε x : ℝ} (pos : 0 < ε) (xp : 0 < x) :
    ∃ m : Magnet v, m.Shines p e w₀ ε x (s.B)⁻¹ := by
  obtain ⟨m,paint,wid,spare,gross⟩ := paints ε pos
  obtain ⟨u,cash,up,ur,qlo,small⟩ := chooseMoney g pos xp A t
  have mix : Bean.Mix (fun _ : Unit => m) :=
    ⟨fun _ => paint.cash, fun _ => paint.nn, fun _ => paint.mass⟩
  let D := Y.till u
  have : D.filter.NeBot := k.many
  have h : D.Good := k.good Y up cash
  let L := Y.hangs (Y.farm.hrz (P.mix m))
  let F := s.forge w π (fun _ => m) u
  have cast : Bell.Cast F D L w π s u := by
    unfold L
    rw [Shape.Plaid.mix,map_sum,map_sum]
    simp only [map_smul]
    exact g.cast hw h up ur (c.etched up cash) mix
  have gold := cast.good.bid h ()
  obtain ⟨i,counts,weak,rat,measure⟩ :=
    ((cast.good.counts h).and ((gold.global h).and (gold.paid.fee h))).exists
  let X₀ := i.val
  let m₀ := i.val.prompt i.property
  let f : X₀.Notes := D.fee i (F.bid ())
  let P₀ (j) := m₀.transplant.fee (ping j)
  have hor : L i = X₀.farm.hrz (P.mix m) := e.armed.hangsWidth i _
  have low y : A.depth*u ≤ Rig.value f y := by
    refine mul_le_mul_of_nonneg_left ?_ A.positive.le
    rw [show y.eval f = u * F.bid () (D.look i y) from measure y]
    exact le_mul_of_one_le_right up.le (cast.bounds _).1
  have high (y) : Rig.value f y ≤ A.depth*u*s.B := by
    unfold Rig.value
    rw [show y.eval f = u * F.bid () (D.look i y) from measure y,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (cast.bounds _).2 qlo.2.1.le
  have fee : Rig.GoodFee (P.mix m) f :=
    ⟨fun y => nonneg_of_mul_nonneg_right (qlo.2.1.le.trans (low y)) A.positive,
      by rw [← hor]; exact weak⟩
  refine ⟨⟨X₀, f, P.mix m, A.depth*u, P₀⟩, wid,spare,fee,rat,qlo,gross,low, ?_, ?_,
    c.records.on sell m₀, ?_⟩
  · intro y
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (one_pos.trans_le g.big)).mpr (high y)
  · exact fun y => (mul_le_mul_of_nonneg_left (high y) xp.le).trans small
  intro Z a j nz
  obtain ⟨r,nonzero,eq⟩ := e.paid_with fee a j nz
  let seed := e.seed X₀
  let z := m₀.drop (seed.row r)
  have wt : F.weight D (fun _ => L) i = Rig.cropLine (P.mix m) f := by
    simp only [Forge.weight, Fintype.sum_unique,Rig.cropLine,hor]
    rfl
  obtain ⟨n,term,reach⟩ := cast.reach z (by
    rw [dim,← e.seedDim X₀]
    exact (counts seed (det _)).detect r (by rw [wt]; exact nonzero))
  obtain ⟨j',lj⟩ := c.loud n term z
  refine ⟨j',?_⟩
  change A.depth * u < Rig.value (a.transplant.fee (m₀.transplant.fee (ping j'))) _
  rw [eq,m₀.value]
  exact mul_lt_mul_of_pos_left ((mul_lt_mul_iff_right₀ boost_pos).mp
    ((mul_lt_mul_of_pos_right g.pitch up).trans_le (reach.trans lj))) A.positive

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir

open Ordnance

variable {R : Roster} {S : Shape R}
variable {P : S.Plaid} {X I : Type*} [LinearOrder I] {w : Bean X P.B I}
variable {n : ℕ} {spots : Fin n → S.Coast}
variable {r : Reservoir} {a : Aperture S} {boost : ℝ}

structure Pitch (A : Ordnance S) (p : A.Birch) (e : A.Epoch) (μ : Set A.D.D → ℝ)
    (P : S.Plaid) (w : Bean X P.B I) (spots : Fin n → S.Coast)
    (a : Aperture S) (boost : ℝ) : Prop where
  sell : p.Sells e μ a
  mirrors : p.Mirrors
  nonneg (V) : V ∈ A.D.plaques.large → 0 ≤ μ V
  det (Y) : (e.seed Y).Detailed
  keys : A.Klavier
  hears (v : S.Depths) :
    ∃ Y π ping, Resound P w ⟨n,spots,v⟩ p boost Y π ping

structure Pitchy (r : Reservoir) (P : S.Plaid) (w : Bean X P.B I)
    (spots : Fin n → S.Coast) (a : Aperture S) (boost : ℝ) : Prop where
  law : w.Law
  dim : w.F.r = S.dim
  apart : Pairwise (fun i j => (spots i).Apart (spots j))
  pos : 0 < boost
  strain : ∀ ⦃A : Ordnance S⦄, A.Tuned →
    ∀ ⦃ν e⦄, r.accept (A := A) ν e →
      ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ → ∃ p, Pitch A p e μ P w spots a boost

lemma Pitchy.shines [Fintype I] [Nonempty I] (h : Pitchy r P w spots a boost)
    {U} (compact : IsCompact U)
    (valid : ∀ u ∈ U, S.ValidWidth u) (paint : ∀ u ∈ U, P.Admits u) :
    ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
  obtain ⟨s,g⟩ := Bell.exists_works I h.law.big boost
  let Q : Plaza S :=
    ⟨n,spots,h.apart,(s.B)⁻¹,inv_pos.mpr (one_pos.trans_le g.big),
      inv_le_one_of_one_le₀ g.big,g.cashB.inv⟩
  suffices Q.Illuminates r a U from this.shines compact valid
  intro A tn ν e acc μ am
  obtain ⟨p,t⟩ := h.strain tn acc am
  refine ⟨p,t.sell,t.mirrors,t.nonneg,t.det,t.keys,
    fun v u hu ε x pos xp => ?_⟩
  obtain ⟨_,_,_,c⟩ := t.hears v
  exact c.magnets h.law h.dim g t.keys tn t.sell t.det h.pos (paint u hu) pos xp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
