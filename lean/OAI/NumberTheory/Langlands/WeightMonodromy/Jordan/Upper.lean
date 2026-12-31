module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.TapeSignal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Balance
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Capacity
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tests

/-!
# Accounting for a frame

For boxes whose tests plus prefix equal frame line tests, the sum
of their tests plus back plus prefix is bounded by zero. Even when
we add fees on both sides: the same fee added to each box test.
This implies our key inequality controlling possible loss of saturation.
Proof by telescoping this fee.

We do this for general atlases; no boards here.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {T : Tube.{0}} {I : Tags}

section

variable {Q : Paper} (p : Press Q I) (S : Sheet T Q I)

private lemma full : p.Has S S.full 1 := by
  have et : p.read ⊤ = ⊤ := funext fun _ => funext fun _ => Page.read_univ _
  have e : p.mark ⊤ = 1 := funext fun _ => funext fun _ => Set.indicator_univ _
  rw [← e]
  exact Press.has_lit (by rw [et]; exact .rfl)

private lemma back : p.Has S S.back (-1) := by
  have et : p.read ⊥ = ⊥ := funext fun _ => funext fun _ => Page.read_empty _
  have e : p.mark ⊥ = 0 := funext fun _ => funext fun _ => Set.indicator_empty _
  rw [← zero_sub, ← e]
  exact Press.has_dark (by rw [et]; exact .rfl)

end

namespace Fee
variable {P : Pad} {J : Tags} {F : Fee P} {K : Kernel P}
variable {D : Sheet T P.paper I} {C : Sheet T P.paper J}

private def extraPay (F : Fee P) (C : Sheet T P.paper J) (j n : ℕ) : Pt T :=
  ((n+1)*j) • C.flag F.base + ((n+1)*j*F.bonus) • C.flag F.reserve

private lemma page (h : K ≤ F.base) {A : Pack P I} (ha : Good A) :
    ∃ (p : Press P.paper I) (k r t a : p.Window),
      p.Shows F r t ∧ p.Depicts k (blanket K) ∧ p.Depicts a A := by
  obtain ⟨p,k,r,t,-,a,hk,hr,ht,-,ha⟩ := adapt_four
    (good_blanket _) (good_blanket _) (good_blanket _) (good_blanket _) ha
    (blanket_mono h) (blanket_mono F.le) le_rfl
  exact ⟨p,k,r,t,a,⟨hr,ht⟩,hk,ha⟩

private lemma prep (h : K ≤ F.base) {A : Pack P I} (ha : Good A)
    {f} (hf : D.Finer C f) (j n : ℕ) :
    Near
      ((D.pos A + j • F.due C) + (C.flag K + n • (j • F.due C)))
      ((D.pos A + D.flag K) + F.extraPay C j n) := by
  obtain ⟨p,k,r,t,a,hs,hk,ha⟩ := page h ha
  have hK := hk.pos D
  have hA := ha.pos D
  have fee := ((hs.due D).of_near (hf.due F)).smul j
  have r' := (hs.base.pos D).of_near (hf.flag _)
  have t' := (hs.reserve.pos D).of_near (hf.flag _)
  refine ((hA.add fee).add ((hK.of_near (hf.flag K)).add (fee.smul n))).compare
    ((hA.add hK).add ((r'.smul _).add (t'.smul _))) ?_
  module

private lemma collect (C : Sheet T P.paper J) (h : K ≤ F.base) {m : ℕ} (hm : 0 < m)
    (j n : ℕ) :
    Near
      ((C.flag K + C.back) + bill .line m (C.flag K) C.full (F.extraPay C j n))
      (m • (C.flag K + (n+1) • (j • F.due C))) := by
  obtain ⟨p,k,r,t,-,hs,hk,-⟩ := page h (good_zero (I := J))
  have hK := hk.pos C
  have hE := ((hs.base.pos C).smul ((n+1)*j)).add
    ((hs.reserve.pos C).smul ((n+1)*j*F.bonus))
  have hB := (full p C).add ((hK.smul (m-1)).add (hE.smul m))
  refine ((hK.add (back p C)).add hB).compare
    ((hK.add (((hs.due C).smul j).smul (n+1))).smul m) ?_
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  module

variable {X : Atlas T P.paper} {ι : Type} [Fintype ι] [Nonempty ι]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

public theorem frame_payment (law : Framed X)
    {I : ι → Tags} {D : ∀ i, X.Shape (I i)} {A : ∀ i, Pack P (I i)}
    {line : ∀ i, Read P.paper (I i)}
    (showcase : Concert L .line (J := oneTag) (fun _ _ _ => ()) (signal K) ⊤ line)
    (good : ∀ i, Good (A i))
    (plays : ∀ i, let S := X.sheet (D i); Near (S.pos (A i) + S.flag K) (S.ev (lit (line i))))
    (h : K ≤ F.base) (bd : Bd (X.root.flag K)) (j : ℕ)
    {z} (hz : Bd z) :
    z ⬝ X.root.flag K + z ⬝ X.root.back +
      ∑ i, z ⬝ ((X.sheet (D i)).pos (A i) + j • F.due X.root)
      ≤ Fintype.card ι * (z ⬝ (j • F.due X.root)) := by
  apply fee_telescope hz bd
  intro n
  let C := X.root
  let S i := X.sheet (D i)
  let y i := (S i).pos (A i) + j • F.due C
  let E := F.extraPay C j n
  let W (k : ℕ) := C.flag K + k • (j • F.due C)
  let B := bill .line (Fintype.card ι) (C.flag K) C.full E

  have mid : ∑ i, z ⬝ y i + Fintype.card ι * (z ⬝ W n) ≤ z ⬝ B := calc
    _ = ∑ i, (z ⬝ y i + z ⬝ W n) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, z ⬝ ((S i).ev (lit (line i)) + E) := by
      refine Finset.sum_le_sum fun i _ => (pr_add ..).trans_eq ?_
      exact ((prep h (good i) (X.toRoot _) j n).trans ((plays i).add .rfl)).pr' hz
    _ ≤ _ := law (fun i => X.arrow_center (D i)) showcase
      (signal_antitone F.le) (signal_antitone h) _ _ hz
  rw [add_assoc]
  conv_rhs => rw [← pr_smul]
  exact ((add_le_add (pr_add z _ _) mid).trans (pr_add ..)).trans_eq
    ((collect C h Fintype.card_pos j n).pr' hz)

end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end

/-!
# Upper frame

Choose the high frame guaranteed by the schedule.
For any sheets carrying the frame rows, we get accounting
(`upper`) with sharp tests.
* Early phase: get the fence.
* Late phase with admissions: get a loss inequality.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T V : Tube.{0}} {z : Pt T}

namespace Program
variable (p : Program t b)

/-- Late frame sides. -/
def topSide (i : S.ι) : b.High :=
  fun n => (p.ok n).high.choose i

lemma topSide_late (i) : b.Late (p.topSide i) :=
  fun n => ((p.ok n).high.choose_spec.choose_spec.2 i).1

lemma topSide_wide (i) : p.radius (p.topSide i) ≤ t.wide :=
  fun n => ((p.ok n).high.choose_spec.choose_spec.2 i).2.1.trans ((t n).wide_le _)

abbrev topRow (i) := p.row (p.topSide i)

section

variable {I : S.ι → Tags} (f : ∀ i, Route (I i) (b.H (p.topSide i)))

lemma topConcert :
    Concert S.L .line (J := oneTag) (fun _ _ _ => ()) (signal t.pref) ⊤
      (fun i => t.line (along (f i) (p.topRow i))) := by
  refine ⟨p.k, fun n => (t n).s, fun n => (p.ok n).suffix_depth, fun n j => ?_⟩
  obtain ⟨g,hg,h⟩ := (p.ok n).high.choose_spec
  exact ⟨t.stripe n, (t.signal_pref n j).symm, Tile.full_sufStripe ..,
    g, hg, fun i x _ => ⟨_,(h i).2.2 (f i n x),rfl⟩⟩

lemma upper {X : Atlas T t.paper} (law : Framed X) (D : ∀ i, X.Shape (I i))
    (a j : ℕ) (hz : Bd z) :
    z ⬝ X.root.flag t.pref + z ⬝ X.root.back +
      ∑ i, z ⬝ (t.eye (X.sheet (D i)) (along (f i) (p.topRow i)) + j • (t.fee a).due X.root)
      ≤ Fintype.card S.ι * (z ⬝ (j • (t.fee a).due X.root)) :=
  Fee.frame_payment law (p.topConcert f)
    (fun _ => (t.soft_crate _ t.wide_nonneg).good)
    (fun i => ((p.strong _).along (f i)).line _)
    t.pref_base (t.bd_pref _) j hz

end

def fence (X : Early T t.pad b) : Fence T S.ι where
  p := X.root.flag t.pref
  back := X.root.back
  row i := t.eye (X.hi (p.topSide i)) (p.topRow i)
  bd := t.bd_pref _
  balance _ hz := by
    simpa only [zero_pt, add_zero, pr_zero, mul_zero] using!
      p.upper (fun _ _ => id) X.framed (fun i => X.high (p.topSide i)) 0 0 hz

variable {p} {X : Late T t.pad b} {a : ℕ} {ρ : H}

lemma Issued.sharp (s : p.Issued X a z ρ)
    (h : b.High) (l : b.Late h) (hw : p.radius h ≤ t.wide)
    (f : Route (b.O h) (b.H h)) (hf : ∀ n x, b.orb h n (f n x) = x) :
    p.cost * ρ ≤
      z ⬝ (t.eye (X.endSheet h l) (along f (p.row h)) + p.cost • (t.fee a).due X.root) := by
  let u := along f (p.row h)
  let A := t.crate u t.wide
  have ha := t.soft_crate u t.wide_nonneg
  have old := s.admits h l
  rw [← p.project_reps h f hf] at old
  have adm : (t.fee a).Admits (X.endSheet h l) z ρ (A ⊓ blanket t.base) p.cost :=
    old.larger (s.funded h l)
      (inf_le_inf (t.crate_mono u hw) (blanket_mono t.inner_base))
      (ha.inf (soft_blanket _)).good inf_le_right
  apply adm.bound.trans_eq
  refine Near.pr' ?_ s.root.bd
  refine ((t.fee a).test_inf _ ha (((p.strong h).along f).full _) p.cost_pos).trans ?_
  exact .add .rfl (((X.toRoot _).due _).symm.smul _)

lemma Issued.loss (s : p.Issued X a z ρ) :
    z ⬝ X.root.flag t.pref + z ⬝ X.root.back ≤
      p.factor * (z ⬝ (t.fee a).due X.root - ρ) := by
  choose f hf using fun i n => p.orb_onto (p.topSide i) n
  have h := p.upper f X.framed
    (fun i => X.orbit _ (p.topSide_late i)) a p.cost s.root.bd
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    s.sharp _ (p.topSide_late i) (p.topSide_wide i) (f i) (hf i)
  have h' := (add_le_add le_rfl hs).trans h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pr_smul] at h'
  rw [factor, Nat.cast_mul]
  linear_combination h'

end Program

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-!
# Primed states

Readiness plus nonnegative face (so saturated). Closure properties;
prefix flags are saturated; payment flags are also ready.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T V : Tube.{0}} {g : Beam T V}

namespace Program

variable {p : Program t b} {X : Early T t.pad b} {Y : Early V t.pad b}

lemma fence_copy (p : Program t b) (h : X.Maps g Y) :
    (p.fence X).Copy g (p.fence Y) where
  p := h.root.flag _
  back := h.root.back
  row _ := (h.high _).pos _

variable {x y : Pt T}

lemma Ready.copy (s : p.Ready X x) (h : X.Maps g Y) :
    p.Ready Y (g x) where
  bd := s.bd.map g
  pass i r hr := (s.pass i r hr).trans (g.gain_to s.bd ((h.high _).pos _))
  safe i _ ha le := (s.safe i ha le).trans (g.gain_to s.bd ((h.high _).neg _))

structure Primed (p : Program t b) (X : Early T t.pad b) (x : Pt T) : Prop
    extends p.Ready X x where
  sat : (p.fence X).Sat x

lemma Ready.primed (s : p.Ready X x)
    (face : 0 ≤ x ⬝ X.root.flag t.pref + x ⬝ X.root.back) :
    p.Primed X x :=
  ⟨s, s.bd, face, fun i => s.pass _ _ (p.topSide_wide i)⟩

lemma Primed.copy (s : p.Primed X x) (h : X.Maps g Y) :
    p.Primed Y (g x) := ⟨s.toReady.copy h, s.sat.map (p.fence_copy h)⟩

lemma Primed.add (s : p.Primed X x) (v : p.Primed X y) :
    p.Primed X (x+y) where
  bd := s.bd.add v.bd
  pass h r hr := (add_nonneg (s.pass h r hr) (v.pass h r hr)).trans (add_pr ..)
  safe h _ ha le := (add_nonneg (s.safe h ha le) (v.safe h ha le)).trans (add_pr ..)
  sat := s.sat.add v.sat

lemma Primed.smul (s : p.Primed X x) (n : ℕ) :
    p.Primed X (n • x) where
  bd := s.bd.smul n
  pass h r hr := by rw [smul_pr]; exact mul_nonneg (Nat.cast_nonneg n) (s.pass h r hr)
  safe h _ ha le := by rw [smul_pr]; exact mul_nonneg (Nat.cast_nonneg n) (s.safe h ha le)
  sat := s.sat.smul n

lemma primed_bary {f : S.ι → Pt T} (s : ∀ i, p.Primed X (f i)) :
    p.Primed X (bary f) where
  bd := bd_bary (fun i => (s i).bd)
  pass h r hr := (Finset.sum_nonneg (fun i _ => (s i).pass h r hr)).trans (bary_pr ..)
  safe h _ ha le := (Finset.sum_nonneg (fun i _ => (s i).safe h ha le)).trans (bary_pr ..)
  sat := Fence.sat_bary (fun i => (s i).sat)

variable (p X) {R : Kernel t.pad}

lemma flag_sat (h : t.pref ≤ R) : (p.fence X).Sat (X.root.flag R) where
  bd := t.bd_flag X.root h
  face := by
    change 0 ≤ X.root.flag R ⬝ X.root.flag t.pref + X.root.flag R ⬝ X.root.back
    rw [X.root.flag_of_le h, X.root.flag_back, add_neg_cancel]
  rows i := (X.toRoot _).flag_pos_nonneg (t.bd_flag _ h)
    (t.soft_crate _ t.wide_nonneg).good

lemma primed_flag (h : t.base ≤ R) : p.Primed X (X.root.flag R) where
  bd := t.bd_flag _ (t.pref_base.trans h)
  sat := p.flag_sat X (t.pref_base.trans h)
  pass _ _ hr := (X.toRoot _).flag_pos_nonneg (t.bd_flag _ (t.pref_base.trans h))
    (t.soft_crate _ ((p.radius_nonneg _).trans hr)).good
  safe _ _ ha le := ((X.toRoot _).flag_neg_zero (t.bd_flag _ (t.pref_base.trans h)) ha
    (le.trans (blanket_mono h))).ge

lemma primed_due (a : ℕ) : p.Primed X ((t.fee a).due X.root) :=
  (p.primed_flag X le_rfl).add ((p.primed_flag X t.base_reserve).smul a)

end Program

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
