module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Cup
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Kitchen.Catering
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Carpus
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# Unary pie service
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Engine Rates Marks Pie

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {G : Garland a ss ι} {M : Marks a} {b : ℕ}
    {p : Nat.Primes} {l : S.Scope p}


namespace Garland

variable (G p)

private def stove (c : Code G.Socket b) : Kitchen G G.marks G.Socket b where
  tray := G.cup p false
  kit i := Cup.kit G p false i c.lever (c.gear i)

variable {G p} [Fintype ι]
    (c : Code G.Socket b) {D : ℕ}

local notation "K₀" => stove G p c
local notation "q" => zoom p D

private def Matches (D : ℕ) (f : G.Chart b) (p : Nat.Primes) :=
  ∀ s k, f.part s k = ((stove G p c).kit k).score (zoom p D) s

private def Tap (p : Nat.Primes) (K : ℝ) :=
  ∀ s : G.marks.Song b, (∀ x, (s x).Viable) → ¬ (∀ x, (s x).Terminal) →
  ∃ i, ∀ t : G.marks.Song b, (∀ x, (t x).Terminal) →
    let kit := (stove G p c).kit i
    1/K ≤ kit.tip s - kit.tip t

open Filter

private lemma design (hg : G.Good p) (hq : Pie.Big b q) :
    ∃ (c : Code G.Socket b) (f : G.Chart b), Matches c D f p ∧
      ∀ᶠ K in atTop, Tap c p K := by
  obtain ⟨d,h⟩ := Code.exists_good (G.scan p) hq hg.resolves
    (fun x => Fintype.card (S.Idx x.1))
  let k := stove G p d
  refine ⟨d, ⟨⟨_, h.inj, h.mono.strictMono_of_injective h.inj⟩,
    fun s i => (k.kit i).score q s, ?_⟩, fun _ _ => rfl, ?_⟩
  · intro s
    exact Finset.sum_congr rfl (fun i _ => Cup.score ..)
  unfold Tap
  refine eventually_all.mpr (fun s => ?_)
  by_cases hs : (∀ x, (s x).Viable) ∧ ¬(∀ x, (s x).Terminal)
  swap
  · exact Eventually.of_forall fun _ h₁ h₂ => (hs ⟨h₁,h₂⟩).elim
  by_cases ex : ∃ t : G.marks.Song b, ∀ x, (t x).Terminal
  swap
  · obtain ⟨x,_⟩ := not_forall.mp hs.2
    obtain ⟨i, _⟩ := hg.atom_onto x
    exact Eventually.of_forall fun _ _ _ => ⟨i,fun t h => (ex ⟨t,h⟩).elim⟩
  obtain ⟨t,ht⟩ := ex
  have ne : ¬∀ x, (t x).Agree (s x) 1 := by
    intro e
    refine hs.2 fun x => (hs.1 x).2.2 ?_
    rw [← Hasse.Sig.agree_succ.mp (e x) [] le_rfl]
    exact (ht x).zero
  obtain ⟨i,hi⟩ := h.tap (fun x => (ht x).minimal (hs.1 x)) ne

  have eq (s : G.marks.Song b) :
      (k.kit i).tip s = d.lever.rise 0 * (G.scan p i).trial s (d.gear i) 0 := by
    rw [Pan.Kit.tip, sum_unary (pair := (k.tray i).pan.pair) rfl]
    rfl
  have gt : 0 < (k.kit i).tip s - (k.kit i).tip t := by
    rw [eq, eq, sub_pos]
    exact mul_lt_mul_of_pos_left hi (zero_lt_one.trans_le (d.lever.one _))
  filter_upwards [tendsto_inv_atTop_zero.eventually (ge_mem_nhds gt)] with K hK _ _
  refine ⟨i, ?_⟩
  intro t' ht'
  obtain rfl : t' = t := funext fun x => (ht' x).unique (ht x)
  rw [one_div]
  exact hK

variable (p)

private def serve (o : G.Order b) : (K₀).Order where
  dose := o.dose
  e i := Cup.slice G p false i o.toCommand (o.y i) (o.portion i)

private lemma use (hq : Pie.Big b q) (o : G.Order b) :
    (serve p c o).use q = o.use :=
  (Finset.sum_congr rfl (fun _ _ => Cup.use hq)).trans (Pie.sum_point _)

variable {p} {f : G.Chart b}

private lemma fare (matchScores : Matches c D f p)
    (o : G.Order b) (t) (r : G.marks.Invoice b) :
    o.bill p f t r =
      ∑ i, ((serve p c o).e i).fare ((K₀).kit i) q t r 0 := by
  rw [Order.bill, Command.fare, tally_hope,
    Chart.partialScore, Chart.partialScore, tally_apply, tally_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Eq.trans ?_ (Cup.fare ..).symm)
  simp only [Order.use, Pi.mul_apply, smul_eq_mul, matchScores _ _]
  unfold Cup.spot atom
  ring_nf
  rfl


private lemma annual {L K} (matchScores : Matches c D f p) (tap : Tap c p K)
    (clean : (K₀).Clean p D L K)
    {F₀} {v : PieSeason} {m} (op : (K₀).Open l D L K F₀ {1} v m) :
    Issues l f D L K F₀ v m := by
  intro w tag J _ o C _ _ dose req
  have lp := zero_le_one.trans clean.one
  let bake := fun j => serve p c (o j)
  let detects (j) (i) := ∀ t : G.marks.Song b, (∀ x, (t x).Terminal) →
    let kit := (K₀).kit i
    1/K ≤ kit.tip (o j).aim - kit.tip t
  obtain ⟨mark,same,focus⟩ : ∃ mark : C → J × G.Socket, (∀ i j, mark i = mark j) ∧
      ∀ a, (bake (mark a).1).Focus v.B dose (mark a).2 ∧ detects (mark a).1 (mark a).2 := by
    cases isEmpty_or_nonempty C
    · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
    obtain ⟨j,hj,ej⟩ := req.focus
    obtain ⟨i,di⟩ := tap _ hj.viable hj.nonterminal
    exact ⟨fun _ => (j,i), fun _ _ => rfl, fun _ =>
      ⟨⟨rfl,rfl,congrFun hj.full i,hj.dose,ej⟩,di⟩⟩
  obtain ⟨r,cat⟩ := op.cater tag bake mark dose (by
    refine ⟨req.few, ?_, req.sum, ?_, req.count, same, fun a => (focus a).1⟩
    · intro j
      have h := req.regular j
      exact ⟨fun i => rfl, fun i => Cup.valid lp (zero_le_one.trans op.one)
        h.toRegular (h.wage i) (h.portion i)⟩
    · simp_rw [bake, use p c op.big]; exact req.capacity)
  refine ⟨r, cat.layout, cat.tint, ?_⟩
  intro u hu
  obtain ⟨P,W,pw,plan⟩ := cat.plan u hu 1 rfl
  refine ⟨P,W,pw, ?_⟩
  intro X hx y lit
  obtain ⟨helps,block⟩ := plan X hx (fun _ => Cup.aligned) y lit
  constructor
  · refine helps.mono ?_
    rintro exact _ ⟨t, ht, i, he, small, recs, rfl⟩
    exact ⟨t,ht, fun h => (he h).1, _,
      fun j => ⟨i j, fun _ => 0, fun h _ => (he h).2 j,
        fun a => Cup.bite (clean.good a) (small j) (recs j),
        fare c matchScores (o j) t (i j)⟩, rfl⟩
  · rintro ⟨s,term,recs⟩
    refine block (fun a => ⟨⟨s,0⟩, 0, ?_, (focus a).2 _ term⟩)
    have tax := (req.regular (mark a).1).tax
    refine Cup.bite (clean.good _) (fun _ => ?_) ?_
    · have ta := (inv_pos.mpr (zero_lt_one.trans_le op.one)).trans_le tax.1
      simp only [Pi.zero_apply, mul_zero]
      exact mul_nonneg (sq_nonneg _) ta.le
    · intro d
      rw [show (Invoice.mk s 0).cost u = 0 from funext (fun _ => mul_zero _)]
      refine (recs d).mono ?_
      rw [pow_succ (cap v.s) 2, mul_comm _ u, mul_left_comm K]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left tax.2 (zero_le_one.trans op.guard)).trans op.room)
          (sq_nonneg _)) hu.1.le

end Garland

public theorem Garland.transfer_of [HaveTrajectory] [HaveRep] [HaveBridge]
    (engine : Engine.API) : Garland.TransferAPI where
  yearly := by
    intro _ _ _ _ p l b D sz _ _ _ _ G hg
    obtain ⟨c,f,matchScores,T⟩ := Garland.design hg
      (Pie.Big.mk sz.large (by unfold zoom; positivity))
    refine ⟨f, ?_⟩
    intro L hL
    obtain ⟨K,t,hK,clean⟩ := (T.and ((Filter.eventually_ge_atTop 1).and
      ((G.stove p c).eventually_clean (fun _ => Garland.Cup.good hg l.kinematics)
        D hL))).exists
    exact ⟨K,hK,fun F => (Kitchen.yearly_open engine l.kinematics l.heights sz hg
      clean hK F (isCompact_singleton (x := 1))).mono
      (fun _ _ => Garland.annual c matchScores t clean)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
