/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tariff
public import OAI.NumberTheory.RankCircuits.Assembly.Dance

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ Collision Ballet
variable {ε : ℝˢ} (p : Pace ε) (d : Recipe) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "obj" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0


section
omit [PlaceAPI]

lemma budget_ok (i : d.Reg) : 0 < budget q i ∧ budget q i ≤ d.radius q i / 12 := by
  have a : 0 < 8*(1+q.C)*(q.δ d) := by cash [q.clip,q.δ_pos d]
  have b : 8*(1+q.C)*(q.δ d) ≤ q.D d / 12 := by
    cash [q.bank,q.clip,q.δ_pos d] unfold [Strip.D]
  cases i
  · rw [budget,Recipe.radius,q.scale d]
    constructor
    · cash [d.casts]
    · linear_combination (d.N:ℝ)*b
  · exact ⟨a,b⟩

lemma penalty_ok (z : Archive) [PlaceAPI] (j : d.Run) :
    budget q (some j) * 12 * (overhead z * (q.blemish/q.vol))
      ≤ overhead z * q.loss d / d.N := by
  have a := (budget_ok d q (some j)).2
  rw [Recipe.radius] at a
  have t : q.store * (q.blemish/q.vol) ≤ q.loss d :=
    by cash [q.store_pos,q.loss_floor d]
  rw [q.scale d] at t
  have bp := q.blemish_pos
  have vp := q.vol_pos
  have o : 0 < overhead z := one_pos.trans_le (over_bounds z).1
  rw [le_div_iff₀ (by linarith [d.casts] : (0:ℝ)<d.N)]
  linear_combination (overhead z)*t + (overhead z*(q.blemish/q.vol)*d.N*12)*a
end

namespace Cab
variable (F : Cab z) (G : Gear z.rankR) (χ : Window.Color)

local notation "dp" => F.dance G d q ε
local notation "U" => F.twist χ (q.slot ε)

def turnstile (ε : ℝˢ) : d.Reg → (z.main.X (q.slot ε)).Aut
  | none => 1
  | some _ => F.twist χ (q.slot ε)

/-- Marked goal in actual units. -/
abbrev target (ε : ℝˢ) (j : d.Run) :=
  F.mark d q (j.val+1) ε (q.slot ε) • F.ideal d q j ε χ

/-- Reference in scaled units. -/
def Ready (R : d.Reg → (obj).Flag) : Prop :=
  ∀ i, (R i).Fits deskScale ∧ (R i).nd ((dp).center i) ≺ 1

local notation "ut" => Cab.turnstile d q F χ ε

lemma tw_self (i) : ut i * ut i = 1 := by
  cases i
  · simp [turnstile]
  · exact F.twist_sq χ _

include p

variable [Passage]

lemma tw_center (i) :
    ((ut i) • (dp).center i).nd ((dp).center i) ≺ 1 := by
  cases i with
  | none => rw [turnstile,one_smul,Flag.nd_self]; trop only
  | some j =>
    have k := F.twist_entry d q j (ε:=ε) («s»:=s)
      (by trop only [p]) (ns_std (Param.y 0)) (by trop only [p.site q]) χ
    change gR.Tiny (((ut (some j)) • (dp).center (some j)).nd ((dp).center (some j))).val at k
    rtrop only [k]

lemma tw_ready {R : d.Reg → (obj).Flag}
    (h : Ready d q F G R) :
    Ready d q F G (fun i => (ut i) • R i) := by
  intro i
  let C := (dp).center i
  refine ⟨(h i).1.map (ut i).cutMap,?_⟩
  have w := Flag.nd_triangle ((ut i) • R i) ((ut i) • C) C
  rw [show ((ut i) • R i).nd ((ut i) • C) = (R i).nd C from (ut i).nd_move ..] at w
  unfold C at w
  trop only [(h i).2,w,tw_center p d q F G χ i,
    ((ut i) • R i).nd_nonneg ((dp).center i)]

lemma ante_tw (j : d.Run) :
    ((dp).ante (some j)).Fits deskScale ∧
      deskScale.Tiny ((U • (dp).ante (some j)).nd ((dp).ante (some j))).val := by
  have ns : NS G.ex := ns_std _
  have k := F.twist_entry d q j (ε:=ε) («s»:=s)
    (by trop only [p]) ns (by trop only [p.site q]) χ
  have b : (F.base ε G.ex s).Fits deskScale := by
    rw [F.base_eq p.eps]
    exact ((F.lamp_box s ns).fits (by trop only)).scale (by trop only [p])
  exact ⟨b.map (F.mark d q (j.val+1) ε s).cutMap, k.mono (by trop only)⟩

local notation "cst" => Ballet.cost (z.torque.body (q.slot ε) 0) ε G.m

def changeOne (i) (R T : (obj).Flag) :=
  cst T ((dp).post i) - cst R ((dp).ante i)

lemma tw_all (R T : d.Reg → (obj).Flag) (r : Ready d q F G R)
    (t : ∀ i, (T i).Nudged (R i) (std (budget q i))) :
    Capped ((∑ i, changeOne d q F G i ((ut i) • R i) ((ut i) • T i)) -
      ∑ i, changeOne d q F G i (R i) (T i)) (overhead z * q.loss d) := by
  rw [← Finset.sum_sub_distrib,Fintype.sum_option, turnstile,one_smul,one_smul,sub_self,zero_add]
  have pos : (0:ℝ) < d.N := by linarith [d.casts]
  rw [show overhead z * q.loss d = ∑ _ : d.Run, overhead z * q.loss d / d.N by
    simp [Recipe.Run]; field_simp]
  apply Capped.sum
  intro j _
  obtain ⟨x,n⟩ := ante_tw p d q F G χ j
  exact (twist_cost p q F χ (r _).1 (t _) (budget_ok d q (some j)).1 x n G.m).mono
    (penalty_ok d q z j)

theorem perform_tw (K) (k : (dp).Perform (body) G.m K)
    (R : d.Reg → (obj).Flag) (r : Ready d q F G R) :
    ∃ T : d.Reg → (obj).Flag,
      (∀ i, (T i).Nudged (R i) (std (budget q i))) ∧
      (∀ j, (T (some j)).nd ((target d q F χ ε j).scale ε⁻¹ (by trop only [p])) ≺ 1) ∧
      Capped (∑ i, changeOne d q F G i (R i) (T i)) ((K + overhead z) * q.loss d) := by
  let S := fun i => (ut i) • R i
  have h : Ready d q F G S := tw_ready p d q F G χ r
  obtain ⟨B,n,g,c⟩ := k S (fun i => (h i).1.up (by trop only)) (fun i => (h i).2)
  have b (i) : (ut i) • S i = R i := by rw [←mul_smul,tw_self,one_smul]
  refine ⟨fun i => (ut i) • B i,fun i => ?_,fun j => ?_,?_⟩
  · rw [← b i]; exact (n i).move _
  · let X := B (some j)
    let Y := (dp).goal j
    let Z := (target d q F χ ε j).scale ε⁻¹ (by trop only [p])
    have i : (U • X).nd (U • Y) ≺ 1 := by
      rw [show (U • X).nd (U • Y) = X.nd Y from (U).nd_move ..]
      exact g j
    have e' : gR.Tiny ((U • Y).nd Z).val :=
      F.twist_goal d q j (by trop only [p]) χ G.ex
    change (U • X).nd Z ≺ 1
    rtrop only [i,e',(U • X).nd_triangle (U • Y) Z,(U • X).nd_nonneg Z]
  · have dlt := tw_all p d q F G χ S B h n
    change Capped (∑ i, changeOne d q F G i (S i) (B i)) _ at c
    simp_rw [b] at dlt
    have t := c.add dlt
    rw [add_sub_cancel,←add_mul] at t
    exact t
