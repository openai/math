module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Signal

/-!
# Dampers

Bound on lost-label mass for anchors in a ledger, uniform in further
till calculations. Uses the two barriers from Capacity. The barriers
are applied with **different** choices of till money units, as the
second barrier must work in the user's (arbitrary) money units.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Filter _root_.Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X Y : A.Rig}
variable {w : S.Panel → ℝ}

namespace Rig

open LinearAlgebra.Langlands

/-- An access price. -/
structure Keyhole (w : S.Panel → ℝ) (J : X.Chord) (d : X.Notes) (K : ℝ) : Prop where
  rat : RealCoeff.Rational d
  range (y : X.Fingers) : y.eval d ∈ Set.Icc 1 K
  chord : cropLine w d + X.farm.hrz w = J
  earn : cropLine w d ∈ X.farm.special.gd.weak

variable {d : X.Notes} {J : X.Chord} {K : ℝ}

lemma Keyhole.dom (h : Keyhole w J d K) : J - X.farm.hrz w ∈ X.farm.special.gd.weak := by
  rw [← h.chord, add_sub_cancel_right]
  exact h.earn

lemma Keyhole.pull (h : Keyhole w J d K) (v : A.Armed) (a : X.Arrow Y) :
    Keyhole w (a.chime J) (a.transplant.fee d) K where
  rat := (v.policy.transfer a.move).rational h.rat
  range y := by rw [a.eval_drop]; exact h.range _
  earn := by rw [← v.chimeCrop]; exact a.weak h.earn
  chord := by
    rw [← h.chord,map_add,v.chimeCrop,Arrow.chime,v.pull_hrz]

lemma keyhole (X : A.Rig) (h : S.ValidWidth w) (v : A.Armed) :
    ∃ (J : X.Chord), J ∈ X.farm.special.gd.positive ∧
      ∃ d K, Keyhole w J d K := by
  obtain ⟨f,eff,k⟩ := v.access X
  obtain ⟨r,pos,k⟩ := k h
  obtain ⟨q,qn,qr⟩ := exists_rat_btwn pos
  let g := q • f
  let d := VDivR.scalar _ + g
  have wn := v.width X h
  have gnn := eff.smul (show 0 ≤ q by exact_mod_cast qn.le)
  have rat := ((VDivR.eff_scalar _).add gnn).rational
  have earn : cropLine w d ∈ X.farm.special.gd.positive := by
    have s := X.farm.special.gd.positive.smul_mem (div_pos qn pos) k
    have b := X.farm.special.gd.weak.smul_mem
      (sub_nonneg.mpr ((div_le_one pos).mpr qr.le)) wn
    have sb := PointedCone.add_mem_algInterior s b
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ pos.ne', sub_smul, one_smul] at sb
    rw [cropLine]
    dsimp only [d,g]
    rw [map_add,Farm.cl_scalar,zero_add,← Rat.cast_smul_eq_qsmul ℝ, map_smul]
    convert sb using 1
    abel
  obtain ⟨rows⟩ := (v.policy.day X).rows
  change X.farm.param.Rows at rows
  obtain ⟨n,b⟩ := rows.bounded rat
  refine ⟨_,PointedCone.add_mem_algInterior earn wn,d,n,rat,fun y => ?_,rfl,GD.positive_weak earn⟩
  constructor
  · simp only [d,map_add,y.eval_scalar]
    exact le_add_of_nonneg_right (y.eval_nonneg gnn.effective)
  · have hi := y.eval_nonneg b.effective
    change 0 ≤ y.eval (n • VDivR.scalar _ - d) at hi
    simpa using hi

end Rig
namespace Epoch

variable (e : A.Epoch)

def Spaced (J : X.Chord) (f : X.Notes) (δ : ℝ) : Prop :=
  ∀ i, (e.seed X).load (J - X.farm.cl f) i ≠ 0 → 0 < ((e.seed X).row i).eval f →
    δ ≤ ((e.seed X).row i).eval f

lemma spacing (J : X.Chord) (f : X.Notes) :
    ∃ δ > 0, e.Spaced J f δ := by
  let g (i) := ((e.seed X).row i).eval f
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), e.Spaced J f δ := eventually_all.mpr fun i => by
    by_cases pos : 0 < g i
    · exact ((eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ _ => h.le
    exact .of_forall fun _ _ p => (pos p).elim
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and small).exists

variable {e} {J : X.Chord} {f : X.Notes} {δ : ℝ}

lemma Spaced.pull (h : e.Spaced J f δ)
    (wk : J - X.farm.cl f ∈ X.farm.special.gd.weak)
    (a : X.Arrow Y) :
    e.Spaced (a.chime J) (a.transplant.fee f) δ := by
  let L := J - X.farm.cl f
  have eq : a.chime J - Y.farm.cl (a.transplant.fee f) = a.chime L := by
    have ok : a.transplant.OK := (e.armed.policy.transfer a.move).toOK
    rw [ok.cl]; exact (map_sub a.chime _ _).symm
  unfold Spaced
  rw [eq]
  intro i ne pos
  let rise (j) := A.depth * ((e.seed Y).row j).eval (a.transplant.fee f)
  let test : ℝ → ℝ := fun x => if x = rise i then 1 else 0
  have s : 0 < ∑ j, test (rise j) * (e.seed Y).load (a.chime L) j := by
    have nn (j) : 0 ≤ (e.seed Y).load (a.chime L) j :=
      (e.seedHonest _).load_nonneg (Farm.mild_of_weak (a.weak wk) _)
    refine Finset.sum_pos' (fun j _ => mul_nonneg (by unfold test; split <;> norm_num) (nn j))
      ⟨i, Finset.mem_univ _,mul_pos (by simp [test]) (lt_of_le_of_ne (nn i) ne.symm)⟩
  have can : 0 < ∑ j, test (A.depth * ((e.seed X).row j).eval f) * (e.seed X).load L j :=
    lt_of_lt_of_eq s (e.paid.load a.move L (fun g => test (g f)))
  obtain ⟨j,-,both⟩ := Finset.exists_ne_zero_of_sum_ne_zero can.ne'
  obtain ⟨win,charged⟩ := mul_ne_zero_iff.mp both
  have r : ((e.seed X).row j).eval f = ((e.seed Y).row i).eval (a.transplant.fee f) :=
    mul_left_cancel₀ A.positive.ne' (by by_contra m; exact win (ite_eq_right m))
  rw [← r] at pos ⊢
  exact h j charged pos
/-- A damper at J whose wide price is f. -/
structure Damper (e : A.Epoch) (w) (J : X.Chord) (f : X.Notes) (D : ℝ) : Prop where
  width : S.ValidWidth w
  good : Rig.GoodFee w f
  rat : RealCoeff.Rational f
  pos : 0 < D
  ready :
    ∃ δ K d t, Rig.Keyhole w J d K ∧ e.Spaced J f δ ∧
      0 < t ∧ Till.Cash t ∧ t + t ≤ 1 ∧
      (∀ s, δ ≤ s → t * (K + s) ≤ s) ∧
      (↑S.dim + 1) / (t * t ^ S.dim) = D

lemma damper (e : A.Epoch) (hw : S.ValidWidth w) (good : Rig.GoodFee w f)
    (rat : RealCoeff.Rational f) {d K} (h : Rig.Keyhole w J d K) :
    ∃ D, e.Damper w J f D := by
  obtain ⟨δ,pos,sp⟩ := e.spacing J f
  obtain ⟨q,qp,qh⟩ := exists_rat_btwn (show (0:ℝ) < min (1/2) (δ / (2*(|K|+1))) by positivity)
  refine ⟨_,hw,good,rat,?_,δ,K,d,q,h,sp,qp,⟨q,rfl⟩,?_,?_,rfl⟩
  · positivity
  · linarith only [(lt_min_iff.mp qh).1]
  · intro s hs
    obtain ⟨half,b⟩ := lt_min_iff.mp qh
    nlinarith only [qp,hs,(lt_div_iff₀ (by positivity)).mp b, le_abs_self K,
      mul_le_mul_of_nonneg_right half.le (pos.le.trans hs)]

namespace Damper
variable {D : ℝ} (h : e.Damper w J f D)
include h

lemma dom : J - X.farm.hrz w ∈ X.farm.special.gd.weak :=
  let ⟨_,_,_,_,key,_⟩ := h.ready
  key.dom

lemma earn {g} (good : Rig.GoodFee w g) :
    J - X.farm.cl g ∈ X.farm.special.gd.weak := by
  rw [← sub_add_sub_cancel J (X.farm.hrz w)]
  exact add_mem h.dom good.earn

lemma pull (a : X.Arrow Y) : e.Damper w (a.chime J) (a.transplant.fee f) D :=
  let ⟨δ,K,_,t,key,sp,data⟩ := h.ready
  ⟨h.width,h.good.pull e.armed a,(e.armed.policy.transfer a.move).rational h.rat,h.pos,
    δ,K,_,t,key.pull e.armed a,sp.pull (h.earn h.good) a,data⟩

variable (k : A.Klavier)
include k

private lemma wide {δ} (sp : e.Spaced J f δ) (i : X.Above) :
    (X.till 1).Floor (X.hangs J) (X.note 1 f) δ i (e.seed i.val) := by
  let a := i.val.prompt i.property
  intro r charged p
  rw [k.line_note zero_lt_one,Rig.hangs_apply,map_sub,
      ← show i.val.farm.cl (a.transplant.fee f) = a.chime (X.farm.cl f) from (k.ok _).cl f] at charged
  rw [Rig.note_apply,div_one,Rig.till_look,← Rig.Arrow.eval_drop] at p ⊢
  exact sp.pull (h.earn h.good) a r charged p
variable {g : X.Notes}
variable (det : ∀ Z, (e.seed Z).Detailed) (good : Rig.GoodFee w g)
    (rat : RealCoeff.Rational g)
    (slice : ∀ y : X.Fingers, y.eval g = 0 ∨ y.eval g = y.eval f)
include det good rat slice

omit h k det good rat slice in
private lemma pos_inv (k : A.Klavier) {u} (pos : 0 < u) (i : X.Above) (c : i.val.farm.Crop) :
    (X.till u).posCharge (X.hangs J) (X.note u g) i c =
      (X.till 1).posCharge (X.hangs J) (X.note 1 g) i c := by
  rw [Till.posCharge,Till.posCharge,k.line_note pos,k.line_note zero_lt_one]
  suffices (X.till u).posRows (X.note u g) i c = (X.till 1).posRows (X.note 1 g) i c by rw [this]
  ext r
  simp [Till.posRows,Rig.note_apply,div_pos_iff_of_pos_right pos]

/-- Control at ample chord by energy at affordable width. -/
lemma widebound {u} (pos : 0 < u) :
    ∀ᶠ i : X.Above in atTop,
      (X.till u).posCharge (X.hangs J) (X.note u g) i (e.seed i.val) ≤
        D * ((e.seed i.val).delta 1 (i.val.farm.hrz w) 0
          ((i.val.prompt i.property).transplant.fee g)) := by
  obtain ⟨δ,K,d,t,key,sp,tp,tr,th,small,rfl⟩ := h.ready
  let G := X.till 1
  have wf : G.Good := k.good X zero_lt_one Till.Cash.one
  have paid := k.paid zero_lt_one h.rat
  have ok := k.gold zero_lt_one rat good.earn
  have nn : 0 ≤ X.note 1 g := fun y => by rw [Rig.note_apply,div_one]; exact good.nn _
  have sub : X.note 1 g ≤ X.note 1 f := fun y => by
    rw [Rig.note_apply,Rig.note_apply,div_one,div_one]
    rcases slice y with eq|eq
    · rw [eq]; exact h.good.nn _
    · exact eq.le
  have floor := ok.paid.floor wf paid nn sub fun y => by
    rw [Rig.note_apply,Rig.note_apply,div_one,div_one]
    exact fun p => ((slice y).resolve_left p.ne').symm
  have bar := ok.barrier wf (Rig.hangs_weak (e.armed.width X h.width)) nn
    (k.gold zero_lt_one key.rat key.earn)
    (fun y => by rw [Rig.note_apply,div_one]; exact (key.range _).1) (δ := δ) tr tp.le th
    (fun y hy => by
      apply le_trans _ (small _ hy)
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (by rw [Rig.note_apply,div_one]; exact (key.range _).2) _) tp.le)
  filter_upwards [bar,floor] with i bar floor
  have b := bar (e.seed _) (det _)
  dsimp only at b
  rw [k.line_note zero_lt_one,← map_add,← Rig.cropLine,key.chord] at b
  have u := b (floor _ (e.seedHonest _) _ _ (h.wide k sp i))
  rw [Till.cost,k.fee_note zero_lt_one,e.armed.hangsWidth i,e.seedDim,
    one_mul,← mul_assoc] at u
  rw [pos_inv k pos, div_mul_eq_mul_div, mul_comm (↑S.dim+1:ℝ), le_div_iff₀' (by positivity)]
  exact u
/-- The ration inequality. g is the fee of the lost wells, ask is
the user's test price. -/
lemma sound {u} (pos : 0 < u) (cash : Till.Cash u)
    {M ask} (admits : (X.till u).Gold M ask)
    {b} (br : Till.Cash b) (lo : ∀ y, b ≤ ask y)
    {t} (tn : 0 ≤ t) (tr : Till.Cash t)
    (dom : (X.till u).Weak (X.hangs J - t • M)) :
    ∀ᶠ i : X.Above in atTop, ∀ s : Finset (e.seed i.val).ι,
      (∀ n ∈ s,
        let y := (X.till u).look i ((e.seed i.val).row n)
        0 < y.eval g ∧ t * (ask y - b) * u ≤ y.eval g) →
      t ^ S.dim * ∑ n ∈ s, (e.seed i.val).load ((X.till u).line M ask i) n ≤
        D * ((e.seed i.val).delta 1 (i.val.farm.hrz w) 0
          ((i.val.prompt i.property).transplant.fee g)) := by
  have wf := k.good X pos cash
  have free := admits.add (wf.etch_const br.neg).valid
  rw [add_zero] at free
  have pay := k.gold pos rat (h.earn good)
  have nn : 0 ≤ X.note u g := fun y => by
    rw [Rig.note_apply]; exact div_nonneg (good.nn y) pos.le
  have cap := pay.catch wf nn free (fun y => sub_nonneg.mpr (lo y)) tr tn dom
  filter_upwards [cap,h.widebound k det good rat slice pos] with i cap wb s yes
  refine le_trans ?_ wb
  have m : (X.till u).line M (ask + fun _ => -b) i = (X.till u).line M ask i := by
    rw [Till.line,map_add,(k.fine X i).fc_const,add_zero]
    rfl
  rw [← e.seedDim i.val,← m]
  apply cap _ (det _)
  intro n hn
  rw [Rig.note_apply]
  exact ⟨div_pos (yes n hn).1 pos, (le_div_iff₀ pos).mpr (yes n hn).2⟩

end Damper
end Epoch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
