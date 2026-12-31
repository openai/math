module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Park
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Klavier

/-!
# Well batches at an aperture

Paper 4. Preparatory results for visibility aperture uniformity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Ordnance Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
variable {p : Birch A} {e : A.Epoch} {a : Aperture S} {μ : Set A.D.D → ℝ}
variable {s r k : ℝ}

namespace Avenue

variable {D : Setting R} (v : Avenue D S)
variable (a)

def Width (w : S.Panel → ℝ) (k : ℝ) : Prop :=
  ∃ t : v.Spot → ℝ, (∀ i, 0 < t i) ∧ (∀ i, k ≤ t i * a.rate (v.depot i)) ∧
    S.ValidWidth (w - (∑ i, t i) • S.principal)

structure Sound (r s z : ℝ) : Prop extends v.Valid where
  pos : 0 < s
  lo i j : s ≤ v.w i j
  room : 0 < r
  hi i j : r * v.w i j ≤ z

variable {a}

namespace Batch
variable {v} {I : Type} (b : v.Batch I)

lemma Valid.indep (h : v.Valid) {b : v.Batch I} (hb : b.Valid) (d : I → ℝ) :
    Pairwise (fun i j => (b.basin i (d i)).Independent (b.basin j (d j))) := by
  intro i j ne
  by_cases ij : b.spot i = b.spot j
  · exact .inr ⟨congrArg v.depot ij,hb.apart ne ij⟩
  · exact .inl (h.apart ij)

end Batch

namespace Batch
variable {v : Avenue A.D S} {I : Type} {X Y : A.Rig} (b : v.Batch I)
variable (d : I → ℝ) (f : I → X.Notes)

def Receipted (p : Birch A) : Prop :=
  ∀ i, p.tells X (f i) (b.basin i (d i))

variable {b d f}

def price [Fintype I] (f : I → X.Notes) (l : I → ℝ) := ∑ i, l i • f i

namespace Receipted
variable (rc : b.Receipted d f p)
variable (sell : p.Sells e μ a)

include rc sell

lemma on (g : X.Arrow Y) :
    b.Receipted d (fun i => g.transplant.fee (f i)) p :=
  fun i => sell.pull (rc i) g

variable [Fintype I]

lemma nonneg {l : I → ℝ} (nn : ∀ i, 0 ≤ l i) (y : X.Fingers) :
    0 ≤ y.eval (price f l) := by
  rw [price,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul]; exact mul_nonneg (nn i) (sell.nonneg (rc i) y)

lemma rational {l : I → ℝ} (cash : ∀ i, Till.Cash (l i)) :
    RealCoeff.Rational (price f l) := by
  rw [price]
  refine RealCoeff.rationalSubmodule.sum_mem fun i _ => ?_
  obtain ⟨q,hq⟩ := cash i
  rw [← hq,Rat.cast_smul_eq_qsmul]
  exact (sell.rational (rc i)).smul q

variable (hb : b.Valid)
include hb

lemma pay (vld : v.Valid) (w) (l) :
    (e.ledger.crop X).delta A.depth (X.farm.hrz w) 0 (price f l) =
      ∑ i, (b.basin i (d i)).energy μ R.wellVol (l i) :=
  (sell.price (l := ⟨_,f,l⟩) ⟨rc,hb.indep vld d⟩).pay w
lemma earns (h : v.Sound r s A.ceiling) {w} (wid : v.Width a w k)
    {x : ℝ} (pos : 0 < x) {l : I → ℝ} (nn : ∀ i, 0 ≤ l i)
    (small : ∀ i, l i ≤ s*k*x) :
    X.farm.hrz (x • w) - X.farm.cl (price f l) ∈ X.farm.special.gd.weak := by
  obtain ⟨t,tp,cost,rest⟩ := wid
  apply sell.zone_many (l := ⟨_,f,l⟩) ⟨rc,hb.indep h.toValid d⟩ nn b.spot v.depot
    (fun _ => rfl) (fun i => x * t i) (fun i => mul_pos pos (tp i))
  · intro i j m
    let t₀ := t (b.spot i)
    let a₀ := a.rate (v.depot (b.spot i))
    have t₀p : 0 < t₀ := tp _
    have a₀p : 0 < a₀ := a.pos _
    have sp := h.pos
    calc l i
        _ ≤ s*k*x := small i
        _ ≤ s*(t₀*a₀)*x := by gcongr; exact cost _
        _ = x*t₀*a₀*s := by ring
        _ ≤ x*t₀*a₀*v.w j m := by gcongr; exact h.lo _ _
  · rw [← Finset.mul_sum,mul_smul,map_smul,map_smul,← smul_sub,← map_sub]
    exact PointedCone.smul_mem _ pos.le (e.armed.width _ rest)

end Receipted

lemma receipts [Finite I] (hb : b.Valid) (h : v.Sound r s A.ceiling)
    (sell : p.Sells e μ a) (hd : ∀ i, Arcade.Allows (R := R) r (d i)) :
    ∀ᶠ X : A.Rig in atTop, ∃ f : I → X.Notes, b.Receipted d f p := by
  have hrec : ∀ᶠ X in atTop, ∀ i, ∃ g, p.tells X g (b.basin i (d i)) :=
    eventually_all.mpr fun i => sell.issues
      (valid_well h.toValid (hb.ok i) (hd i).1 (hd i).2.1)
      (fun j k => (mul_le_mul_of_nonneg_right (hd i).2.2 ((h.native _).pos _).le).trans
        (h.hi j k))
  exact hrec.mono fun X e => Classical.skolem.mp e

lemma price_on [Fintype I] (g : X.Arrow Y) (f : I → X.Notes) (l) :
    price (fun i => g.transplant.fee (f i)) l = g.transplant.fee (price f l) := by simp [price]

lemma price_ge [Fintype I] (rc : b.Receipted d f p) (sell : p.Sells e μ a)
    {l : I → ℝ} (nn : ∀ i, 0 ≤ l i) (y : X.Fingers) (i) :
    l i * y.eval (f i) ≤ y.eval (price f l) := by
  rw [price,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (nn i) (sell.nonneg (rc i) y)) (Finset.mem_univ i)

end Batch

end Avenue

namespace Ordnance

lemma Armed.atTop_many (h : A.Armed) : (atTop : Filter A.Rig).NeBot := by
  let : Nonempty A.Rig := h.policy.inhabited
  have : IsDirectedOrder A.Rig := ⟨h.upper⟩
  infer_instance

namespace Rig

variable {X Y : A.Rig} {w w' : S.Panel → ℝ}

/-- A paid good at the indicated horizon. No positive width requirement here. -/
structure GoodFee (w : S.Panel → ℝ) (d : X.Notes) : Prop where
  nn (y : X.Fingers) : 0 ≤ y.eval d
  earn : X.farm.hrz w - X.farm.cl d ∈ X.farm.special.gd.weak

namespace GoodFee

variable {d d' : X.Notes}

lemma zero (hw : S.ValidWidth w) (h : A.Armed) : GoodFee w (0 : X.Notes) :=
  ⟨by simp, by simpa using h.width X hw⟩

lemma add (h : GoodFee w d) (g : GoodFee w' d') : GoodFee (w+w') (d+d') where
  nn y := by rw [map_add]; exact add_nonneg (h.nn _) (g.nn _)
  earn := by
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem h.earn g.earn

lemma smul (h : GoodFee w d) {t : ℝ} (ht : 0 ≤ t) : GoodFee (t • w) (t • d) where
  nn y := by rw [map_smul]; exact mul_nonneg ht (h.nn _)
  earn := by rw [map_smul,map_smul,← smul_sub]; exact PointedCone.smul_mem _ ht h.earn

lemma pull (h : GoodFee w d) (v : A.Armed) (g : X.Arrow Y) :
    GoodFee w (g.transplant.fee d) where
  nn y := by rw [g.eval_drop]; exact h.nn _
  earn := by
    have ok : g.transplant.OK := (v.policy.transfer g.move).toOK
    rw [ok.cl,← v.pull_hrz g,← map_sub]
    exact g.weak h.earn

lemma above {u} (h : GoodFee (w-u) d') (f : GoodFee u d) :
    GoodFee w (d+d') ∧
    X.farm.hrz w - X.farm.cl (d+d') - (X.farm.hrz u - X.farm.cl d)
      ∈ X.farm.special.gd.weak := by
  refine ⟨by simpa only [add_sub_cancel] using f.add h, ?_⟩
  convert h.earn using 1
  rw [map_add,map_sub]; abel

end GoodFee
end Rig
end Ordnance

open Avenue Batch
variable {Z : Type*} {g : Arcade A.D S Z} {v : Avenue A.D S}
variable {send : (X : A.Rig) → X.Notes →ₗ[ℝ] (Z → ℝ)}
variable {I : Type} [Fintype I] {b : v.Batch I} {w : S.Panel → ℝ}
variable {X : A.Rig} {d : I → ℝ} {f : I → X.Notes} {x : ℝ}

lemma Avenue.Batch.Receipted.goodFee (rc : b.Receipted d f p) (sell : p.Sells e μ a)
    (hb : b.Valid) (h : v.Sound r s A.ceiling) (wid : v.Width a w k)
    (pos : 0 < x) {l : I → ℝ} (nn : ∀ i, 0 ≤ l i) (small : ∀ i, l i ≤ s*k*x) :
    Rig.GoodFee (x • w) (price f l) :=
  ⟨rc.nonneg sell nn,rc.earns sell hb h wid pos nn small⟩

namespace Arcade.Active

variable (ac : g.Active p e μ w send)
include ac

lemma price_send (rc : b.Receipted d f p) (l) :
    send X (price f l) = b.blend g.well d l := by
  rw [price,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,ac.wells (rc i)]

lemma offer (pos : 0 < x) {fee : X.Notes} (h : Rig.GoodFee (x • w) fee) :
    g.Offers x (send X fee) :=
  ⟨_,ac.earns pos h.nn h.earn⟩

variable (sell : p.Sells e μ a) (hb : b.Valid) (h : v.Sound r s A.ceiling)
include sell hb h

lemma pack (wid : v.Width a w k)
    (pos : 0 < x) {l : I → ℝ} (ok : Within R r (s*k*x) d l) :
    g.earns x (b.blend g.well d l) (g.dividend b d l) := by
  have := e.armed.atTop_many
  obtain ⟨X,f,rc⟩ := (receipts hb h sell fun i => (ok i).1).exists
  have fare := rc.goodFee sell hb h wid pos (fun i => (ok i).2.1) (fun i => (ok i).2.2)
  rw [← ac.price_send rc,dividend,ac.labels,ac.vol,← rc.pay sell hb h.toValid (x • w)]
  exact ac.earns pos fare.nn fare.earn

lemma offer_blend {u} (wid : v.Width a (w-u) k)
    (pos : 0 < x) {l : I → ℝ} (ok : Within R r (s*k*x) d l)
    {fee : X.Notes} (earn : Rig.GoodFee (x • u) fee) :
    g.Offers x (send X fee + b.blend g.well d l) := by
  have := e.armed.atTop_many
  obtain ⟨Y,⟨m⟩,f,rc⟩ := ((eventually_ge_atTop X).and
    (receipts hb h sell fun i => (ok i).1)).exists
  have fare := rc.goodFee sell hb h wid pos (fun i => (ok i).2.1) (fun i => (ok i).2.2)
  rw [smul_sub] at fare
  rw [← ac.pull m, ← ac.price_send rc,← map_add]
  exact ac.offer pos (fare.above (earn.pull e.armed m)).1

end Arcade.Active
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
end

/-!
# One-step capacity with a shallow bad well

When a detector is used directly for aperture (the probe caps chosen
*after* fixing a teacher and a detector), a single step of capacity via
a sufficiently shallow recording gives the required mass error. For
uniformity we need the linear gain in the well cap here.

The computation in this file only needs one clip and puts both the bad
charge estimate and associated energy on the same refinement. Conservation
for the crop is not used.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Filter

namespace Till

variable {Z : Type*} {R : Roster} {S : Shape R} {D : Till S Z}
variable {L M : D.Horizon} {f g : Z → ℝ} {t : ℝ}

lemma Valid.glean (hf : D.Gold L f) (h : D.Good) (flo : 0 ≤ f)
    (wk : D.Weak L) (hg : D.Gold M g) (glo : 0 ≤ g)
    (cash : Cash t) (ht : 0 ≤ t) (dom : D.Weak (L - t • M))
    {b} (blo : 0 ≤ b) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Detailed →
      ∀ (s : Finset c.ι),
        (∀ r ∈ s, t * g (D.look i (c.row r)) ∈ Set.Icc b (f (D.look i (c.row r)))) →
      (D.money * b) * (t^c.dim * ∑ r ∈ s, c.load (D.line M g i) r) ≤
        D.cost L f i c * (c.dim + 1 : ℝ) := by
  have k := (hg.smul cash ht).enlarge dom
  have eg := hf.inf k h
  have lo : 0 ≤ f ⊓ t • g := le_inf flo (fun _ => mul_nonneg ht (glo _))
  have rem : D.Weak (D.line L (t • g) - t • D.line M g) := by
    have e : D.line L (t • g) - t • D.line M g = L - t • M := by
      funext i
      simp only [Pi.sub_apply,line,map_smul,Pi.smul_apply,smul_sub]
      abel
    rwa [e]
  have rd := eg.row_dom h k.paid inf_le_right (hg.global h) ht rem
  filter_upwards [rd,eg.large h wk lo,eg.cost_mono h hf inf_le_left] with i row large mono c hc s win
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mono c hc.toHonest) (by positivity))
  refine le_trans ?_ (large c hc.toHonest s (b := b) fun r hr =>
    le_min ((win r hr).1.trans (win r hr).2) (win r hr).1)
  rw [Finset.mul_sum _ _ (t^c.dim)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
    row c hc r (min_eq_right (win r hr).2)) (mul_nonneg h.money_pos.le blo)

end Till

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}

abbrev Epoch.seed (e : A.Epoch) (X : A.Rig) : X.farm.Crop := e.ledger.crop X

lemma Epoch.seedDim (e : A.Epoch) (X : A.Rig) : (e.seed X).dim = S.dim :=
  e.paid.dim X

variable {X Y : A.Rig}
def Rig.cropLine (w : S.Panel → ℝ) (f : X.Notes) : X.Chord := X.farm.hrz w - X.farm.cl f
def Epoch.charge (e : A.Epoch) (w) (f : X.Notes) (j) :=
  (e.seed X).load (Rig.cropLine w f) j
lemma Epoch.seedHonest (e : A.Epoch) (X : A.Rig) : (e.seed X).Honest :=
  e.paid.honest X

lemma Epoch.harvest (e : A.Epoch) w (f : X.Notes) :
    ∑ j, e.charge w f j = S.volume w := by
  change (e.seed X).gross (Rig.cropLine w f) = _
  rw [Rig.cropLine,sub_eq_add_neg, ← map_neg,(e.seedHonest X).gross_add_cl]
  exact e.gross _ _

lemma Armed.chimeCrop (v : A.Armed) (i : X.Arrow Y) w (f : X.Notes) :
    i.chime (Rig.cropLine w f) = Rig.cropLine w (i.transplant.fee f) := by
  have ok : i.transplant.OK := (v.policy.transfer i.move).toOK
  rw [Rig.cropLine,Rig.cropLine,Rig.Arrow.chime,map_sub,v.pull_hrz i,ok.cl]

lemma Armed.hangsWidth (v : A.Armed) (i : X.Above) w :
    X.hangs (X.farm.hrz w) i = i.val.farm.hrz w :=
  v.pull_hrz (i.val.prompt i.property) _

variable {e : A.Epoch} {u w : S.Panel → ℝ} {b t : ℝ}

def Rig.value (f : X.Notes) (y : X.Fingers) := A.depth * y.eval f

lemma Rig.Arrow.value (i : X.Arrow Y) (f) y :
    Rig.value (i.transplant.fee f) y = Rig.value f (i.drop y) :=
  congrArg (A.depth * ·) (i.eval_drop ..)

lemma seed_currency (c : X.farm.Crop) L d e :
    A.depth * c.delta 1 L d e = c.delta A.depth L d e := by
  simp [Farm.Crop.delta, ← mul_div_assoc,Finset.mul_sum,mul_assoc]

def Glean (e : A.Epoch) (u w : S.Panel → ℝ) (g f : X.Notes) (t b : ℝ) : Prop :=
  ∀ s, (∀ j ∈ s, t * Rig.value g ((e.seed X).row j) ∈
    Set.Icc b (Rig.value f ((e.seed X).row j))) →
  b * (t^S.dim * ∑ j ∈ s, e.charge u g j) ≤
    (e.seed X).delta A.depth (X.farm.hrz w) 0 f * (S.dim + 1 : ℝ)

lemma glean (k : A.Klavier) (det : ∀ X, (e.seed X).Detailed)
    (hw : S.ValidWidth w)
    {g f : X.Notes} (hg : Rig.GoodFee u g) (hf : Rig.GoodFee w f)
    (rg : RealCoeff.Rational g) (rf : RealCoeff.Rational f)
    (cash : Till.Cash t) (ht : 0 ≤ t)
    (dom : X.farm.hrz w - t • X.farm.hrz u ∈ X.farm.special.gd.weak)
    (blo : 0 ≤ b) :
    ∃ Y, ∃ i : X.Arrow Y,
      Glean e u w (i.transplant.fee g) (i.transplant.fee f) t b := by
  let D := X.till 1
  have : D.filter.NeBot := k.many
  have h : D.Good := k.good X zero_lt_one Till.Cash.one
  have ff := k.gold zero_lt_one rf hf.earn
  have gg := k.gold zero_lt_one rg hg.earn
  have gl : 0 ≤ X.note 1 g := fun y => by rw [Rig.note_apply,div_one]; exact hg.nn _
  have fl : 0 ≤ X.note 1 f := fun y => by rw [Rig.note_apply,div_one]; exact hf.nn _
  have wd : D.Weak (X.hangs (X.farm.hrz w) - t • X.hangs (X.farm.hrz u)) := by
    rw [← map_smul,← map_sub]; exact Rig.hangs_weak dom
  obtain ⟨j,large⟩ := (ff.glean h fl (Rig.hangs_weak (e.armed.width _ hw)) gg gl cash ht wd
    (div_nonneg blo A.positive.le)).exists
  let i := j.val.prompt j.property
  refine ⟨_,i, ?_⟩
  intro s win
  let c := e.seed j.val
  have lo (m) (hm : m ∈ s) :
      t * X.note 1 g ((X.till 1).look j (c.row m)) ∈ Set.Icc (b/A.depth)
        (X.note 1 f ((X.till 1).look j (c.row m))) := by
    rw [Rig.note_apply,Rig.note_apply,div_one,div_one]
    have wh := win m hm
    rw [i.value,i.value,Rig.value,Rig.value,mul_left_comm t] at wh
    exact ⟨(div_le_iff₀' A.positive).mpr wh.1,(mul_le_mul_iff_right₀ A.positive).mp wh.2⟩
  have v := large c (det _) s lo
  rw [k.line_note zero_lt_one,Till.cost,k.fee_note zero_lt_one,
    e.armed.hangsWidth j,Rig.till_money,one_mul] at v
  rw [← e.seedDim j.val,← seed_currency]
  have cl : X.hangs (X.farm.hrz u - X.farm.cl g) j =
      Rig.cropLine u (i.transplant.fee g) := e.armed.chimeCrop i u g
  rw [cl] at v
  rw [mul_assoc, ← div_le_iff₀' A.positive, ← div_mul_eq_mul_div]
  exact v

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
end

/-!
# Branching a signal

Paper 4. A charged touch has a signal: for some spot a reference
well with positive value there (above a threshold). For any batch
of plaques, either one new well reaches its cap there or the missed
well reaches the threshold there. This just uses recognition by actual
readings (a property of the well recordings).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Ordnance Set

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Avenue

variable {D : Setting R} (v : Avenue D S)

def plain : Avenue D S := {v with w := .const 1}

lemma Ok.univ (i) : v.Ok i Set.univ :=
  ⟨D.plaques.alg.univ_mem,fun _ _ => rfl⟩

def ping : v.plain.Batch v.Spot := ⟨id, fun _ => univ⟩

lemma ping_valid : v.ping.Valid :=
  ⟨fun i => Ok.univ _ i,fun _ _ ne e => (ne e).elim⟩

variable {v}

lemma Valid.plain (h : v.Valid) : v.plain.Valid :=
  ⟨h.apart,.const zero_lt_one,fun _ _ => ⟨1,(Rat.cast_one).symm⟩⟩

lemma Valid.plain_sound (h : v.Valid) {z} (pos : 0 < z) : v.plain.Sound z 1 z :=
  ⟨h.plain,zero_lt_one,fun _ _ => le_rfl,pos,fun _ _ => (mul_one _).le⟩

namespace Batch
variable {I : Type} (b : v.Batch I)

def miss : v.plain.Batch v.Spot := ⟨id,b.missed⟩

variable {b} [Fintype I]

lemma Valid.miss (h : b.Valid) : b.miss.Valid := by
  classical
  refine ⟨fun i => ?_, fun _ _ ne e => (ne e).elim⟩
  change b.missed i ∈ D.plaques.large ∧ Plaques.Fixed (v.depot i).stab (b.missed i)
  unfold missed
  constructor
  · apply D.plaques.alg.compl_mem
    simpa using D.plaques.alg.biUnion_mem (s := b.label)
      (Finset.univ.filter (fun j => b.spot j = i)) (fun j _ => (h.ok j).1)
  · intro g hg
    rw [preimage_compl,preimage_iUnion]
    refine congrArg _ (iUnion_congr fun j => ?_)
    rw [preimage_iUnion]
    refine iUnion_congr fun e => ?_
    subst i
    exact (h.ok j).2 _ hg

variable (b)

lemma routes (i) (z : D.Stone) :
    z ∈ D.plaques.extend (b.missed i) ∨
      ∃ j, b.spot j = i ∧ z ∈ D.plaques.extend (b.label j) := by
  let P := D.plaques
  let L := P.extend (b.missed i)
  let E := ⋃ j, ⋃ _ : b.spot j = i, P.extend (b.label j)
  suffices z ∈ L ∪ E by simpa [L,E] using this
  refine closure_minimal ?_ (isClosed_closure.union (isClosed_iUnion_of_finite
    fun j => isClosed_iUnion_of_finite fun _ => isClosed_closure))
      (P.denseRange_diagram z)
  rintro _ ⟨x,rfl⟩
  by_cases h : x ∈ b.missed i
  · exact .inl (subset_closure ⟨_,h,rfl⟩)
  · simp [missed] at h
    obtain ⟨j,e,m⟩ := h
    exact .inr (mem_iUnion₂_of_mem e (subset_closure ⟨_,m,rfl⟩))

end Batch
end Avenue

namespace Ordnance.Birch

variable (p : A.Birch)

structure Stub (X : A.Rig) where
  fee : X.Notes
  basin : Basin A.D S
  told : p.tells X fee basin

/-- Reflection of *closed* observations from actual readings (and zero)
to touches. -/
def Mirrors : Prop :=
  ∀ {X : A.Rig} (good : (p.Stub X → ℝ) → Prop),
    IsClosed {f | good f} → good 0 →
    (∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∀ (x : C.Strings) z, good (fun s => s.basin.stoneHeight x z)) →
    ∀ y : X.Fingers, good (fun s => Rig.value s.fee y)

variable {p}

namespace Mirrors

open Avenue Batch

variable {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
variable {v : Avenue A.D S} {X : A.Rig} {I : Type} {b : v.Batch I}
variable (h : Mirrors p) (sell : p.Sells e μ a)

include h sell

lemma le {U spot d g f k} (bd : p.tells X f (v.well spot U d))
    (bg : p.tells X k (v.well spot U g)) (sm : d ≤ g) (y) :
    Rig.value f y ≤ Rig.value k y := by
  refine h (fun vals => vals ⟨_,_,bd⟩ ≤ vals ⟨_,_,bg⟩)
    (isClosed_le (continuous_apply _) (continuous_apply _)) le_rfl ?_ y
  intro _ _ _ _ x z
  refine csSup_le (Set.insert_nonempty ..) ?_
  rintro s (rfl|⟨sd,H⟩)
  · exact (sell.valid bg).stoneHeight_nonneg x z
  · exact (sell.valid bg).le_stoneHeight (sd.trans sm) H

lemma branch [Fintype I] {q d m i}
    (pos : 0 ≤ q) (fits : ∀ k j, d * v.w k j ≤ q)
    {signal late : X.Notes} {paid : I → X.Notes}
    (sig : p.tells X signal (v.plain.well i univ m))
    (lateRc : p.tells X late (v.plain.well i (b.missed i) q))
    (paidRc : b.Receipted (fun _ => d) paid p)
    (y) (high : q < Rig.value signal y) :
    q ≤ Rig.value late y ∨ ∃ j, d ≤ Rig.value (paid j) y := by
  let Sg : p.Stub X := ⟨_,_,sig⟩
  let M : p.Stub X := ⟨_,_,lateRc⟩
  let B (j) : p.Stub X := ⟨_,_,paidRc j⟩
  refine (h (fun f => f Sg ≤ q ∨ q ≤ f M ∨ ∃ j, d ≤ f (B j))
    ?_ (.inl pos) ?_ y).resolve_left (not_le.mpr high)
  · rw [ofPred_or,ofPred_or,ofPred_exists]
    exact (isClosed_le (continuous_apply _) continuous_const).union
      ((isClosed_le continuous_const (continuous_apply _)).union
        (isClosed_iUnion_of_finite fun _ => isClosed_le continuous_const (continuous_apply _)))
  · intro _ _ _ _ x z
    rcases le_or_gt (Sg.basin.stoneHeight x z) q with lo|hi
    · exact .inl lo
    right
    obtain ⟨g,-,near⟩ := (sell.valid sig).hitStone pos hi
    rcases b.routes i (MulOpposite.op g • z) with lateZ|⟨j,jp,paidZ⟩
    · exact .inl ((sell.valid lateRc).le_stoneHeight le_rfl ⟨g,lateZ,near⟩)
    · subst i
      refine .inr ⟨j,(sell.valid (paidRc j)).le_stoneHeight le_rfl
        ⟨g,paidZ,near.mono ?_⟩⟩
      intro k l
      exact (fits k l).trans_eq (mul_one _).symm

variable [Fintype I]
variable {d l : ℝ} {f g : I → X.Notes}

omit h sell in
private lemma diff (l : ℝ) (f g : I → X.Notes) (y) :
    Rig.value (price g (fun _ => l) - price f (fun _ => l)) y =
      ∑ i, l * (Rig.value (g i) y - Rig.value (f i) y) := by
  rw [price,price,← Finset.sum_sub_distrib,Rig.value,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Rig.value,Rig.value]; ring

lemma nonneg
    (rc₃ : b.Receipted (fun _ => 3*d) f p) (rc₄ : b.Receipted (fun _ => 4*d) g p)
    (pos : 0 ≤ d) (nn : 0 ≤ l) (y) :
    0 ≤ Rig.value (price g (fun _ => l) - price f (fun _ => l)) y := by
  rw [diff]
  exact Finset.sum_nonneg fun i _ => mul_nonneg nn
    (sub_nonneg.mpr (h.le sell (rc₃ i) (rc₄ i) (by linarith) y))

lemma jump {q m i t} {signal : X.Notes} {late : v.Spot → X.Notes}
    (hq : 0 ≤ q) (fits : ∀ k j, 4*d * v.w k j ≤ q)
    (sig : p.tells X signal (v.plain.well i univ m))
    (miss : b.miss.Receipted (fun _ => q) late p)
    (rc₃ : b.Receipted (fun _ => 3*d) f p) (rc₄ : b.Receipted (fun _ => 4*d) g p)
    (pos : 0 ≤ d) (nn : 0 ≤ l) (ht : 0 ≤ t)
    (y) (high : q < Rig.value signal y) :
    t * q ≤ Rig.value (price late (fun _ => t)) y ∨
    d*l ≤ Rig.value (price g (fun _ => l) - price f (fun _ => l)) y := by
  rcases h.branch sell hq fits sig (miss i) rc₄ y high with low|⟨j,pay⟩
  · left
    refine (mul_le_mul_of_nonneg_left low ht).trans ?_
    rw [Rig.value, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (price_ge miss sell (fun _ => ht) y i) A.positive.le
  · right
    rw [diff,mul_comm d]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg nn
      (sub_nonneg.mpr (h.le sell (rc₃ i) (rc₄ i) (by linarith) y))) (Finset.mem_univ j))
    have r : Rig.value (f j) y ≤ 3*d := (sell.range (rc₃ j) y).2
    exact mul_le_mul_of_nonneg_left (by linarith) nn

end Mirrors
end Ordnance.Birch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
