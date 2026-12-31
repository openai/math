module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Optics
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI

/-!
# Propagation of readings by sector energies

Paper 7 K1–K2. An account suffices to pay all readings up to some
energy in a specified angular region. This allows free restriction
and splicing (use optical join); the multiplicative rule is W3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}

/-- Energy evaluated at (angle, radius). -/
abbrev ChargeFn := Angle × ℝ → ℝ

/-- Charge of the form continuous on an open set and zero elsewhere;
also nonnegative with support in the task band (on the cone). -/
structure SoundFee (J : Job) (e : ChargeFn) : Prop where
  shape : ∃ g : ChargeFn, Continuous g ∧ ∃ s, IsOpen s ∧ e = s.indicator g
  nonneg : ∀ x, 0 ≤ e x
  radial {a : Angle} {r : ℝ} : a ∈ J.cone → 0 ≤ r → e (a,r) ≠ 0 →
    r ∈ Icc J.bottom (4 * J.Q)

variable {e d : ChargeFn} {s t : Set Angle}

lemma soundFee_zero : SoundFee J 0 :=
  ⟨⟨_,continuous_const (y := (0:ℝ)),_,isOpen_univ,by rw [indicator_univ]; rfl⟩,
    fun _ => le_rfl,fun _ _ h => False.elim (h rfl)⟩

def receipt (s : Set Angle) (e : ChargeFn) : Image :=
  (Prod.fst ⁻¹' s).indicator (fun x => e (x.1,radius x) / radius x)

lemma mul_receipt {x} (hx : x.1 ∈ s) :
    radius x * receipt s e x = e (x.1,radius x) := by
  rw [receipt,indicator_of_mem (show x ∈ Prod.fst ⁻¹' s from hx)]
  exact mul_div_cancel₀ _ (radius_pos x).ne'

lemma receipt_angle {x} (h : receipt s e x ≠ 0) : x.1 ∈ s :=
  by_contra fun hz => h (indicator_of_notMem (show x ∉ Prod.fst ⁻¹' s from hz) _)

namespace SoundFee

lemma scoped_receipt (he : SoundFee J e) (hs : Sector J.face s) :
    Scoped J s (receipt s e) := by
  have hr {x} (hx : receipt s e x ≠ 0) :=
    he.radial (hs.subset (receipt_angle hx)) (radius_pos x).le (by
      rw [← mul_receipt (e := e) (receipt_angle hx)]; exact mul_ne_zero (radius_pos x).ne' hx)
  have hn : ∀ x, 0 ≤ receipt s e x :=
    indicator_nonneg (fun x _ => div_nonneg (he.nonneg _) (radius_pos x).le)
  refine ⟨?_,hn,
    ?_,hr,receipt_angle⟩
  · have hm : Measurable e := by
      obtain ⟨_,hg,_,ht,rfl⟩ := he.shape
      exact hg.measurable.indicator ht.measurableSet
    refine Measurable.indicator (Measurable.div ?_ ?_) ?_
    · exact hm.comp (continuous_fst.prodMk continuous_radius).measurable
    · exact continuous_radius.measurable
    · exact measurable_fst hs.meas
  · obtain ⟨g,hg,t,_,heq⟩ := he.shape
    obtain ⟨C,hC⟩ := ((hs.isCompact.prod
      (isCompact_Icc (a := J.bottom) (b := 4 * J.Q))).image hg).bddAbove
    refine ⟨max 0 C / J.bottom,fun x => ?_⟩
    by_cases hx : receipt s e x = 0
    · exact hx.trans_le (div_nonneg (le_max_left ..) J.bottom_pos.le)
    refine (le_div_iff₀' J.bottom_pos).mpr ?_
    refine (mul_le_mul_of_nonneg_right (hr hx).1
      (hn x)).trans ?_
    change radius x * receipt s e x ≤ _
    rw [mul_receipt (receipt_angle hx),heq]
    by_cases hz : (x.1,radius x) ∈ t
    · rw [indicator_of_mem hz]
      exact le_max_of_le_right (hC ⟨(x.1, radius x),⟨receipt_angle (x := x) hx,hr hx⟩,rfl⟩)
    · rw [indicator_of_notMem hz]
      exact le_max_left ..

lemma lsc (he : SoundFee J e) : LowerSemicontinuous e := by
  obtain ⟨g,hg,t,ht,rfl⟩ := he.shape
  intro x y hy
  by_cases h : x ∈ t
  · rw [indicator_of_mem h] at hy
    filter_upwards [ht.mem_nhds h,hg.continuousAt.eventually (lt_mem_nhds hy)] with z hz ge
    rw [indicator_of_mem hz]
    exact ge
  · rw [indicator_of_notMem h] at hy
    exact Eventually.of_forall (fun z => hy.trans_le (he.nonneg z))

lemma budget (he : SoundFee J e) (hs : Sector J.face s) :
    Budget s (receipt s e) e where
  lsc := he.lsc.lowerSemicontinuousOn _
  nonneg _ _ _ _ := he.nonneg _
  zero _ ha := by
    by_contra h
    exact J.bottom_pos.not_ge (he.radial (hs.subset ha) le_rfl h).1
  paid := Eventually.of_forall (fun _ h => (mul_receipt h).symm.le)

end SoundFee

/-- Sector convolution, in (angle,radius). -/
def PaysStep (s t v : Set Angle) (e d k : ChargeFn) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ v, ∀ r u z : ℝ, 0 ≤ r → 0 ≤ u → 0 < z →
    r + u = z → r * a.2 + u * b.2 = z * c.2 →
    k (c,z) ≤ e (a,r) + d (b,u)

namespace Bench

/-- Account on a value pays all readings in s within budget e. -/
def Pays (w : Bench O J) (M : Model B) (x : Ω → w.A)
    (s : Set Angle) (e : ChargeFn) : Prop :=
  ∀ ⦃f : Image⦄, Scoped J s f →
    (∀ z, f z ≠ 0 → radius z * f z ≤ e (z.1,radius z)) →
    w.read M x f

variable {w : Bench O J} {M : Model B} {x y : Ω → w.A}

namespace Pays

lemma mono (h : w.Pays M x s e) (hs : t ⊆ s)
    (he : ∀ a ∈ t, ∀ r : ℝ, 0 < r → d (a,r) ≤ e (a,r)) :
    w.Pays M x t d :=
  fun _ hf hp => h (hf.mono hs) (fun z hz =>
    (hp z hz).trans (he _ (hf.angle hz) _ (radius_pos z)))

lemma restrict (h : w.Pays M x s e) (hs : t ⊆ s) :
    w.Pays M x t e := h.mono hs (fun _ _ _ _ => le_rfl)

lemma receipt_read (h : w.Pays M x s e)
    (hs : Sector J.face s) (he : SoundFee J e) :
    w.read M x (receipt s e) :=
  h (he.scoped_receipt hs) (fun _ hx => (mul_receipt (receipt_angle hx)).le)

lemma mul [O.OK] (h : w.Pays M x s e) (h' : w.Pays M y t d)
    (hs : Sector J.face s) (ht : Sector J.face t)
    (hx : M.TypeOn s x) (hy : M.TypeOn t y)
    (he : SoundFee J e) (hd : SoundFee J d)
    {v k} (step : PaysStep s t v e d k) :
    w.Pays M (x * y) v k := by
  intro f hf hp
  refine O.laws.plain_product w.A
    (w.fit (he.scoped_receipt hs)) (w.fit (hd.scoped_receipt ht)) (w.fit hf)
    ⟨_,hs,ht,_,_,he.budget hs,hd.budget ht,?_⟩ M x y hx hy
    (h.receipt_read hs he) (h'.receipt_read ht hd)
  refine Eventually.of_forall (fun z _ a ha b hb r u hr hu eq₁ eq₂ => ?_)
  by_cases hz : f z = 0
  · rw [hz,mul_zero]
    exact add_nonneg (he.nonneg _) (hd.nonneg _)
  exact (hp z hz).trans (step a ha b hb _ (hf.angle hz) _ _ _ hr hu (radius_pos z) eq₁ eq₂)

variable [FiniteAPI B.geo]

lemma zero : w.Pays M 0 s e :=
  fun _ _ _ => M.read_const _ 0

lemma add (h : w.Pays M x s e) (h' : w.Pays M y s e) :
    w.Pays M (x + y) s e :=
  fun _ hf hp => Model.Read.add (h hf hp) (h' hf hp)

lemma sub (h : w.Pays M x s e) (h' : w.Pays M y s e) :
    w.Pays M (x - y) s e :=
  fun _ hf hp => Model.Read.sub (h hf hp) (h' hf hp)

variable [O.OK]

lemma of_read {g} (hg : Scoped J t g) (h : w.read M x g)
    (he : ∀ z : Xi, z.1 ∈ s → e (z.1,radius z) ≤ radius z * g z) :
    w.Pays M x s e := by
  intro f hf hp
  refine Model.Read.mono h (w.probe_mono hf hg ?_)
  intro z
  by_cases hz : f z = 0
  · exact hz.trans_le (hg.nonneg z)
  exact le_of_mul_le_mul_left ((hp z hz).trans (he z (hf.angle hz))) (radius_pos z)

lemma clear (hx : M.Clear s x) (hs : MeasurableSet s) :
    w.Pays M x s e := by
  intro f hf _
  obtain ⟨C,hC⟩ := hf.bound
  have hn := le_max_right C 0
  refine (hx _ hn).mono (plain_le_shade O (w.fit hf) (reg_patch hs _)
    (indicator_nonneg (fun _ _ => hn)) ?_)
  intro z
  by_cases hz : z.1 ∈ s
  · rw [patch,indicator_of_mem hz]
    exact (hC z).trans (le_max_left ..)
  · rw [patch,indicator_of_notMem hz,hf.van hz]

lemma frag {S} (h : w.Pays M x s e) (hx : Uses S x) (hs : MeasurableSet s) :
    w.Pays M (MT.frag s x) s e := by
  rw [← sub_sub_cancel x (MT.frag s x)]
  exact h.sub (clear (M.clear_frag hx hs).2 hs)

variable [EmCore B.geo]

lemma splice (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : w.Pays M x t e) (h' : w.Pays M x (s \ t) e) :
    w.Pays M x s e := by
  intro f hf hp
  have part (u) (hu : MeasurableSet u) (p : w.Pays M x u e) :
      w.read M x ((Prod.fst ⁻¹' u).indicator f) := by
    refine p (hf.cut hu) ?_
    intro z hz
    have hz' : z ∈ Prod.fst ⁻¹' u := (hf.cut hu).angle hz
    rw [indicator_of_mem hz'] at hz ⊢
    exact hp z hz
  have a := part _ ht h
  have b := part _ (hs.diff ht) h'
  have he : f = (Prod.fst ⁻¹' t).indicator f ⊔ (Prod.fst ⁻¹' (s \ t)).indicator f := by
    ext z
    by_cases hzs : z.1 ∈ s
    · by_cases hz : z.1 ∈ t <;> simp [hz,hzs,hf.nonneg]
    by_cases hz : z.1 ∈ t <;> simp [hz,hzs,hf.van hzs]
  refine Model.Read.yields₂ a b a.1 ?_
  intro _ ha hb
  rw [he, probe, plain_sup O (w.mask (hf.cut ht)) (w.mask (hf.cut (hs.diff ht))) w.narrow]
  exact Em.emit_sup.mpr ⟨ha,hb⟩

end Pays
end Bench

variable {F : Type} [CommRing F] [Finite F] {j : ℕ}

lemma Job.type_chain [FiniteAPI B.geo] [TapAPI B]
    (J : Job) (M : Model B) {x y : Ω → F} {S}
    (hx : M.TypeOn J.anchor x) (hu : Uses S x) (hv : Uses S y)
    (hj : j ≤ J.m) :
    M.TypeOn (J.strip j) (J.t.chain J.m x y j) := by
  cases j with
  | zero => rw [Template.chain]; exact hx
  | succ j =>
    rw [Template.chain]
    have hp : Uses S (J.t.chain J.m x y j * y) :=
      (J.t.uses_chain J.m hu hv j).map₂ hv (· * ·)
    exact (M.clear_frag hp (J.strip_sec hj).meas).1.typeOn (J.strip_sec hj).region

namespace Bench

variable (w : Bench O J)

def keys : Set ℕ := {w.i,w.k}

lemma uses_x : Uses w.keys w.x := uses_leaf (by simp [keys])
lemma uses_y : Uses w.keys w.y := uses_leaf (by simp [keys])
lemma uses_link (j) : Uses w.keys (w.link j) :=
  J.t.uses_chain J.m w.uses_x w.uses_y j
lemma uses_z : Uses w.keys w.z := w.uses_link _

lemma uses_tail (j) : Uses w.keys (w.link j * w.y) :=
  (w.uses_link j).map₂ w.uses_y (· * ·)

lemma link_zero : w.link 0 = w.x := by rw [link,Template.chain]
lemma link_succ (j) :
    w.link (j+1) = frag (J.strip (j+1)) (w.link j * w.y) := by
  rw [link,Template.chain]; rfl

lemma full_zero : w.full 0 = w.x := by rw [full,pow_zero,mul_one]
lemma full_succ (j) : w.full (j+1) = w.full j * w.y := by rw [full,pow_succ,← mul_assoc,full]

variable (M : Model B)

lemma read_zero [O.OK] {v : Ω → w.A} {S} (hv : Uses S v) :
    w.read M v 0 := by
  rw [read,w.probe_zero]
  exact ⟨hv.cyl,M.low w.field v (hv.mono (subset_univ _))⟩

variable [TapAPI B]

lemma type_x : M.TypeOn J.anchor w.x :=
  M.typeOn_leaf _ J.anchor_sec.region _

lemma type_y : M.TypeOn J.drive w.y :=
  M.typeOn_leaf _ J.drive_sec.region _

lemma type_link [FiniteAPI B.geo] (hj : j ≤ J.m) :
    M.TypeOn (J.strip j) (w.link j) :=
  J.type_chain M (w.type_x M) w.uses_x w.uses_y hj

end Bench

omit [Finite F] in
lemma type_sub [B.OK] [FiniteAPI B.geo] [TapAPI B] {M : Model B}
    {x y : Ω → F} (hx : M.TypeOn s x) (hy : M.TypeOn s y) (hs : Region s) :
    M.TypeOn s (x - y) :=
  (hx.pair hy hs).map (fun z => z.1 - z.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
