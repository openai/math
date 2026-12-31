module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Capture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Transpose
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Stages
public import OAI.NumberTheory.Langlands.Base.TransportAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker

/-!
# Ultralimit of a cloud of optic tapes over a common paint
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections Arith
open scoped Ac

variable {I : Type} {u : UFrame I} {L : ℝ} {R : I → Arith} {S : Arith}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S} {s : Signal} {q : Probe L}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A} {w : Paint r Trial}
    {B : Box L} {d : ℝ}
    {t : ∀ i, SlotTape (R i) L Trial} {k : ∀ i, A → (t i).base.Cut}
    {T : ∀ i, ℕ → SlotTape (R i) L Trial} {K : ∀ i n, A → (T i n).base.Cut}

def Faint (u : UFrame I) {D : ∀ i, (R i).Bundle} (X : ∀ i, (D i).Cut) : Prop :=
  ∀ ε > 0, ∀ᶠ i in u.f, ∃ V, dist (X i) V < ε ∧ Paid (D i) V ε

structure Cloud (u : UFrame I) (s : Signal) (P : ∀ i, PrimePlaces (R i))
    (w : Paint r Trial) (q : Probe L) (d : ℝ) (t : ∀ i, SlotTape (R i) L Trial)
    (k : ∀ i, A → (t i).base.Cut) : Prop where
  valid (i) : (t i).Valid (P i) s.good (w.mass ⊤)
  width (i) : (t i).width = d
  mult (i) : (t i).mult = 1
  coat (i) : Coating w (t i) (k i)
  faint (x) : Faint u (fun i => k i x)
  scalar {B : Box L} : RatBox B → B.mass < d →
    ∃ M, ∀ i, ∀ n : ℤ, Paid (t i).base ((t i).slot (B.shift n)) (M * Real.exp n)
  marker {B : Box L} {v} : RatBox B → B.mass < d → MeasurableSet v →
    ∀ ε > 0, ∃ M, ∀ i, ∀ n : ℤ, (t i).Offer (B.shift n) v ε (M * Real.exp n)
  efficient {v} : MeasurableSet v → ∀ ε > 0, ∀ᶠ m in q.outer, ∀ i n,
    (t i).Efficient (w.mass ⊤) q v ε (m,n)
  accurate (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ i p j B C b,
    (t i).Reads s.good p j B C b →
    ((t i).lensPair (P i) p b B C).law.real (error n (s.rho p j) ε) ≤ ε

structure Sky (u : UFrame I) (s : Signal) (P : ∀ i, PrimePlaces (R i))
    (w : Paint r Trial) (q : Probe L) (T : ∀ i, ℕ → SlotTape (R i) L Trial)
    (K : ∀ i n, A → (T i n).base.Cut) : Prop where
  probe : q.Valid
  cloud (n : ℕ) : Cloud u s P w q (n+1) (fun i => T i n) (fun i => K i n)
  coherent (i) {n m} : n < m → ∃ f, (T i m).Projects (T i n) f ∧
    ∀ x {B : Box L}, B.mass < (T i n).width →
      f.push (K i m x ⊓ (T i m).slot B) = K i n x ⊓ (T i n).slot B


variable {p : Passage u R S}

theorem Faint.pass {D : ∀ i, (R i).Bundle} {X : ∀ i, (D i).Cut}
    (h : Faint u X) {E} (b : Bridge p D E) :
    ∃ Y, b.Cut X Y ∧ Paid E Y 0 := by
  have a (ε : ℝ) (he : 0 < ε) : ∃ V : ∀ i, (D i).Cut, ∀ᶠ i in u.f,
      ↑(-ε) ≤ (D i).d (V i) ∧ dist (X i) (V i) < ε := by
    obtain ⟨V,hV⟩ := u.eventually_exists.mp (h ε he)
    exact ⟨V,hV.mono fun _ g => ⟨by rw [EReal.coe_neg]; exact EReal.neg_le.mp g.2,g.1⟩⟩
  obtain ⟨Y,hY⟩ := b.exists_Cut_of_tight ((tight_iff X).mpr fun _ he => ⟨_, a _ he⟩)
  refine ⟨Y,hY,EReal.neg_le.mp ?_⟩
  rw [EReal.coe_zero,neg_zero]
  by_contra! hc
  obtain ⟨m,hm,mn⟩ := EReal.exists_between_coe_real hc
  have := p.coherent
  obtain ⟨δ,hd,g⟩ := Metric.eventually_nhds_iff.mp (Coherent.usc E Y _ hm)
  have mn' : m < 0 := by exact_mod_cast mn
  obtain ⟨ε,he,e⟩ := exists_between (lt_min hd (neg_pos.mpr mn'))
  obtain ⟨V,hV⟩ := a ε he
  have lo := hV.mono fun _ g => g.1
  obtain ⟨Z,hZ⟩ := b.exists_Cut_of_tight (tight_of_bdd _ _ lo)
  have d := le_of_tendsto (hY.tendsto_dist hZ) (hV.mono fun _ g => g.2.le)
  rw [dist_comm] at d
  exact (g (d.trans_lt (lt_min_iff.mp e).1)).not_ge
    ((EReal.coe_le_coe (by linarith [(lt_min_iff.mp e).2])).trans (hZ.le_d lo))

def static (u : UFrame I) (ν : Measure Trial) [IsProbabilityMeasure ν] :
    Chart u (fun _ => ν) ν where
  sets := {s | MeasurableSet s}
  algebra := {
    empty_mem := show MeasurableSet (∅ : Set Trial) from MeasurableSet.empty
    compl_mem := by intro s h; exact MeasurableSet.compl (s := s) h
    union_mem := by intro s t h g; exact MeasurableSet.union (s₁ := s) (s₂ := t) h g }
  gen := MeasurableSpace.generateFrom_measurableSet
  small x n hn := by
    obtain ⟨s,sub,op,hx⟩ := mem_nhds_iff.mp hn
    exact ⟨s,op.measurableSet,op.mem_nhds hx,sub⟩
  prob _ := inferInstance
  target := inferInstance
  converges _ := tendsto_const_nhds

namespace Cloud

variable [IsProbabilityMeasure (w.mass ⊤)] (h : Cloud u s P w q d t k)
include h

theorem album : Album (static u (w.mass ⊤)) P s.good d t :=
  ⟨h.valid,h.width,h.mult, by
    intro B hr hb v hv ε he
    obtain ⟨M,hM⟩ := h.marker hr hb (show MeasurableSet v from hv) ε he
    exact ⟨M,.of_forall fun i => by simpa [show B.shift 0 = B by ext <;> simp] using hM i 0⟩⟩

variable {t' : SlotTape S L Trial} {b : Bridge p (fun i => (t i).base) t'.base}
    (g : Capture (static u (w.mass ⊤)) P s.good d t t' b)
include g

theorem coating {k' : A → t'.base.Cut} (hk : ∀ x, b.Cut (fun i => k i x) (k' x)) :
    Coating w t' k' := by
  refine {
    optic := fun x => ?_
    mono := fun x y hxy => (hk x).mono (hk y) (.of_forall fun i => (h.coat i).mono hxy)
    rk_eq := fun x => tendsto_nhds_unique (hk x).tendsto_rk
      (tendsto_const_nhds.congr fun i => by rw [(h.coat i).rk_eq,g.width_eq i])
    cell := ?_
  }
  · refine ⟨?_,?_⟩
    · intro B C hp
      exact (((hk x).inf (g.slot hp.left_lt.le)).sup ((hk x).inf (g.slot hp.right_lt.le))).unique
        ((hk x).congr (.of_forall fun i => (((h.coat i).optic x).split (by rwa [g.width_eq i])).symm))
    · intro B hb v hv
      have hp := (hk x).inf (g.slot hb.le)
      have he := (static u (w.mass ⊤)).rep (s := v) hv
      exact ((hp.inf (g.cell hb he)).sup (hp.inf (g.cell hb he.compl))).unique
        (hp.congr (.of_forall fun i => (((h.coat i).optic x).splits (g.lt hb i) v hv).symm))
  · intro x B hb v hv
    exact tendsto_nhds_unique
      ((hk x).inf (g.cell hb ((static u (w.mass ⊤)).rep (s := v) hv))).tendsto_rk
      (tendsto_const_nhds.congr fun i => ((h.coat i).cell x (g.lt hb i) hv).symm)

variable [u.CI] [Complete S] (z : Portal p P Q s.good)
include z

theorem accurate' : Accurate s Q t' := by
  intro ε he
  filter_upwards [h.accurate ε he] with n hn
  intro l j B C d hd
  exact g.lens_lower z hd (isOpen_error ..) (.of_forall fun i => hn i _ _ _ _ _ (g.reads hd i))

theorem cheap (hq : q.Valid) : t'.UniformCheap (w.mass ⊤) q where
  scalar hr hb := by
    obtain ⟨M,hM⟩ := h.scalar hr (hb.trans_le g.width'.le)
    exact ⟨M,fun n => g.paid (by rw [mass_shift]; exact hb.le) (.of_forall fun i => hM i n)⟩
  marker := by
    intro B v hr hb hv ε he
    obtain ⟨M,hM⟩ := h.marker hr (hb.trans_le g.width'.le) hv ε he
    exact ⟨M,fun n => (g.print' z).offer (by rwa [mass_shift]) hv (.of_forall fun i => hM i n)⟩
  efficient := by
    intro v hv ε he
    filter_upwards [h.efficient hv ε he,
      hq.ref_mass.eventually (gt_mem_nhds (g.rich z).width_pos)] with m hm fit
    intro n
    unfold SlotTape.Efficient
    refine (g.print' z).offer (by rw [q.mass_eq]; exact fit) hv (.of_forall fun i => ?_)
    rw [(g.rich z).rank,g.mult',g.width',one_mul,← g.rank i]
    exact hm i n

end Cloud

theorem Sky.pass [u.CI] [Complete S] (h : Sky u s P w q T K) (z : Portal p P Q s.good) :
    HasGlass s Q w True := by
  have : IsProbabilityMeasure (w.mass ⊤) := by
    obtain ⟨i⟩ := u.f.nonempty_of_neBot
    exact ((h.cloud 0).valid i).prob
  have v (i) : SlotTower (P i) s.good (T i) (w.mass ⊤) :=
    ⟨fun n => (h.cloud n).valid i, fun n => (h.cloud n).width i, fun n => (h.cloud n).mult i,
      fun hnm => (h.coherent i hnm).imp fun _ => And.left⟩
  obtain ⟨T',vt,c⟩ := print_tower z v (fun n => (h.cloud n).album)
  choose b g using c
  choose K' hk clear using fun n x => ((h.cloud n).faint x).pass (b n)
  refine ⟨L,q,T',K',{
    toSlotTower := vt
    probe := h.probe
    cheap n := (h.cloud n).cheap (g n) z h.probe
    accurate n := (h.cloud n).accurate' (g n) z
    coating n := (h.cloud n).coating (g n) (hk n)
    coherent := ?_
  },fun _ => clear⟩
  intro n m hnm
  choose f hf opt using fun i => h.coherent i hnm
  obtain ⟨f',e,hf'⟩ := (g m).projection (g n) hf
  exact ⟨f',hf',fun x {_} hb =>
    (e.push ((hk m x).inf ((g m).slot (hb.le.trans hf'.width_le)))).unique
      (((hk n x).inf ((g n).slot hb.le)).congr
        (.of_forall fun i => (opt i x ((g n).lt hb i)).symm))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-!
## Clear up by shifting toward higher frequencies

Use all shifts +i, degree scale exp(-i), ultralimit. Optics from
the original glass are now clear by density. The coating condition
was uniform on all slots: therefore their incidence continues
to realize the very same paint.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}

open Arith

variable {Q : ∀ i : ℕ, PrimePlaces (R.scale (discount i))}
    {q : Probe L} {T : ℕ → SlotTape R L Trial} {w : Paint r Trial}
    {K : ∀ n, A → (T n).base.Cut}

theorem faint_static [R.IsDense] {U : Set Nat.Primes}
    (h : ∀ i : ℕ, Scales i P (Q i) U)
    (E : R.Bundle) (V : E.Cut) :
    Faint UFrame.omega (D := fun i => E.scale (discount i)) (fun _ => V) := by
  intro ε he
  obtain ⟨Y,hY,d⟩ := Metric.mem_closure_iff.mp (IsDense.dense E V) ε he
  obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real
    (bot_lt_iff_ne_bot.mpr (Bundle.d_ne_bot.mpr hY))
  have hp : Paid E Y (-c) := by rw [Paid,EReal.coe_neg]; rw [EReal.neg_le,neg_neg]; exact hc.le
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (-c)
  rw [mul_zero] at ht
  filter_upwards [UFrame.omega_le_atTop (ht.eventually (gt_mem_nhds he))] with i hi
  exact ⟨Y,d,((h i).paid E hp).mono hi.le⟩

theorem Coating.transpose {t : SlotTape R L Trial} {k : A → t.base.Cut} (h : Coating w t k)
    (x : ℝ) : Coating w (t.transpose x) k where
  optic y := (h.optic y).transpose x
  mono := h.mono
  rk_eq := h.rk_eq
  cell := by
    intro y B hb v hv
    have e := h.cell y (B := B.shift x) (by rw [mass_shift]; exact hb) hv
    rw [mass_shift] at e
    exact e

namespace Glass

variable [R.IsDense] (g : Glass s P w q T K) (h : ∀ i : ℕ, Scales i P (Q i) s.good)
include g h

theorem cloud_rise (n : ℕ) :
    Cloud UFrame.omega s Q w q (n+1)
      (fun i => (T n).transpose i) (fun _ => K n) where
  valid i := (g.valid n).transpose_valid (h i)
  width _ := g.width n
  mult _ := g.mult n
  coat i := (g.coating n).transpose i
  faint x := faint_static h (T n).base (K n x)
  scalar := by
    intro B hr hb
    obtain ⟨M,hM⟩ := (g.cheap n).scalar hr (by rwa [g.width])
    refine ⟨M,fun i j => ?_⟩
    have p := (h i).paid _ (hM (j + i))
    rw [Int.cast_add,Int.cast_natCast,shift_box_add,mul_assoc,← Real.exp_add,add_neg_cancel_right] at p
    exact p
  marker := by
    intro B v hr hb hv ε he
    obtain ⟨M,hM⟩ := (g.cheap n).marker hr (by rwa [g.width]) hv ε he
    refine ⟨M,fun i j => SlotTape.offer_transpose ?_ (h i)⟩
    simpa only [Int.cast_add,Int.cast_natCast,shift_box_add,mul_assoc,Real.exp_add] using hM (j + i)
  efficient := by
    intro v hv ε he
    filter_upwards [(g.cheap n).efficient hv ε he] with m hm
    intro i j
    refine SlotTape.offer_transpose ?_ (h i)
    have e : q.high (m,j+i) = (q.high (m,j)).shift i := by
      simp [Probe.high,shift_box_add]
    have b : q.beta (m,j+i) = q.beta (m,j) * Real.exp i := by
      simp only [Probe.beta,Probe.scale,e,mass_shift,Int.cast_add,Int.cast_natCast,Real.exp_add]
      ring
    specialize hm (j+i)
    rw [SlotTape.Efficient,b,e,mass_shift,← mul_assoc] at hm
    exact hm
  accurate ε he := by
    filter_upwards [g.accurate n ε he] with m hm
    intro i l j B C d hd
    rw [(g.valid n).law_transpose (h i) hd]
    exact hm _ _ _ _ _ hd.unshift

theorem sky_rise :
    Sky UFrame.omega s Q w q (fun i n => (T n).transpose i) (fun _ => K) where
  probe := g.probe
  cloud := g.cloud_rise h
  coherent := by
    intro i n m hnm
    obtain ⟨f,hf,opt⟩ := g.coherent hnm
    exact ⟨f,hf.transpose _,fun x {B} hb =>
      opt x (B := B.shift i) (by rw [mass_shift]; exact hb)⟩

end Glass
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-!
## Vertical changes of Base for sectors

Two uses of ultralimits of towers. This translates into
Slot language exactly the vertical specialization compatibility
needed from the ambient API, and ends the proofs of Rebase and
CanPrint given that API.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections

/-- Window transport along relays of valid Bases. -/
class HasPortal : Prop where
  portal {I : Type} {u : UFrame I} [u.CI]
    {D : I → Base} [∀ i, (D i).Valid] {E : Base} [E.Valid]
    (e : Base.Relay u D E) (U : Set Nat.Primes) :
    Portal e.p (fun i => (D i).P) E.P U

/-- Discount scale and aperture transport on valid Bases. -/
class HasDiscount : Prop where
  scales (D : Base) [D.Valid] (x : ℝ) [(D.scale (discount x)).Valid] (U : Set Nat.Primes) :
    Scales x D.P (D.scale (discount x)).P U

variable [Base.HaveRelay] [HasPortal]

theorem can_print : CanPrint where
  produce := by
    intro X I _ _ _ _ u _ σ ν D _ U L a T v alb
    obtain ⟨_,dg⟩ := Base.Valid.exists_good (B := D)
    obtain ⟨E,eg,⟨e⟩⟩ := Base.HaveRelay.exists_good u (fun _ => D) (fun _ => dg)
    have := eg.valid
    have z := HasPortal.portal e U
    obtain ⟨T',vt,c⟩ := print_tower z v alb
    refine ⟨E,this,T',vt,fun n => ?_⟩
    obtain ⟨_,h⟩ := c n
    exact h.print' z

theorem rebase [Base.HaveScaled] [HasDiscount] : Rebase := by
  intro D _ s A _ _ r w _ h
  obtain ⟨L,q,T,K,g,_⟩ := h
  let src := fun i : ℕ => D.scale (discount i)
  obtain ⟨_,dg⟩ := Base.Valid.exists_good (B := D)
  obtain ⟨E,eg,⟨e⟩⟩ := Base.HaveRelay.exists_good UFrame.omega src (fun _ => dg.scale _)
  have := eg.valid
  have z := HasPortal.portal e s.good
  have sky := g.sky_rise (Q := fun i => (src i).P) (fun i => HasDiscount.scales D i _)
  exact ⟨E,this,sky.pass z⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
