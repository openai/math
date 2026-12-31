module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Raw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Projects
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic

/-!
# Assembling the label tower

Assuming `StampResult`. Includes affordable promotion.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ProbabilityTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Trials

open ArithmeticIntersections Samples
open scoped Ac

variable {R : Arith} [Arith.Coherent R] [Arith.Complete R] {P : PrimePlaces R}
  {L : ℝ} {t t' : Readings P L} {q : Probe L} {s : Signal}
  {B C : Box L} {p : Nat.Primes} {r : ℝ} {j : ℤ}

abbrev tape (t : Readings P L) : SlotTape R L Trial :=
  ⟨t.toSlotScalar, fun B => mark (t.gen B)⟩

namespace StampResult

variable (h : StampResult) (v : Valid t q s)
include h v

theorem projects (v' : Valid t' q s) {f : Mor t.base.gen t'.base.gen} (hf : Projects t t' f) :
    (tape t).Projects (tape t') f where
  toProjects := hf.toProjects
  push_cell hb := h.transport (v.standard (hb.trans_le hf.width_le)) (v'.standard hb)
    f.push_mono f.push_bot (hf.push hb.le) (hf.gen hb) 1 (by
      intro a ha
      rw [Sb.rk_bot, Sb.rk_bot, one_mul,
        ((hf.monicOn v.toValid v'.toValid hb.le).mono ha).rk_push])

section

variable (hv : P.ValidOn s.good)
include hv

theorem specializes (hb : B.mass < t.width) (hp : p ∈ s.good) (hr : 0 < r) (u) :
    (mark (t.spec p r B)).cell u = P.sp p 0 r t.base (((tape t).mark B).cell u) := by
  obtain ⟨hs,e⟩ := v.specializes hb hp hr
  have := hv.spec hp
  refine (h.transport (v.standard hb) hs ((P.spec p).sp_mono ..) ((P.spec p).sp_bot ..)
    rfl e (Arith.width 0 r) (fun a _ => ?_) u).symm
  rw [(P.spec p).rk_sp, hv.weight hp, one_mul, Arith.rk_sb_bot, Sb.rk_bot, sub_zero, sub_zero]

theorem markAt (hb : B.mass < t.width) (hp : p ∈ s.good) (hr : 0 < r) :
    (tape t).markAt P p r B = mark (t.spec p r B) :=
  PMeter.image_unique (h.specializes v hv hb hp hr)

variable (hs : s.Valid)
include hs

theorem pair (l : (tape t).Reads s.good p j B C r) :
    ((tape t).markAt P p r B).Fits ((tape t).markAt P p r C) ∧
    Calibre ((tape t).lensPair P p r B C).law products (s.rho p j) 6 := by
  rw [SlotTape.lensPair, h.markAt v hv l.src l.mem l.pos, h.markAt v hv l.tgt l.mem l.pos]
  obtain ⟨Y, hy, hc, le, cells⟩ := v.couples l.src l.tgt l.mem l.toLens
  exact h.fits (v.specializes l.src l.mem l.pos).1 hy (v.specializes l.tgt l.mem l.pos).1 hc
    (hs.bound p l.mem j) le cells

theorem valid : (tape t).Valid P s.good σ where
  toRich := v.toRich
  prob := by infer_instance
  carrier hb := h.carrier (v.standard hb)
  law hb := h.law (v.standard hb)
  mark_mono le hc := h.mono (v.standard ((mass_mono le).trans_lt hc)) (v.standard hc)
    (v.mono le hc.le) (v.gen_mono le hc)
  specializes hp hb hr := ⟨_, h.specializes v hv hb hp hr⟩
  fits l := (h.pair v hv hs l).1

end

variable (hm : t.mult = 1)
include hm

theorem cheap_cell {C : Samples.Family t.toSlotScalar → Prop}
    (hc : Affordable t.toSlotScalar q C)
    (base : ∀ i b u, C (fun B => test (t.gen B) i b u))
    (s₀ : Set Raw) (hs₀ : MeasurableSet s₀) :
    C (fun B => (raw (t.gen B)).cell s₀) := by
  let μ := iid Index 2
  let W (s : Set Raw) := fun B => (raw (t.gen B)).cell s
  have close {s} {X} (hX : C X) (he : ∀ B : Box L, B.mass < t.width → W s B = X B) :
      C (W s) := hc.closed fun ε hε => ⟨X, hX, fun B _ hb => by
        rw [he B hb, rdist_self]
        exact mul_nonneg hε.le B.mass_pos.le⟩
  have appr {s u : Set Raw} (hs : MeasurableSet s) (hu : MeasurableSet u)
      {ε} (he : μ.real (symmDiff s u) ≤ ε) (B : Box L) (_ : RatBox B)
      (hb : B.mass < t.width) :
      rdist (W s B) (W u B) ≤ ε * B.mass := by
    have g := h.stamp (v.standard hb)
    unfold W
    rw [PMeter.rdist_cell _ hs hu, PMeter.measureReal_eq_mul_law, g.carrier, g.law, Sb.rk_bot,
      v.rk_slot hb.le, hm, one_mul, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right he B.mass_pos.le
  refine (Meter.event_induction rays_gen (fun s => C (W s) ∧ C (W sᶜ))
    ?_ ?_ ?_ ?_ ?_ s₀ hs₀).1
  · rintro _ ⟨i,t,rfl⟩
    exact ⟨close (base i false t) fun _ hb => (h.stamp (v.standard hb)).cell ..,
      close (base i true (-t)) fun _ hb => (h.stamp (v.standard hb)).compl ..⟩
  · rw [compl_empty]
    exact ⟨close hc.bot fun _ _ => PMeter.cell_empty _, close hc.slot fun _ hb =>
      (h.stamp (v.standard hb)).carrier⟩
  · intro s _ ih
    simpa using ih.symm
  · intro s t hs ht ih ik
    rw [compl_union]
    exact ⟨close (hc.sup ih.1 ik.1) fun _ _ => PMeter.cell_union _ hs ht,
      close (hc.inf ih.2 ik.2) fun _ _ => PMeter.cell_inter _ hs.compl ht.compl⟩
  · intro u hu mo ih
    have hlim : Tendsto (fun n => μ.real (u n)) atTop (𝓝 (μ.real (⋃ i, u i))) :=
      (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_iUnion_atTop mo)
    have he (ε) (hε : 0 < ε) : ∃ n, μ.real (symmDiff (⋃ i, u i) (u n)) ≤ ε := by
      obtain ⟨n, hn⟩ := (hlim.eventually (le_mem_nhds (sub_lt_self _ hε))).exists
      refine ⟨n, ?_⟩
      rw [symmDiff_comm, symmDiff_of_le (show u n ≤ ⋃ i, u i from subset_iUnion _ _),
        measureReal_sdiff (subset_iUnion _ _) (hu n)]
      exact sub_le_comm.mp hn
    constructor <;> refine hc.closed fun ε hε => ?_ <;> obtain ⟨n,hn⟩ := he ε hε
    · exact ⟨_, (ih n).1, appr (.iUnion hu) (hu n) hn⟩
    · exact ⟨_, (ih n).2, appr (.compl (.iUnion hu)) (hu n).compl
        (by rwa [compl_symmDiff_compl])⟩

theorem cheap (hv : P.ValidOn s.good) (hs : s.Valid) (hq : q.Valid) :
    (tape t).UniformCheap σ q := by
  obtain ⟨C, hc, hb⟩ := v.affordable
  have hmark (u : Set Trial) (hu : MeasurableSet u) :
      C (fun B => ((tape t).mark B).cell u) := by
    have e (B) : ((tape t).mark B).cell u = (raw (t.gen B)).cell (encode ⁻¹' u) :=
      PMeter.cell_map (hf := encode_meas) _ hu
    rw [funext e]
    exact h.cheap_cell v hm hc hb _ (encode_meas hu)
  refine ⟨hc.scalar, ?_, ?_⟩
  · intro B u hr hw hu
    exact hc.uniform (hmark u hu) hr hw
  · intro u hu ε hε
    filter_upwards [hc.efficient (hmark u hu) ε hε,
      hq.ref_mass.eventually (gt_mem_nhds v.width_pos)] with k he hw n
    let B := q.high (k,n)
    have hB : B.mass < (tape t).width := by rw [q.mass_eq]; exact hw
    have hr : rk (((tape t).mark B).cell u) / B.mass = σ.real u := by
      rw [(h.valid v hv hs).rk_cell hB hu, show (tape t).mult = 1 from hm, one_mul,
        mul_div_cancel_left₀ _ B.mass_pos.ne']
    rw [SlotTape.Efficient, ← hr]
    exact he n

end StampResult

theorem assemble (h : StampResult) : TrialsResult := by
  rintro R _ _ P s hv hs ⟨L,q,T,hq,v,hw,hm,hp⟩
  refine ⟨L,q,fun n => tape (T n),σ, ⟨fun n => h.valid (v n) hv hs,hw,hm,?_⟩,
    hq, fun n => h.cheap (v n) (hm n) hv hs hq, second,
    fun n => calibrated (fun l => (h.pair (v n) hv hs l).2)⟩
  intro n m hnm
  obtain ⟨f,hf⟩ := hp n m hnm
  exact ⟨f, h.projects (v m) (v n) hf⟩

end Trials
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
