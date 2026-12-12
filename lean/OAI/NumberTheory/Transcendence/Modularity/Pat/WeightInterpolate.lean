module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightGraph
public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightCluster
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgSpec
import OAI.NumberTheory.Transcendence.Modularity.Galois.Recover

/-!
# The interpolated Galois representation

At every family member pick candidate traces. In weight two they
are the traces of the given representations, hence continuous. The
concatenation belongs to Hub: membership in each finite level image
is closed, and witnessed at good Frobenii by T. So the candidate
is unique even at the distinguished entry. Now recover a Galois
representation over Hub from the trace: it suffices to check the
formula on the weight-two points.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

abbrev Systems := NF 0 → GR GQ ℂ

variable {p : Primes} {ρ : Res p} {e : Entry} {D : Systems}

lemma two_T (f : NF 0) (q : Primes) : (two f).T q = f.T q := by
  simp [two, Entry.T]

lemma two_S (f : NF 0) (q : Primes) : (two f).S q = f.S q := by
  simp [two, Entry.S]

lemma Candidate.agrees (hD : Attached₂ p D) (f : NF 0)
    {g : GQ} {x : OBar p} (hx : Candidate (two f) g x) :
    oToC p x = (D f).tr g := by
  apply (ιp p).symm.injective
  rw [oToC_apply, RingEquiv.symm_apply_apply]
  let m := (ιp p).symm.toRingHom
  rw [show (ιp p).symm _ = ((D f).map m).tr g from (GR.tr_map (D f) g m).symm]
  refine hx.mem (isClosed_eq (continuous_subtype_val.comp continuous_snd)
    ((GR.continuous_tr (hD.continuous f)).comp continuous_fst)) ?_
  filter_upwards [f.good_cofinite, (Set.finite_singleton p).compl_mem_cofinite]
    with q hq hn h t ht
  change t.val = ((D f).map m).tr _
  rw [GR.tr_conj, GR.tr_map, hD.trace_frob f hn hq, ← two_T f, ← ht]
  exact ((ιp p).symm_apply_apply t.val).symm

variable [Packets] [MixedTate.Modular.Weight.Theory] [FrobeniusDensity]

lemma Candidate.interpolate (hD : Attached₂ p D)
    {g : GQ} {x : OBar p} (hx : Candidate e g x) :
    ∃ t : Hub e ρ, value none t = x ∧
      ∀ i, Candidate (entries e ρ i) g (value i t) := by
  choose u hu using fun f : TwoPt ρ => candidate_exists f.prop
  have hcont (f : TwoPt ρ) : Continuous (u f) := by
    refine candidate_continuous (e := two f.val) fun z y => ⟨fun hy => oToC_injective p ?_, ?_⟩
    · exact ((hu f z).agrees hD f.val).trans (hy.agrees hD f.val).symm
    · rintro rfl; exact hu f z
  let v (a : GQ × OBar p) (i : Pt ρ) := i.elim a.2 (fun f => u f a.1)
  have hv (i) : Continuous (fun a => v a i) := by
    cases i with
    | none => exact continuous_snd
    | some f => exact (hcont f).comp continuous_fst
  suffices hm : v (g, x) ∈ graph p (entries e ρ) by
    refine ⟨⟨_, hm⟩, rfl, ?_⟩
    rintro (_ | f)
    · exact hx
    · exact hu f g
  refine mem_graph.mpr fun K hK s hs => ?_
  have := hs.to_subtype
  refine hx.mem ((isClosed_simultaneous K).preimage (f := fun a => s.domRestrict (v a))
    (continuous_pi fun i => hv i.val)) ?_
  have hgood : ∀ᶠ q in cofinite, ∀ i ∈ s, (entries e ρ i).Good q :=
    (eventually_all_finite hs).mpr fun i _ => (entries e ρ i).f.good_cofinite
  filter_upwards [R.eventually_single GLq.K hK.nhds, hgood,
    (Set.finite_singleton p).compl_mem_cofinite] with q hq hg hn h y hy
  have eT (i) (hi : i ∈ s) :
      oToC p (v (h * FrobQ q * h⁻¹, y) i) = (entries e ρ i).T q := by
    cases i with
    | none => exact hy
    | some f =>
      change oToC p (u f _) = (two f.val).T q
      rw [(hu f _).agrees hD f.val, GR.tr_conj,
        hD.trace_frob f.val hn (hg (some f) hi), two_T]
  refine ⟨TOp q, TOp_mem hn, fun ⟨i, hi⟩ w hw => ?_⟩
  change act (entries e ρ i).gl _ w = oToC p (v _ i) • w
  rw [act_TOp, eT i hi]
  exact (entries e ρ i).T_gl ((Rep.mem_Fixed _).mpr fun a ha =>
    (Rep.mem_Fixed _).mp hw _ (hq a ha))

variable [Lattice]

lemma trace_exists (hρ : ρ.Good) (he : e.Residual ρ) (hD : Attached₂ p D) :
    ∃ t : GQ → Hub e ρ, Continuous (value none ∘ t) ∧
      (∀ i, IsLocalRing.residue _ ∘ value i ∘ t = ρ.toBar.tr) ∧
      (∀ f, point (some f) ∘ t = (D f.val).tr) := by
  choose t ht using fun g => show ∃ y : Hub e ρ, ∀ i, Candidate (entries e ρ i) g (value i y) by
    obtain ⟨x, hx⟩ := candidate_exists he g
    obtain ⟨y, _, hy⟩ := hx.interpolate (ρ := ρ) hD
    exact ⟨y, hy⟩
  refine ⟨t, candidate_continuous (e := e) ?_, fun i => funext fun g =>
    (ht g i).residue hρ.continuous ?_, fun f => funext fun g =>
    (ht g (some f)).agrees hD f.val⟩
  · intro g x
    constructor
    · intro hx
      obtain ⟨y, rfl, hy⟩ := hx.interpolate (ρ := ρ) hD
      exact congrArg (value none) <| separated hρ he (t g) y fun f =>
        ((ht g (some f)).agrees hD f.val).trans ((hy (some f)).agrees hD f.val).symm
    · rintro rfl; exact ht g none
  · cases i with
    | none => exact he
    | some f => exact f.prop

omit [Packets] [MixedTate.Modular.Weight.Theory] [FrobeniusDensity] [Lattice] in
/-- In the valid identities we can always reconstruct determinant from matrix
if we have trace and pointwise validity with (unit) denominator. -/
private lemma recover_traces {A K I : Type*} [CommRing A] [CommRing K] (r : Recover)
    (f : I → A →+* K) (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (t : GQ → A) (hu : IsUnit (r.den t))
    (h : ∀ i, ∃ d, r.Valid (f i ∘ t) d) :
    ∃ d, r.Valid t d := by
  let d g := hu.unit⁻¹.val ^ 2 * (r.num t g).det
  refine ⟨d, Recover.Valid.of_family f hf (fun i => ?_)⟩
  obtain ⟨D, hD⟩ := h i
  have e : f i ∘ d = D := funext fun g => by
    dsimp only [d, Function.comp_apply]
    rw [map_mul, RingHom.map_det, r.map_num, hD.det, ← r.map_den, ← mul_assoc,
      ← map_pow, ← map_mul, ← mul_pow, show hu.unit⁻¹.val * r.den t = 1 from hu.unit.inv_mul,
      one_pow, map_one, one_mul]
  rw [e]
  exact hD

structure Model (D : Systems) (r : GR GQ (Hub e ρ)) : Prop where
  good : ρ.Good
  residual : e.Residual ρ
  attached₂ : Attached₂ p D
  continuous : Continuous (r.map (value none))
  reduce : (r.map (value none)).reduceBar = ρ.toBar
  change (f : TwoPt ρ) : ∃ s, r.map (point (some f)) = (D f.val).change s

open IsLocalRing

lemma model_exists (hρ : ρ.Good) (he : e.Residual ρ) (hD : Attached₂ p D) :
    ∃ r : GR GQ (Hub e ρ), Model D r := by
  obtain ⟨t, hct, hrt, hpt⟩ := trace_exists hρ he hD
  obtain ⟨R, hR⟩ := Recover.exists_handles ρ hρ.absIrr hρ.conj_ne_one
  have hH : R.Handles ρ.toBar := hR.map _
  let red i : Hub e ρ →+* kBar p := (residue _).comp (value i)
  have hrt' (i) : red i ∘ t = ρ.toBar.tr := hrt i
  have hd (i) : red i (R.den t) = 1 := by rw [R.map_den, hrt', hH.den]
  have hu : IsUnit (R.den t) := unit_graph _ fun i => by
    change IsUnit (value i (R.den t))
    rw [← isUnit_map_iff (residue _), show residue _ (value i (R.den t)) = 1 from hd i]
    exact isUnit_one
  obtain ⟨_, hv⟩ := recover_traces (A := Hub e ρ) (K := ℂ) R (fun f => point (some f))
    (fun a h => separated hρ he a 0 (fun f => (h f).trans (map_zero _).symm)) t hu
    (fun f => by rw [hpt]; exact ⟨_, R.valid_field _ (hD.odd _)⟩)
  obtain ⟨r, htr, _, hn⟩ := hv.exists_rep hu
  have hr (i) : (r.map (value i)).reduceBar = ρ.toBar := by
    rw [GR.reduceBar, GR.map_map]
    change r.map (red i) = _
    refine MonoidHom.ext fun g => Units.ext ?_
    rw [GR.map_apply_val, ← hH.num, ← hrt' i, ← R.map_num, hn]
    refine Matrix.ext fun a b => ?_
    change red i _ = red i (R.den t * _)
    rw [map_mul, hd, one_mul]
  have ha (i) : (r.map (value i)).AbsIrr := by
    refine (GR.absIrr_map _ (residue _)).mp ?_
    change (r.map (value i)).reduceBar.AbsIrr
    rw [hr]
    exact hρ.absIrr.map _
  refine ⟨r, hρ, he, hD, (ha none).continuous_of_tr ?_, hr _, fun f => ?_⟩
  · have : (r.map (value none)).tr = value none ∘ t := by
      funext g; rw [GR.tr_map, htr]; rfl
    exact this.symm ▸ hct
  · have hpa : (r.map (point (some f))).AbsIrr := by
      rw [point, ← GR.map_map]
      exact (ha _).map _
    have ht : (r.map (point (some f))).tr = (D f.val).tr := by
      rw [← hpt]
      funext g; rw [GR.tr_map, htr]; rfl
    obtain ⟨s, hs⟩ := (hpa.of_tr ht).exists_change ht.symm
    exact ⟨s, hs.symm⟩


end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
