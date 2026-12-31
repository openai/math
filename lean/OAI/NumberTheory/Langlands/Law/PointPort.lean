module

public import OAI.NumberTheory.Langlands.Law.Ink.Defs
public import OAI.NumberTheory.Langlands.PortCalc
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Straightening port values

Under stable splitting, unit pointed admissible ports are in
the closure of actual endomorphism ports on objects of unit length.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

open Filter Topology

variable {A C D : Ac.{0}} {ι : Type}

namespace Fmt

/-- Supported at `none`. -/
@[instance_reducible] def hub {X Y : A} (f : Mor X Y) : Fmt A (Option ι) :=
  ⟨X,Y, fun | none => f | some _ => 0⟩

theorem pair_hub [Fintype ι] (G : BiAF C A D) (p : Fmt C (Option ι))
    {X Y : A} (f : Mor X Y) :
    pair G p (hub f) = G.map (p.arr none) f := by
  simp [pair, Fintype.sum_option, hub]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := G.map_add (p.arr (some i)) (0 : Mor X Y) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

/-- Endomorphism tuple as a port with identity. -/
@[instance_reducible] def pointed {X : C} (x : ι → Mor X X) : Fmt C (Option ι) :=
  ⟨X,X, Ink.adjoin x⟩

theorem pointed_map {X : C} (x : ι → Mor X X) (F : AF C D) :
    pointed (fun i => F.map (x i)) = (pointed x).map F :=
  congrArg (Fmt.mk (F X) (F X)) (funext fun
    | none => (F.map_aid X).symm
    | some _ => rfl)

end Fmt

namespace PortVal

theorem cont_src : Continuous (src (A := A) (ι := ι)) := continuous_fst

theorem cont_tgt : Continuous (tgt (A := A) (ι := ι)) := continuous_snd.fst

theorem cont_rk (q : Fmt A ι) : Continuous fun v : PortVal A ι => v.rk q :=
  (continuous_apply q).comp continuous_snd.snd

abbrev focus [Tensor A] (v : PortVal A (Option ι)) : ℝ :=
  v.rk (.hub (aid (tUnit A)))

/-- Both wires and base arrow have unit size. -/
def IsPoint [Tensor A] (v : PortVal A (Option ι)) : Prop :=
  v.src = 1 ∧ v.tgt = 1 ∧ v.focus = 1

variable [Tensor A] [Abel C] [Measured C] [Fintype ι]

theorem focus_port (S : ActionA C A) (p : Fmt C (Option ι)) :
    (p.portVal S.toBiAF).focus = (len C).rk (p.arr none) := by
  change (len C).rk (Fmt.pair _ _ _) = _
  rw [Fmt.pair_hub]
  exact (len C).respectsSplit.sq _ _ (S.unit_nat (p.arr none))

theorem isPoint_port (S : ActionA C A) {X : C} (x : ι → Mor X X)
    (h : len C X = 1) : ((Fmt.pointed x).portVal S.toBiAF).IsPoint :=
  ⟨h,h,(focus_port S _).trans (((len C).rk_aid X).trans h)⟩

theorem pointed_of_isPoint (S : ActionA C A) (p : Fmt C (Option ι))
    (h : (p.portVal S.toBiAF).IsPoint) :
    ∃ (X : C) (x : ι → Mor X X), len C X = 1 ∧ (Fmt.pointed x).portVal S.toBiAF = p.portVal S.toBiAF := by
  have hk := (focus_port S p).symm.trans h.2.2
  have hi := (len_faithful C).isIso_iff.mpr ⟨hk.trans h.1.symm, hk.trans h.2.1.symm⟩
  refine ⟨p.src, fun i => p.arr (some i) ≫ₐ hi.iso.inv, h.1,
    ?_⟩
  apply Fmt.portVal_iso
  exact ⟨.refl _, hi.iso, by
    rintro (_ | i)
    · rfl
    · simp [Fmt.pointed,Ink.adjoin]⟩

end PortVal

variable [Abel A] [Tensor A] [Measured A]

/-- Endomorphism ports on unit length. -/
def unitPorts (A : Ac.{0}) [Abel A] [Tensor A] [Measured A] (ι : Type) [Fintype ι] :
    Set (PortVal A (Option ι)) :=
  {v | ∃ (X : A) (x : ι → Mor X X), len A X = 1 ∧ (Fmt.pointed x).portVal (tensorBi A) = v}

/-- Splitting monomorphisms after amplification. -/
def SplitsAfter (A : Ac.{0}) [Abel A] [Tensor A] [Measured A] : Prop :=
  ∀ ⦃X Y : A⦄ (f : Mor X Y), f.Monic → ∃ B, len A B = 1 ∧
    ∃ g : Mor (B ⊗ₒ Y) (B ⊗ₒ X), B ◁ₐ f ≫ₐ g = aid _

private theorem of_left {K : Ac} [Abel K] {X Y Z : K} {i : Mor X Y} {p : Mor Y Z}
    (h : ShortExactA i p) {r : Mor Y X} (hr : i ≫ₐ r = aid X) :
    ∃ s : Mor Z Y, s ≫ₐ p = aid Z := by
  obtain ⟨s,hs⟩ := h.epic.exists_desc (aid Y - r ≫ₐ i)
    (by rw [← h.exact.range, Mor.range_le_ker_iff, Mor.seq_sub, ← Mor.seq_assoc,
            hr, Mor.aid_seq, Mor.seq_aid, sub_self])
  refine ⟨s,h.epic.cancel.mp ?_⟩
  rw [← Mor.seq_assoc, hs, Mor.sub_seq, Mor.seq_assoc, Mor.range_le_ker_iff.mp h.exact.range.le]
  simp

variable [Fintype ι] [TensorMeasured A]

private abbrev pv (p : Fmt A (Option ι)) := p.portVal (tensorBi A)

private theorem scale (p : Fmt A (Option ι)) (a : A) :
    pv (p.map (tLeft a)) = len A a • pv p :=
  portVal_scales p (tLeft_scales a)
    ⟨fun _ _ => tAssoc .., fun f g => tAssoc_nat (aid a) f g⟩

private theorem straighten (h : SplitsAfter A) (p : Fmt A (Option ι)) :
    ∃ q, pv q = pv p ∧
    ∃ (X : A) (s : Mor X q.src) (t : Mor q.tgt X),
      s ≫ₐ q.arr none ≫ₐ t = aid X ∧ len A X = (pv q).focus := by
  let f := p.arr none
  obtain ⟨a,ha,t,ht⟩ := h _ f.range.incl_monic
  let F := tLeft a
  change Mor (F p.tgt) (F f.range.obj) at t
  change F.map f.range.incl ≫ₐ t = aid _ at ht
  have e := (tLeft_scales a).exact f.short_factor
  obtain ⟨b,hb,u,hu⟩ := h _ e.monic
  let G := tLeft b
  obtain ⟨s,hs⟩ := of_left ((tLeft_scales b).exact e) hu
  have hq : pv ((p.map F).map G) = pv p := by
    unfold F G; rw [scale, hb, one_smul, scale, ha, one_smul]
  refine ⟨_,hq, G (F f.range.obj), s, G.map t, ?_, ?_⟩
  · refine Eq.trans ?_ hs
    have hw : F.map f ≫ₐ t = F.map f.factor :=
      calc
        _ = F.map f.factor ≫ₐ F.map f.range.incl ≫ₐ t := by
          rw [← Mor.seq_assoc, ← F.map_seq, Mor.factor_incl]
        _ = _ := by rw [show F.map _ ≫ₐ t = _ from ht, Mor.seq_aid]
    change s ≫ₐ G.map (F.map f) ≫ₐ _ = _
    erw [← G.map_seq, hw]
  · rw [hq]
    refine Eq.trans ?_ (PortVal.focus_port (.regular A) p).symm
    unfold F G; rw [(tLeft_scales b).len_mul, hb, one_mul,
      (tLeft_scales a).len_mul, ha, one_mul]
    rfl

private theorem round (h : SplitsAfter A) (p : Fmt A (Option ι)) :
    ∃ (X : A) (x : ι → Mor X X), len A X = (pv p).focus ∧
      ∀ q : Fmt A (Option ι),
        (pv (.pointed x)).rk q ≤ (pv p).rk q ∧
        (pv p).rk q -
          (((pv p).src - (pv p).focus) * len A q.src +
           ((pv p).tgt - (pv p).focus) * len A q.tgt) ≤ (pv (.pointed x)).rk q := by
  obtain ⟨r,e,X,s,t,he,hX⟩ := straighten h p
  rw [← e]
  let x i := s ≫ₐ r.arr (some i) ≫ₐ t
  refine ⟨X,x,hX,fun q => ?_⟩
  let a := (tRight q.src).map s
  let b := (tRight q.tgt).map t
  let f := Fmt.pair (tensorBi A) r q
  have e' : (pv (.pointed x)).rk q = (len A).rk (a ≫ₐ f ≫ₐ b) := by
    apply congrArg (len A).rk
    unfold f Fmt.pair
    rw [Mor.sum_seq, Mor.seq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (tensorBi A).map s (aid _) ≫ₐ _ ≫ₐ (tensorBi A).map t (aid _)
    erw [← (tensorBi A).map_seq _ t _ _, ← (tensorBi A).map_seq]
    rw [Mor.aid_seq, Mor.seq_aid]
    cases i with
    | none => rw [he]; rfl
    | some _ => rfl
  rw [e', ← hX]
  refine ⟨((len A).rk_seq_le_right ..).trans ((len A).rk_seq_le_left ..), ?_⟩
  have ha : a.Monic := (tRight_scales _).exact.map_monic
    (Mor.Monic.of_seq (by rw [he]; exact (IsoA.refl _).hom_monic))
  have hb : b.Epic := (tRight_scales _).exact.map_epic
    (Mor.Epic.of_seq (by rw [Mor.seq_assoc, he]; exact (IsoA.refl _).hom_epic))
  have h1 := (len A).le_rk_seq_add f b
  have h2 := (len A).le_rk_seq_add a (f ≫ₐ b)
  rw [Length.rk_monic _ ha] at h2
  rw [Length.rk_epic _ hb] at h1
  change (len A).rk f - ((len A r.src - _) * _ + (len A r.tgt - _) * _) ≤ _
  linarith! only [h1,h2,(tRight_scales q.src).len_mul X,
    (tRight_scales q.src).len_mul r.src, (tRight_scales q.tgt).len_mul X,
    (tRight_scales q.tgt).len_mul r.tgt]

open PortVal in
theorem PortVal.Admissible.unit [AllLengths A] {v : PortVal A (Option ι)}
    (hv : v.Admissible) (h : SplitsAfter A) (hp : v.IsPoint) :
    v ∈ closure (unitPorts A ι) := by
  let l := comap pv (𝓝 v)
  have hne : l.NeBot := by
    exact comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hv)
  have ht : Tendsto pv l (𝓝 v) := tendsto_comap
  have hs := (cont_src.tendsto v).comp ht
  have hk := (cont_tgt.tendsto v).comp ht
  have hf : Tendsto (fun p => (pv p).focus) l (𝓝 1) := hp.2.2 ▸
    ((cont_rk _).tendsto v).comp ht
  rw [hp.1] at hs
  rw [hp.2.1] at hk
  choose X x hX hq using round (ι := ι) h
  have hlen : Tendsto (fun p => len A (X p)) l (𝓝 1) :=
    hf.congr (fun p => (hX p).symm)
  have ht' : Tendsto (fun p => pv (.pointed (x p))) l (𝓝 v) := by
    refine Tendsto.prodMk_nhds ((show 1 = v.1 from hp.1.symm) ▸ hlen)
      (Tendsto.prodMk_nhds ((show 1 = v.2.1 from hp.2.1.symm) ▸ hlen)
        (tendsto_pi_nhds.mpr fun q => ?_))
    have hi := ((cont_rk q).tendsto v).comp ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hi (fun p => (hq p q).2) (fun p => (hq p q).1)
    simpa only [sub_self, zero_mul, add_zero, sub_zero] using!
      hi.sub (((hs.sub hf).mul_const (len A q.src)).add
        ((hk.sub hf).mul_const (len A q.tgt)))
  have hnorm := (hlen.inv₀ one_ne_zero).smul ht'
  rw [inv_one, one_smul] at hnorm
  refine isClosed_closure.mem_of_tendsto hnorm ?_
  filter_upwards [hlen.eventually (lt_mem_nhds zero_lt_one)] with p hp
  obtain ⟨a,ha⟩ := AllLengths.exists_len (C := A) _ (inv_nonneg.mpr ((len A).nonneg (X p)))
  apply subset_closure
  refine ⟨_, fun i => (tLeft a).map (x p i), ?_, ?_⟩
  · rw [(tLeft_scales a).len_mul, ha, inv_mul_cancel₀ (ne_of_gt hp)]
  · rw [Fmt.pointed_map, ← ha]; exact Law.scale _ _

end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands.Law

variable {A C : Ac.{0}} {ι κ : Type}

namespace PortVal

/-- Rename letters by a bijection. -/
def reindex (v : PortVal A ι) (e : κ ≃ ι) : PortVal A κ :=
  (v.src, v.tgt, fun q => v.rk (q.reindex e.symm))

theorem continuous_reindex (e : κ ≃ ι) : Continuous fun v : PortVal A ι => v.reindex e :=
  cont_src.prodMk (cont_tgt.prodMk (continuous_pi fun _ => cont_rk _))

variable [Fintype ι] [Fintype κ]

theorem reindex_port [Abel C] [Measured C] (S : BiAF C A C) (p : Fmt C ι) (e : κ ≃ ι) :
    (p.portVal S).reindex e = (p.reindex e).portVal S := by
  refine congrArg (fun r => (len C p.src, len C p.tgt, r)) (funext fun q => ?_)
  apply congrArg (len C).rk
  unfold Fmt.pair
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by simp [Fmt.reindex])

variable [Tensor A] [Abel A] [Measured A]

theorem Admissible.reindex {v : PortVal A ι} (h : v.Admissible) (e : κ ≃ ι) :
    (v.reindex e).Admissible := by
  refine closure_minimal ?_ (isClosed_admissible.preimage (continuous_reindex e)) h
  rintro _ ⟨p,rfl⟩
  change ((p.portVal (tensorBi A)).reindex _).Admissible
  rw [reindex_port]
  exact admissible_portVal _

end PortVal

variable [Fintype ι]
variable [Tensor A] [Abel A] [Measured A]
variable [PortCriterion]

theorem admissible_of_realizable [Abel C] [Measured C] [TensorMeasured A]
    {S : ActionA C A} (h : S.IsRealizable) (p : Fmt C ι) :
    (p.portVal S.toBiAF).Admissible := by
  let e := Fintype.equivFin ι
  have g := ((realizable_iff_portVal S).mp h (p.reindex e.symm)).reindex e
  rwa [PortVal.reindex_port,
    show (p.reindex e.symm).reindex e = p from congrArg (Fmt.mk p.src p.tgt)
      (funext fun i => congrArg p.arr (e.symm_apply_apply i))] at g

theorem PortVal.Admissible.restrict' [Tensor C] [Abel C] [Measured C] [TensorMeasured A]
    {v : PortVal C ι} (h : v.Admissible)
    {j : TFun A C} (hj : j.External) :
    (v.restrict j.toAF).Admissible := by
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage
    (PortVal.continuous_restrict j.toAF)) h
  rintro _ ⟨p,rfl⟩
  exact admissible_of_realizable (S := (ActionA.regular C).restrict j) hj p

end OAI.NumberTheory.Langlands.Law
