module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RawForm
public import OAI.NumberTheory.Langlands.Under
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Calm ropes viewed in a chosen arithmetic limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith}
variable [Serre.Available.{0}] {X Y : Raw U R}

variable {T L : Arith} {s : Map T L} (l : ALim U (fun _ => R) s)

namespace Rope

variable {x : Rope X} {y : Rope Y}

def Stable.raw (h : x.Stable) : Arith.Raw l (fun i => (x.B i).gen) (l.under X) :=
  ⟨h.bd, l.under.iso h.iso.symm⟩

theorem Stable.raw_cut (h : x.Stable) (p : x.Cuts) :
    (h.raw l).cut p = l.under.sub (x.cut p) := by
  rw [h.cut_eq]
  change _ = l.under.sub (h.iso.hom.pull _)
  rw [h.iso.pull_eq_push, l.under_exact.sub_push, l.under_sub]
  rfl

private theorem under_bip (X Y : Raw U R) :
    l.under.bipIso X Y =
      l.g.bipIso ((rawPlan U R).repr X) ((rawPlan U R).repr Y) := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, AF.bipIso_hom_fst]
    exact l.under_q_map _
  · rw [AF.bipIso_hom_snd, AF.bipIso_hom_snd]
    exact l.under_q_map _

theorem Stable.raw_plus (h : x.Stable) (k : y.Stable) :
    (h.plus k).raw l =
      ((h.raw l).bip (k.raw l)).via (l.under.bipIso ..).symm := by
  apply Arith.Raw.ext
  apply IsoA.ext
  apply (l.under.bipIso X Y).hom_isIso.cancel_right.mp
  change l.under.map (h.plus k).iso.inv ≫ₐ _ =
    (_ ≫ₐ (l.under.bipIso X Y).inv) ≫ₐ _
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, h.iso_plus k]
  refine (l.under.bipIso_natural h.iso.inv k.iso.inv).trans ?_
  rw [under_bip]
  rfl

theorem Stable.raw_tensor (h : x.Stable) (k : y.Stable) :
    (h.tensor k).raw l =
      ((h.raw l).tensor (k.raw l)).via (l.under.mul ..) := by
  apply Arith.Raw.ext
  apply IsoA.ext
  apply (l.under.mul X Y).inv_isIso.cancel_right.mp
  change l.under.map (h.tensor k).iso.inv ≫ₐ _ =
    (_ ≫ₐ (l.under.mul X Y).hom) ≫ₐ _
  rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, h.iso_tensor k]
  exact l.under.mul_inv_nat h.iso.inv k.iso.inv

theorem Stable.raw_unit (h : (unit U R).Stable) :
    h.raw l = (Arith.Raw.unit l).via l.under.unit := by
  apply Arith.Raw.ext
  apply IsoA.ext
  change l.under.map h.iso.inv = l.under.unit.inv ≫ₐ _
  rw [iso_unit h]
  exact (l.under.map_aid _).trans l.under.unit.inv_hom.symm

namespace Calm

def form (h : x.Calm) : Form (l.under X) :=
  (h.stable.raw l).form h.ui

theorem form_plus (h : x.Calm) (k : y.Calm) :
    (h.plus k l.closed).form l =
      ((h.form l).bip (k.form l)).reframe (l.under.bipIso ..).symm := by
  unfold form
  erw [h.stable.raw_plus l k.stable, Arith.Raw.via_form, Arith.Raw.bip_form]

theorem form_tensor (h : x.Calm) (k : y.Calm) :
    (h.tensor k l.closed).form l =
      ((h.form l).tensor (k.form l)).reframe (l.under.mul ..) := by
  unfold form
  erw [h.stable.raw_tensor l k.stable, Arith.Raw.via_form, Arith.Raw.tensor_form]

theorem form_unit (h : (unit U R).Calm) :
    h.form l = L.unit.form.reframe l.under.unit := by
  unfold form
  erw [Stable.raw_unit, Arith.Raw.via_form, Arith.Raw.unit_form]

theorem form_transfer {z : Rope X} (h : x.Calm) (k : z.Calm) (e : x.Agrees z) :
    h.form l = k.form l := by
  choose j hj using e
  choose f hf using fun i => (hj i).lift
  rw [← (h.form l).reframe_refl]
  refine Arith.Raw.form_iso _ _ _ _ (fun i => (f i).hom)
    (Eventually.of_forall fun i => (f i).hom_isIso) _ ?_
  simp_rw [hf]
  have r := h.stable.relate k.stable j hj
  unfold Arith.Raw.map
  erw [AF.atMor_eq_iff, IsoA.refl_hom, Mor.seq_aid]
  change _ ≫ₐ l.under.map k.stable.iso.inv = l.under.map h.stable.iso.inv
  erw [← l.under_map (x.obj _) (z.obj _) (fun i => (j i).hom), ← AF.map_seq]
  congr 1
  apply h.stable.iso.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, r, IsoA.hom_inv, IsoA.hom_inv]

end Calm

def value (x : Rope X) (p : x.Cuts) : EReal := limsup (fun i => (x.B i).d (p i)) U.f

def d (x : Rope X) (K : Sb X) : EReal := ⨆ p, ⨆ (_ : x.cut p = K), x.value p

structure Wins (x : Rope X) (p : x.Cuts) (K : Sb X) : Prop where
  eq : x.cut p = K
  val : x.value p = x.d K

theorem value_le (x : Rope X) (p : x.Cuts) : x.value p ≤ x.d (x.cut p) :=
  le_iSup₂ (f := fun q (_ : x.cut q = x.cut p) => x.value q) p rfl

omit [Serre.Available] in
theorem tendsto_sup (U : UFrame I) (f : I → EReal) :
    Tendsto f U.f (𝓝 (limsup f U.f)) := by
  have h : Tendsto f U.f (𝓝 _) := (U.ultra.map f).le_nhds_lim
  rwa [h.limsup_eq]

theorem tendsto_value (x : Rope X) (p : x.Cuts) :
    Tendsto (fun i => (x.B i).d (p i)) U.f (𝓝 (x.value p)) :=
  tendsto_sup ..

theorem Wins.tendsto {p K} (h : x.Wins p K) :
    Tendsto (fun i => (x.B i).d (p i)) U.f (𝓝 (x.d K)) :=
  h.val ▸ x.tendsto_value p

theorem wins_of_le {p K} (e : x.cut p = K) (h : x.d K ≤ x.value p) : x.Wins p K :=
  ⟨e, le_antisymm (e ▸ x.value_le p) h⟩

namespace Calm

variable (h : x.Calm)

private def pre (K : Sb X) :=
  ((l.iso h.ui).trans (h.stable.raw l).iso).hom.pull (l.under.sub K)

private theorem pre_injective : Function.Injective (h.pre l) :=
  ((l.iso h.ui).trans (h.stable.raw l).iso).sub.symm.injective.comp
    l.under_isEquiv.faithful.sub_injective

private theorem pre_cut (p : x.Cuts) :
    h.pre l (x.cut p) = l.wideCut h.ui p := by
  unfold pre
  rw [← h.stable.raw_cut, IsoA.trans_hom, Mor.seq_pull]
  unfold Arith.Raw.cut AF.atSub
  rw [Mor.Monic.pull_push (IsoA.hom_monic _)]
  rfl

private theorem realizes (K : Sb X) :
    (h.form l).d (l.under.sub K) = x.d K ∧ ∃ p, x.Wins p K := by
  unfold form Arith.Raw.form
  rw [Form.d_reframe, Bundle.d_form]
  have up : x.d K ≤ (s.bundle (l.bundle h.ui)).d (h.pre l K) := by
    apply iSup₂_le
    rintro p rfl
    rw [h.pre_cut]
    exact l.upper h.ui p _ (x.tendsto_value p)
  obtain ⟨p, ep, tp⟩ := l.lower h.ui (h.pre l K)
  rw [← h.pre_cut] at ep
  have hp : x.Wins p K := wins_of_le (h.pre_injective l ep)
    (up.trans_eq tp.limsup_eq.symm)
  exact ⟨tp.limsup_eq.symm.trans hp.val, p, hp⟩

theorem degree (K : Sb X) : (h.form l).d (l.under.sub K) = x.d K :=
  (h.realizes l K).1

include l h

theorem wins (K : Sb X) : ∃ p, x.Wins p K := (h.realizes l K).2

theorem wins_top : x.Wins (fun _ => ⊤) ⊤ := by
  refine ⟨h.stable.cut_top, ?_⟩
  rw [← h.degree l, AF.sub_top, Form.d_top]
  unfold form Arith.Raw.form value
  rw [Form.deg_reframe, Bundle.deg_form, show (s.bundle (l.bundle h.ui)).deg =
    (l.bundle h.ui).deg from s.deg_eq _]
  simp only [Bundle.d_top]
  exact (EReal.tendsto_coe.mpr (l.deg h.ui)).limsup_eq

theorem d_ne_top (K : Sb X) : x.d K ≠ ⊤ := by rw [← h.degree l]; exact Form.d_ne_top _ _

end Calm

variable {z : Rope X}

omit [Serre.Available] in
theorem link_d {A : R.G} {a b : Cable A} {j} (k : a.Link b j) (p) :
    b.B.d (j.hom.push p) = a.B.d p := by
  rw [← Bundle.d_form, ← k.form, Form.d_reframe_push, Bundle.d_form]

theorem link_value {j : ∀ i, IsoA (x.B i).gen (z.B i).gen}
    (k : ∀ i, (x.cable i).Link (z.cable i) (j i)) (p : x.Cuts) :
    z.value (fun i => (j i).hom.push (p i)) = x.value p :=
  limsup_congr (Eventually.of_forall fun i => link_d (k i) _)

private theorem Agrees.d_le (k : x.Agrees z) (K : Sb X) : x.d K ≤ z.d K := by
  choose j hj using k
  apply iSup₂_le
  rintro p rfl
  rw [← cut_link hj, ← link_value hj]
  exact z.value_le _

theorem Agrees.d_eq (k : x.Agrees z) (K : Sb X) : x.d K = z.d K :=
  le_antisymm (k.d_le K) (k.symm.d_le K)

theorem Wins.link {p K} (h : x.Wins p K) {j : ∀ i, IsoA (x.B i).gen (z.B i).gen}
    (k : ∀ i, (x.cable i).Link (z.cable i) (j i)) :
    z.Wins (fun i => (j i).hom.push (p i)) K :=
  ⟨(cut_link k p).trans h.eq, (link_value k p).trans (h.val.trans
    (Agrees.d_eq (fun i => (k i).agrees) K))⟩

end Rope

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
