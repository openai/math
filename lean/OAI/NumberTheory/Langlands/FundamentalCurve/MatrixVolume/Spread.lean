module
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Flow.Characteristic
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Packet

/-! Spread closure including non-positive boundary. -/


noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


variable [Fintype ι] [Fintype κ]

private lemma Flow.nonneg {S : Type} (F : Flow A a V ι κ S)
    (H : space A (ι ⊕ κ)) :
    0 ≤ F.f (H,1) :=
  ge_of_tendsto (F.evolution.floor_lim H 1)
    (F.ok.mono fun _ h => (F.laws.range ((h.run _ _).herm (herm H) a)).1)

private lemma Flow.mono {S : Type} (F : Flow A a V ι κ S)
    (H K : space A (ι ⊕ κ)) (hp : PSD (K.val-H.val)) :
    F.f (H,1) ≤ F.f (K,1) := by
  refine le_of_tendsto_of_tendsto (F.evolution.floor_lim H 1)
    (F.evolution.floor_lim K 1) (F.ok.mono fun s h => ?_)
  obtain ⟨X,hx⟩ := (h.run (F.N s) (Discrete.floor (F.N s) 1)).compression a
  apply F.laws.mono (hx.herm (herm H)) (hx.herm (herm K))
  have he := hx.add H.val (K.val-H.val)
  rw [add_sub_cancel] at he
  rw [he,add_sub_cancel_left]
  exact hp.sandwich X

variable {B : Rect n ι κ} {C : Sq n κ}

private lemma boundary [DecidableEq κ] (ha : 0 < a) (hn : 0 < n)
    (hc : Herm A C) (hp : ¬Pos C) (x y : ℝ)
    (h : ∀ t : ℝ, 0 < t → Pos (C + t • 1) → x ≤ factor a (C + t • 1)*y) :
    x ≤ 0 := by
  let X := fun t : ℝ => C + t • (1 : Sq n κ)
  have hx t : Herm A (X t) := hc.add (Herm.one.smul t)
  have cx : Continuous X := by unfold X; fun_prop
  let S := {t | Pos (X t)}
  have hs : S.Nonempty := by
    obtain ⟨t,_,ht⟩ := exists_pos_shift hc.1
    exact ⟨t,ht⟩
  have hu {t t'} (ht : Pos (X t)) (hle : t ≤ t') : Pos (X t') := by
    rw [show X t' = X t + (t'-t) • 1 by rw [sub_smul]; unfold X; abel]
    exact ht.add (Pos.one.psd.smul (sub_nonneg.mpr hle))
  have hb : 0 ∈ lowerBounds S := by
    intro t ht
    by_contra! hlt
    exact hp (by simpa [X] using hu ht hlt.le)
  let r := sInf S
  have hr : 0 ≤ r := le_csInf hs (fun _ ht => hb ht)
  have hg {t} (ht : r < t) : Pos (X t) := by
    obtain ⟨_,h₁,h₂⟩ := exists_lt_of_csInf_lt hs ht
    exact hu h₁ h₂.le
  have np : ¬Pos (X r) := by
    intro hp
    obtain ⟨t,ht,hp'⟩ := (eventually_mem_nhdsWithin.and
      ((cx.continuousWithinAt (s := Iio r)).eventually (pos_near hp))).exists
    exact (show t < r from ht).not_ge (csInf_le ⟨_,hb⟩ (hp' (hx t).1))
  have ps : PSD (X r) := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (flat_hermitian.mpr (hx r).1)
    intro z
    have cq : Continuous (fun t => star z ⬝ᵥ flat (X t) *ᵥ z) :=
      continuous_const.dotProduct ((continuous_flat.comp cx).matrix_mulVec continuous_const)
    refine ge_of_tendsto (cq.continuousWithinAt (s := Ioi r)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hg ht).psd.flat.dotProduct_mulVec_nonneg _
  have dz : determinant (X r) = 0 := by
    have h₀ : 0 ≤ determinant (X r) := by
      rw [determinant_eq]
      exact (Complex.nonneg_iff.mp ps.flat.det_nonneg).1
    exact le_antisymm (not_lt.mp (fun ht => np (pos_iff.mpr ⟨ps,ht⟩))) h₀
  have han : 0 < a / n := by positivity
  have cf : Continuous (fun t => factor a (X t)*y) := by
    have cd := (contDiff_determinant (k := 0)).continuous.comp cx
    exact (cd.rpow continuous_const (fun _ => .inr han)).mul continuous_const
  suffices x ≤ factor a (X r)*y by simpa [factor,dz,Real.zero_rpow han.ne'] using this
  refine ge_of_tendsto (cf.continuousWithinAt (s := Ioi r)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t (hr.trans_lt ht) (hg ht)

section
variable [DecidableEq κ]

private lemma slot_pos {S : Type} (L : Laws A a V) (u : Ultrafilter S) (N : S → κ → ℕ)
    (hn : ∀ j, Tendsto (fun s => N s j) u atTop) (h : Herm A (attach D B C)) (hp : Pos C) :
    (Flow.plain ι L u N hn).f (h.shift.vec,1) =
      factor a C * V.v (schur D B C) := by
  let F := Flow.plain ι L u N hn
  obtain ⟨G,hg,he⟩ := F.evaluate_one h.shift hp
  rw [he]
  congr 1
  refine tendsto_nhds_unique_of_eventuallyEq (F.limit_zero G) tendsto_const_nhds
    (Eventually.of_forall fun s => ?_)
  rw [hg]
  change V.v ((Rows.plain n ι).mat a (schur D B C)) = _
  rw [Rows.mat_plain]

private lemma slot_eq {S : Type} (L : Laws A a V) (u : Ultrafilter S) (N : S → κ → ℕ)
    (hn : ∀ j, Tendsto (fun s => N s j) u atTop) (h : Herm A (attach D B C)) :
    (Flow.plain ι L u N hn).f (h.shift.vec,1) = V.slot a D B C := by
  let F := Flow.plain ι L u N hn
  rw [Volume.slot]
  split
  next hp => exact slot_pos L u N hn h hp
  next hp =>
    refine le_antisymm (boundary L.pos L.n_pos h.right hp _ (V.v D) ?_) (F.nonneg _)
    intro t ht hp'
    have h' : Herm A (attach D B (C + t • 1)) :=
      h.left.attach h.off (h.right.add (Herm.one.smul t))
    refine (F.mono _ h'.shift.vec ?_).trans ?_
    · have he : h'.shift.vec.val - h.shift.vec.val = attach 0 0 (t • 1) := by
        ext (i|i) (j|j) : 1 <;> simp [attach]
      rw [he, psd_attach (Pos.one.smul ht)]
      simp [schur, PSD.zero]

    · rw [slot_pos L u N hn h' hp']
      apply mul_le_mul_of_nonneg_left _ (hp'.factor_pos a).le
      apply L.mono (h.left.schur h.off h'.right hp') h.left
      rw [schur, sub_sub_cancel]
      exact hp'.inverse.psd.sandwich B

end

omit [Fintype ι] [Fintype κ] in
open Classical in
private lemma expand_eq (a : ℝ) (N : κ → ℕ) (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) :
    expand a N D B C = ((Rows.plain n ι).run N N).mat a (attach D B (C-1)) := by
  classical
  ext (i|i) (j|j) : 1 <;>
    simp [expand,Rows.mat,Rows.plain,Rows.many,Rows.run,Rows.join,Ticket.map,Ticket.basic,
      attach,diagVal,smul_smul,base]
  rw [add_comm]
  congr! 1
  by_cases e : i = j <;> simp [e]

private lemma slot_lip (L : Laws A a V) :
    LocallyLipschitzOn
      {t : Sq n ι × Rect n ι κ × Sq n κ | Herm A (attach t.1 t.2.1 t.2.2)}
      (fun t => V.slot a t.1 t.2.1 t.2.2) := by
  classical
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let N (k : ℕ) (_ : κ) := k
  have hn : ∀ j, Tendsto (fun k => N k j) u atTop :=
    fun _ => tendsto_id.mono_left (Ultrafilter.of_le _)
  let F := Flow.plain ι L u N hn
  rw [locallyLipschitzOn_iff_restrict]
  let S := {t : Sq n ι × Rect n ι κ × Sq n κ | Herm A (attach t.1 t.2.1 t.2.2)}
  let g : S → space A (ι ⊕ κ) := fun t => (Herm.shift t.property).vec
  have he : S.domRestrict (fun t => V.slot a t.1 t.2.1 t.2.2) =
      fun t => F.f (g t,1) := funext fun t => (slot_eq L u N hn t.property).symm
  rw [he]
  have hv := LipschitzWith.subtype_val S
  have hp := LipschitzWith.prod_snd.comp hv
  have h := attachLinear.toContinuousLinearMap.lipschitzWith.comp ((LipschitzWith.prod_fst.comp hv).prodMk
    ((LipschitzWith.prod_fst.comp hp).prodMk
      ((LipschitzWith.prod_snd.comp hp).sub (LipschitzWith.const 1))))
  have hg : LocallyLipschitz g := (h.subtype_mk _).locallyLipschitz
  exact F.lip.comp (hg.prodMk (LipschitzWith.const 1).locallyLipschitz)

public theorem Laws.spreading {n : ℕ} {A a} {V : Volume n} (L : Laws A a V) : Spreading A a V where
  lipschitz := fun h => slot_lip L h
  limit {ι κ} _ _ {S l D B C d b c N} h hd hb hc hN := by
    classical
    apply (tendsto_iff_ultrafilter ..).mpr
    intro u hu
    have hn := fun j => (hN j).mono_left hu
    have hm : Herm A (attach D B C) :=
      isClosed_herm.mem_of_tendsto ((tendsto_attach hd hb hc).mono_left hu) (h.filter_mono hu)
    rw [← slot_eq L u N hn hm]
    simp_rw [expand_eq]
    exact (Flow.plain ι L u N hn).converge (right_mem_Icc.mpr zero_le_one) (.one hn)
      hm.shift.vec ((h.filter_mono hu).mono fun _ h => h.shift)
      ((tendsto_attach hd hb (hc.sub_const 1)).mono_left hu)

public theorem spreadTheorem : SpreadTheorem :=
  ⟨fun L => L.spreading⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
