module

public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Readout.Defs
import OAI.NumberTheory.Transcendence.Exponential.Instructions.Stitch

/-!
# Column obstruction

A column instance gives two arithmetic gates. Applying the readout obstruction
completes this part of the exponential argument.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe Braid Readout MatrixApprox

set_option synthInstance.maxSize 512

namespace Model
variable {B : Board} (M : Model B)

abbrev Raw := Matrix M.State M.State qbar
abbrev Gate := Matrix M.Mark M.Mark ℂ

theorem rank_le :
    cap B * M.rank ≤ (B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State := by
  rw [rank, ← mul_div_assoc, Nat.card_eq_fintype_card, zpow_neg,
      zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ rate_pos (pow_pos bs_pos _),
      mul_comm (cap B), mul_assoc, cap, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bs_one (by decide)) (Nat.cast_nonneg _)

theorem refCost_le :
    M.refCost (cap B) - prec M.D ≤ -(M.D ^ (0.9 : ℝ)) := by
  rw [refCost, share, ← div_div, mul_div_cancel₀ _ cap_pos.ne']
  linarith [M.h.prec_lower, M.h.fee_one]

theorem macroCost_le :
    M.macroCost (cap B) ≤ (B.s : ℝ)^100 * M.D :=
  sub_le_self _ (zero_le_one.trans M.h.fee_one) |>.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bs_one (by decide)) M.h.Dpos.le)

/-! ### The reference labeling -/

def glue (a : B.Ia → ZMod B.n) (b : B.Ib → ZMod B.n) : Register B
  | none, c, i => a (c,i)
  | some j, c, i => b ⟨j,c,i⟩

theorem glue_vals (r : Register B) : glue (valsA r) (valsB r) = r := by
  funext i
  cases i <;> rfl

def group {t : ℕ} (e : B.Slot → B.Sig ≃ Register B × Fin t) :
    M.Mark ≃ Slots B (M.C.Aux × M.C.Spine × M.J × Fin t) where
  toFun
    | ((s,a,z),j) =>
      let r := e j.2 s
      (valsA r.1, valsB r.1, a, z, j, r.2)
  invFun
    | (x,y,a,z,j,u) => (((e j.2).symm (glue x y, u), a, z), j)
  left_inv := by
    rintro ⟨⟨s,a,z⟩, j⟩
    simp [glue_vals]
  right_inv := by
    rintro ⟨x,y,a,z,j,u⟩
    simp
    exact ⟨rfl,rfl⟩

def rename {T : Type} [Fintype T] (e : M.Mark ≃ T) (G : M.C.Basis) (n : ℕ) :
    Coord T M.State ℂ := (Coord.perm ℂ e).comp (M.gauge G n)

def refNear (n : ℕ) (A : M.Raw) (f : Register B → ℂ) : Prop :=
  Near (cap B * M.rank) (M.refCost (cap B) - prec M.D)
    (M.transform refEmb M.basis 0 n A) (M.diag f)

theorem ref_rename {T : Type} [Fintype T] [DecidableEq T] (e : M.Mark ≃ T)
    {n : ℕ} {A : M.Raw} {f : Register B → ℂ} (h : M.refNear n A f)
    {d : T → ℂ} (hd : ∀ m, f (M.visible m) = d (e m)) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State) (-(M.D ^ (0.9 : ℝ)))
      ((M.rename e M.basis n).change (M.rename e M.basis 0) (A.map refEmb))
      (Matrix.diagonal d) := by
  have he : Matrix.reindex e e (M.diag f) = Matrix.diagonal d := by
    ext
    simp [diag, Matrix.diagonal_apply, hd]
  rw [← he, rename, rename, Coord.comp_change, Coord.perm_change]
  exact (Near.reindex h e e).mono M.rank_le M.refCost_le

theorem reference {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ x, M.refNear 0 (A x) (M.phaseA x))
    (hc : ∀ y, M.refNear B.ib (C y) (M.phaseB y)) :
    Reference B (rootPhase M.κ) M.D
      (fun x => (A x).map refEmb) (fun y => (C y).map refEmb) := by
  obtain ⟨t, _, he⟩ := M.uniform
  choose e he using he
  have hr (m : M.Mark) : M.visible m = (e m.2.2 m.1.1).1 :=
    funext fun i => (he _ _ i).symm
  let g := M.rename (M.group e) M.basis
  refine ⟨_, inferInstance, inferInstance, g 0, g 0, g B.ib,
    fun x => M.ref_rename _ (ha x) ?_, fun y => M.ref_rename _ (hc y) ?_⟩
  all_goals intro m; rw [hr]; rfl

/-! ### Save transfer -/

def saving (s : M.Save) {X : Type} (mode : Mode) (n : ℕ)
    (A : X → M.Raw) : Prop :=
  (∀ x, MatSmall (M.macroCost (cap B)) (M.transform s.emb s.basis 0 n (A x))) ∧
  ∃ clean : X → M.Gate,
    M.Ports s.pad mode (cap B * bandwidth B) clean ∧
    ∀ x, Near (cap B * M.rank) (M.macroCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n (A x)) (clean x)

theorem untransform_small (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw}
    (h : MatSmall (M.macroCost (cap B)) (M.transform s.emb s.basis 0 n A)) :
    MatSmall ((B.s : ℝ)^200 * M.D) (A.map s.emb) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  refine h'.mono ?_
  unfold macroCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.cap_extra M.h.Dpos.le]

def renamed (s : M.Save) := M.rename M.shuffle s.basis

theorem untransform_near (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw} {C : M.Gate}
    (h : Near (cap B * M.rank) (M.macroCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n A) C) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State)
      (-((B.s : ℝ)^2000000 * M.D))
      (A.map s.emb)
      ((M.renamed s n).inv * M.relabel C * (M.renamed s 0).mat) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  have eq : (M.gauge s.basis n).symm.change (M.gauge s.basis 0).symm C =
      (M.renamed s n).symm.change (M.renamed s 0).symm (M.relabel C) := by
    rw [← Coord.change_eq_iff]
    unfold renamed rename
    rw [Coord.comp_change, Coord.change_symm_change, Coord.perm_change]
    rfl
  rw [eq] at h'
  refine h'.mono M.rank_le ?_
  unfold macroCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.margin M.h.Dpos.le]

theorem save (s : M.Save) (hs : B.Masked s.pad)
    {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : M.saving s .front 0 A)
    (hc : M.saving s .back B.ib C) :
    Readout.Save B M.D
      (fun x => (A x).map s.emb) (fun y => (C y).map s.emb) := by
  obtain ⟨mask, hv, hf, hb⟩ := hs
  obtain ⟨ha, a, pa, ra⟩ := ha
  obtain ⟨hc, c, pc, rc⟩ := hc
  have hz := Nat.zero_le B.ib
  refine ⟨fun x => M.untransform_small s hz (ha x),
    fun y => M.untransform_small s le_rfl (hc y),
    B.Sig, M.Aux, M.Spine, B.Slot, inferInstance, inferInstance, inferInstance,
    Prod.fst, mask, M.h.logCard_sig, ?_, hv,
    fun x => M.relabel (a x), fun y => M.relabel (c y),
    M.renamed s 0, M.renamed s 0, M.renamed s B.ib, ?_, ?_,
    fun x => M.untransform_near s hz (ra x),
    fun y => M.untransform_near s le_rfl (rc y)⟩
  · rw [logCard_prod]
    exact (add_le_add le_rfl M.valid.aux_size).trans M.h.memory_last
  · simp only [Ports] at pa
    exact (pa.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => hf _ _ _ h)
  · simp only [Ports] at pc
    exact (pc.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => funext fun i => funext fun k => hb i k _ _ h)

theorem save_often {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ s, M.saving s .front 0 A) (hc : ∀ s, M.saving s .back B.ib C) :
    Arith.Often (1 / B.s) (fun σ => Readout.Save B M.D
      (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ)))) := by
  refine M.valid.saving.mono le_rfl ?_
  rintro σ ⟨hfix, hraw, pad, G, hp, hg, hcol⟩
  let s : M.Save :=
    ⟨refEmb.comp σ.toRingEquiv.toRingHom, G, pad,
      congrArg (fun z : qbar => (z : ℂ)) hfix, hg, hraw, hcol⟩
  exact M.save s hp (ha s) (hc s)

theorem size : logCard M.State ≤ M.D ^ (0.0001 : ℝ) := by
  rw [logCard, Nat.card_eq_fintype_card, ← fee]
  linarith [M.log_state]

end Model

open Filter Model

public theorem NoColumn.assemblyStep (stop : Readout.NoApprox) : NoColumn := by
  unfold Readout.NoApprox at stop
  unfold NoColumn
  filter_upwards [stop, eventually_ge_atTop 10000] with s hs hsize
  rintro B rfl hB β w
  have large : Large B := ⟨hB, by exact_mod_cast hsize⟩
  have hu := eventually_all.mpr (fun κ : (ZMod B.n)ˣ =>
    hs B rfl hB _ (rootPhase_inj κ) (rootPhase_norm κ))
  filter_upwards [hu, large.ready β w] with D hd hr
  intro C hv
  obtain ⟨P,hp⟩ := hr
  obtain ⟨pad,κ,G,h1,h2,h3⟩ := hv.reference
  let M : Model B := ⟨β,w,D,P,hp,C,hv,pad,κ,G,h1,h2,h3⟩
  obtain ⟨_,a,ha,ra,sa⟩ := M.runA
  obtain ⟨_,b,hb,rb,sb⟩ := M.runB
  have : NeZero P := M.nz_P
  exact hd M.κ M.State M.size a b
    (ha.mono M.macroCost_le).affineHeight_le
    (hb.mono M.macroCost_le).affineHeight_le
    (M.reference ra rb)
    (M.save_often sa sb)

end OAI.NumberTheory.Transcendence.Exponential.Instructions
