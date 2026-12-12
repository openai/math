module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtSystem
public import OAI.NumberTheory.Transcendence.Arith.Local.SenStatement
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtCoeff
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtFrame
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCompleted

/-!
# Associated graded in the period system argument

After shrinking G to fix E, the weight-graded system gives a continuous
representation W over E. Its periods imply Cp-triviality at every embedding,
so by Sen it becomes unramified on shrinking G again.

Also we record strong triviality via an unramified frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local Deep

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}
  {G : OpenSubgroup (GQp p)} {n : Type} [Fintype n] [DecidableEq n]

structure IsBase (w : n → ℤ) (W : G →* Matrix n n (M.E h)) : Prop where
  fixed (g : G) (a : M.E h) : onC M g.val (M.incl h a) = M.incl h a
  block (g) : ShiftHomog w w 0 (W g)
  cont : Continuous W
  ur (g : G) : g.val ∈ inertia p → W g = 1

def WC (W : G →* Matrix n n (M.E h)) : G →* Matrix n n (M.C h) :=
  (M.incl h).mapMatrix.toMonoidHom.comp W

structure Over (w : n → ℤ) (W : G →* Matrix n n (M.E h))
    (T : G → Matrix n n (M.C h)) : Prop extends IsSystem w T where
  gr (g) : shiftPart w w 0 (T g) = WC W g

def Strong (T : G → Matrix n n (M.C h)) : Prop :=
  ∀ i : ZMod h, ∃ P : Matrix n n (BDPlus p), IsUnit P ∧ Good (BS p) (P.map (BD.inc p)) ∧
    ∀ g : G, (T g).map (ev M i) * P.map (onD g.val) = P

variable {w : n → ℤ} {W : G →* Matrix n n (M.E h)} {T : G → Matrix n n (M.C h)}

lemma Strong.trivial (hT : Strong T) (i : ZMod h) :
    Trivial (fun g : G => onD g.val) (fun g => (T g).map (ev M i)) := by
  obtain ⟨P,u,_,e⟩ := hT i
  exact ⟨P,u,e⟩

lemma Strong.stable (hT : Strong T) (i : ZMod h) : Stable (fun g => (T g).map (evB M i)) := by
  obtain ⟨P,_,v,e⟩ := hT i
  refine ⟨_,v, fun g => ?_⟩
  dsimp only
  rw [← m_inc_ev, show (P.map (BD.inc p)).map (onB g.val) =
      (P.map (onD g.val)).map (BD.inc p) from Matrix.ext fun _ _ => onB_inc ..,
    ← Matrix.map_mul, e]

namespace IsBase

lemma fixed_map (b : IsBase w W) (g : G) (P : Matrix n n (M.E h)) :
    (P.map (M.incl h)).map (onC M g.val) = P.map (M.incl h) :=
  Matrix.ext fun _ _ => b.fixed g _

lemma fixedWC (b : IsBase w W) (g k : G) :
    (WC W k).map (onC M g.val) = WC W k :=
  b.fixed_map g _

lemma blockC (b : IsBase w W) (g : G) : ShiftHomog w w 0 (WC W g) :=
  (b.block g).map (M.incl h)

variable [NeZero h]

lemma contC (b : IsBase w W) : Continuous (WC W) :=
  b.cont.matrix_map M.isometry_incl.continuous

lemma balC (b : IsBase w W) (g : G) : Balanced w w (WC W g) :=
  Balanced.of_homogeneous (b.blockC g) (fun _ _ => M.incl_homogeneous _)

omit [NeZero h] in
lemma strong (b : IsBase w W) : Strong (WC W) := by
  intro i
  let f := (algebraMap (unram p) (completedUnram p)).comp (M.emb i).toRingHom
  have cf : Continuous f :=
    (algebraMap_isometry _ _).continuous.comp (M.isometry_emb i).continuous
  have fixed (g : G) (a : M.E h) : g.val • f a = f a := by
    change _ • algebraMap (unram p) (completedUnram p) (M.emb i a) = _
    rw [← algebraMap_completed_smul, (M.fixed_incl_iff _ _).mp (b.fixed g a) i]
    rfl
  let R := f.mapMatrix.toMonoidHom.comp W
  have cr : Continuous R := b.cont.matrix_map cf
  have ur (g : G) (hg : g.val ∈ inertia p) : R g = 1 := by
    change (W g).map f = _
    rw [b.ur g hg, mm_one]
  obtain ⟨Y,u,e⟩ := unram_frame G R cr ur (fun _ g _ _ => fixed g _)
  let s := M.eval.comp M.ofCompleted
  have sf (a) : s (f a) = ev M i (M.incl h a) :=
    congrArg M.eval (M.ofCompleted_unram (M.emb i a))
  have sg (g : GQp p) (x) : onD g (s x) = s (g • x) :=
    (M.eval_act g (M.ofCompleted x)).symm.trans (congrArg M.eval (M.ofCompleted_act g x).symm)
  let t := M.toBD.comp M.ofCompleted
  have st (x) : t x ∈ BS p := by
    have le : BC p ≤ BS p := le_sup_left
    change M.toBD (M.ofCompleted x) ∈ BS p
    rw [M.toBD_ofCompleted]
    exact le (BC.ofCompleted p x).property
  refine ⟨_, mm_unit s u, Good.map t st u, fun g => ?_⟩
  rw [show (Y.map s).map (onD g.val) = (g.val • Y).map s from
      Matrix.ext fun _ _ => sg _ _,
    show (WC W g).map (ev M i) = (R g).map s from Matrix.ext fun _ _ => (sf _).symm,
    ← Matrix.map_mul, e]

end IsBase

variable [NeZero h]

lemma exists_ev (σ : M.E h →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ i : ZMod h, ∀ a, BDPlus.θ p (ev M i (M.incl h a)) = σ a := by
  let f (i : ZMod h) := (IsScalarTower.toAlgHom ℚ_[p] (unram p) ℂ_[p]).comp (M.emb i)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card, M.finrank_E, ZMod.card]
    refine ⟨?_,rfl⟩
    intro i j e
    exact M.emb_injective (DFunLike.ext _ _ fun a =>
      (algebraMap (unram p) ℂ_[p]).injective (DFunLike.congr_fun e a))
  obtain ⟨i,rfl⟩ := bij.2 σ
  exact ⟨i,fun a => M.θ_scalar (M.emb i a)⟩

lemma Over.cp (ht : Over w W T) (σ : M.E h →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ Y : Matrix n n ℂ_[p], IsUnit Y ∧ ∀ g : G, (W g).map σ * (g.val • Y) = Y := by
  obtain ⟨i,hi⟩ := exists_ev σ
  obtain ⟨P,u,e⟩ := (ht.tri i).graded (fun g => (ht.triangular g).map _)
  dsimp only at e
  refine ⟨_, mm_unit (BDPlus.θ p) u, fun g => ?_⟩
  have ep := e g
  rw [shiftPart_map, ht.gr] at ep
  rw [show (W g).map σ = ((WC W g).map (ev M i)).map (BDPlus.θ p) from
      Matrix.ext fun _ _ => (hi _).symm,
    show g.val • P.map (BDPlus.θ p) = (P.map (onD g.val)).map (BDPlus.θ p) from
      Matrix.ext fun _ _ => (BDPlus.θ_act g.val _).symm,
    ← Matrix.map_mul, ep]

lemma Over.block (ht : Over w W T) (g : G) : ShiftHomog w w 0 (W g) := by
  intro j k hjk
  apply M.isometry_incl.injective
  rw [map_zero]
  change WC W g j k = 0
  rw [← ht.gr, shiftPart_apply, ite_eq_right hjk]

lemma Over.contW (ht : Over w W T) : Continuous W := by
  have c : Continuous (WC W) :=
    (continuous_shiftPart.comp ht.cont).congr ht.gr
  exact continuous_matrix fun j k =>
    M.isometry_incl.isEmbedding.continuous_iff.mpr (c.matrix_elem j k)

lemma IsSystem.exists_over (ht : IsSystem w T)
    (fix : ∀ (g : G) (a : M.E h), onC M g.val (M.incl h a) = M.incl h a) :
    ∃ W, Over w W T := by
  choose x hx using fun g j k => M.incl_range _ ((ht.balanced g).homogeneous_part 0 j k)
  let Y (g) := Matrix.of (x g)
  have e g : shiftPart w w 0 (T g) = (Y g).map (M.incl h) :=
    (Matrix.ext (hx g)).symm
  have yone : Y 1 = 1 := by
    apply Matrix.map_injective M.isometry_incl.injective
    dsimp only
    rw [← e, ht.one, shiftPart_zero_one, mm_one]
  have ymul g k : Y (g*k) = Y g * Y k := by
    apply Matrix.map_injective M.isometry_incl.injective
    dsimp only
    rw [← e, ht.cocycle, (ht.triangular g).part_mul_zero ((ht.triangular k).map (onC M g.val)),
      shiftPart_map, e, e, Matrix.map_mul,
      show ((Y k).map (M.incl h)).map (onC M g.val) = (Y k).map (M.incl h) from
        Matrix.ext fun _ _ => fix g _]
  exact ⟨⟨⟨Y,yone⟩,ymul⟩, ht, e⟩

theorem IsSystem.prepared (sen : Sen.Theorem) (ht : IsSystem w T) :
    ∃ (K : OpenSubgroup (GQp p)) (k : K ≤ G) (W : K →* Matrix n n (M.E h)),
      IsBase w W ∧ Over w W (fun g => T (subInc k g)) := by
  obtain ⟨H,hH⟩ := M.exists_open_fix_incl h
  let J := G ⊓ H
  have fixed (g : J) (a : M.E h) : onC M g.val (M.incl h a) = M.incl h a :=
    hH (subInc (show J ≤ H from inf_le_right) g) a
  have j : J ≤ G := inf_le_left
  obtain ⟨V,hV⟩ := (ht.smaller j).exists_over fixed
  obtain ⟨K,k,hK⟩ := sen J V hV.contW hV.cp
  exact ⟨K,k.trans j,V.comp (subInc k),
    ⟨fun g => fixed (subInc k g),
     fun g => hV.block (subInc k g),
     hV.contW.comp (cont_subInc _),
     fun g => hK (subInc k g) g.property⟩,
    ht.smaller _, fun g => hV.gr (subInc k g)⟩

end OAI.NumberTheory.Transcendence.FF.Pmt
