module

public import OAI.NumberTheory.Langlands.DepthOp
public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.Ticks
public import OAI.NumberTheory.Langlands.StorageOp
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Duality of through environments

With central scalars, upward maps become downward maps in the
opposite category and we can oppose the whole rich running structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Depths

universe u
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [Abel C.op]

lemma Length.profile_iso' {D : Ac} [Abel D] [Depths D] (ℓ : Length D ℝ)
    {X Y : D} (e : IsoA X Y) (t : ℝ) : ℓ.profile X t = ℓ.profile Y t := by
  have h : ℓ.h X = ℓ.h Y := funext (ℓ.h_iso e)
  simp only [profile, h]

section
variable {X Y : C}

lemma profile_op_len (X : C) (t : ℝ) : (len C.op).profile X.op t = (len C).profile X t :=
  congrFun ((len C).profile_op X) t

lemma profile_op_obj (S : Sb X) (t : ℝ) :
    (len C.op).profile S.op.obj t = (len C).profile S.quot t :=
  ((len C.op).profile_iso' S.opObjIso t).symm.trans (profile_op_len ..)

lemma profile_op_quot (S : Sb X) (t : ℝ) :
    (len C.op).profile S.op.quot t = (len C).profile S.obj t :=
  ((len C.op).profile_iso' S.opQuotIso t).symm.trans (profile_op_len ..)

lemma profile_op_push (S : Sb Y) (f : Mor X Y) (t : ℝ) :
    (len C.op).profile (f.op.push S.op).obj t =
    (len C).profile (f ≫ₐ S.proj).range.obj t := by
  rw [← Sb.op_pull, profile_op_obj]
  simpa only [Mor.ker_seq, Sb.ker_proj] using (len C).profile_iso' (f ≫ₐ S.proj).quotKerIsoRange t

lemma profile_op_proj (S : Sb X) (f : Mor X Y) (t : ℝ) :
    (len C.op).profile (f.op ≫ₐ S.op.proj).range.obj t =
    (len C).profile (f.push S).obj t := by
  rw [← profile_op_quot (f.push S), Sb.op_push]
  simpa only [Mor.ker_seq, Sb.ker_proj] using ((len C.op).profile_iso' (f.op ≫ₐ S.op.proj).quotKerIsoRange t).symm

end

namespace Wires

variable (W : Wires N C)

def op : Wires N.op C.op where
  rank X := W.rank X.unop
  eval d := (W.eval d).op
  down h X := (W.up h X.unop).op
  down_refl d X := congrArg Mor.op (W.up_refl d X.unop)
  down_seq h k X := congrArg Mor.op (W.up_comp k h X.unop)
  down_nat h _ _ f := congrArg Mor.op (W.up_map f.unop h)
  down_epic h X := (Mor.epic_op _).mpr (W.up_monic h X.unop)
  down_ker h X := by
    rename_i d e
    change (W.up h X.unop).op.ker = D e (W.eval d X.unop).op
    rw [← Sb.op_range, W.up_range, ← tau_ker, Sb.op_ker]
    exact tau_range _ ((W.eval _ X.unop).op)
  len_eval d X := W.len_eval d _
  balanced := Length.balanced_of_tau _

variable {X Y : N} {U V : N.op}

def mop (f : W.Mat X Y) : W.op.Mat Y.op X.op :=
  W.op.mkMat (fun d => (W.coeff f d).op) fun ⦃_ _⦄ h => congrArg Mor.op (W.up_coeff f h)

def munop (f : W.op.Mat U V) : W.Mat V.unop U.unop :=
  W.mkMat (fun d => (W.op.coeff f d).unop) fun ⦃_ _⦄ h =>
    (W.up_iff h ..).mp (congrArg Mor.unop (W.op.coeff_down f h))

theorem mop_coeff (f : W.Mat X Y) (d : ℝ) :
    W.op.coeff (W.mop f) d = (W.coeff f d).op := rfl

theorem munop_coeff (f : W.op.Mat U V) (d : ℝ) :
    W.coeff (W.munop f) d = (W.op.coeff f d).unop := rfl

instance [W.Rich] : W.op.Rich where
  has_rank r hr := by
    obtain ⟨X,h⟩ := W.has_rank r hr
    exact ⟨X.op,h⟩
  cover A := by
    obtain ⟨d,h⟩ := W.exists_killed A.unop
    obtain ⟨X,f,hf⟩ := W.cocover_at h
    exact ⟨d,X.op,f.op,(Mor.epic_op f).mpr hf⟩
  mds_sub X Y d S := by
    change (i : ℕ) → Sb (W.eval (d i) X.unop).op at S
    obtain ⟨f,h⟩ := W.mds_quot Y.unop X.unop d fun i => (S i).unop
    refine ⟨W.mop f, ?_⟩
    intro i t
    change (len C.op).profile ((W.coeff f (d i)).op.push (S i)).obj t =
      min ((len C.op).profile (S i).obj t) _
    erw [← (S i).op_unop, profile_op_push, profile_op_obj]
    exact h i t
  mds_quot X Y d S := by
    change (i : ℕ) → Sb (W.eval (d i) Y.unop).op at S
    obtain ⟨f,h⟩ := W.mds_sub Y.unop X.unop d fun i => (S i).unop
    refine ⟨W.mop f, ?_⟩
    intro i t
    change (len C.op).profile ((W.coeff f (d i)).op ≫ₐ (S i).proj).range.obj t =
      min ((len C.op).profile (S i).quot t) _
    erw [← (S i).op_unop, profile_op_proj, profile_op_quot]
    exact h i t

variable [Tensor N] {S : Store} {W : Wires N C}

omit [Tensor N] in
private lemma via {f : ∀ d, Mor (W.op.eval d U) (W.op.eval d V)}
    (g : W.Mat V.unop U.unop) (h : ∀ d, f d = (W.coeff g d).op) :
    W.op.Compatible f := by
  rw [funext h]
  exact W.op.coeff_compatible (W.mop g)

def inOp (W : Wires N C) (f : Mor (W.wire.op U) (W.wire.op V)) : W.op.Mat U V :=
  W.mop f.unop

def outOp (W : Wires N C) (f : W.op.Mat U V) : Mor (W.wire.op U) (W.wire.op V) :=
  (W.munop f).op

omit [Tensor N] in
theorem outOp_seq {Z : N.op} (f : W.op.Mat U V) (g : W.op.Mat V Z) :
    W.outOp (f ≫ₐ g) = W.outOp f ≫ₐ W.outOp g := rfl

omit [Tensor N] in
lemma outOp_injective {f g : W.op.Mat U V} (h : W.outOp f = W.outOp g) : f = g :=
  congrArg (W.inOp (U := U) (V := V)) h

def inOpIso (e : IsoA (W.wire.op U) (W.wire.op V)) : IsoA (W.op.wire U) (W.op.wire V) :=
  ⟨W.inOp e.hom, W.inOp e.inv,
    congrArg (W.inOp (U := U) (V := U)) e.hom_inv,
    congrArg (W.inOp (U := V) (V := V)) e.inv_hom⟩

namespace Running

variable (R : W.Running S)

def opTicks : W.op.Ticks S where
  activeAt d := (R.activeAt d).op
  storedAt d := (R.storedAt d).op
  rank_unit := R.rank_unit
  rank_tensor _ _ := R.rank_tensor ..
  rk_wr {d X Y} f Z := by
    change (len C.op).rk ((R.activeAt d).wr f.unop Z.unop).op =
      (len C.op).rk f.unop.op * W.rank Z.unop
    rw [len_rk_op, len_rk_op]
    exact R.rk_wr ..
  wr_ok {X Y} f Z := by
    apply via (R.active.wr (W.munop f) Z.unop)
    intro d
    have h := congrArg Mor.op (R.coeff_wr (W.munop f) Z.unop d).symm
    exact h
  move_ok m _ _ f := by
    apply via (R.stored.move m (W.munop f))
    intro d
    have h := congrArg Mor.op (R.coeff_move m (W.munop f) d).symm
    exact h

theorem outOp_wr (f : W.op.Mat U V) (Z : N.op) :
    W.outOp (R.opTicks.active.wr f Z) = R.active.op.wr (W.outOp f) Z := by
  suffices W.munop (R.opTicks.active.wr f Z) = R.active.wr (W.munop f) Z.unop from
    congrArg Mor.op this
  apply W.coeff_ext
  intro d
  exact (R.coeff_wr (W.munop f) Z.unop d).symm

theorem outOp_wl (f : W.op.Mat U V) (Z : N.op) :
    W.outOp (R.opTicks.active.wl Z f) = R.active.op.wl Z (W.outOp f) := by
  unfold Active.wl
  rw [outOp_seq, outOp_seq, outOp_wr]
  rfl

theorem outOp_move (f : W.op.Mat U V) (m : S.Move) :
    W.outOp (R.opTicks.move m f) = R.stored.op.move m (W.outOp f) := by
  suffices W.munop (R.opTicks.move m f) = R.stored.move m (W.munop f) from
    congrArg Mor.op this
  apply W.coeff_ext
  intro d
  exact (R.coeff_move m (W.munop f) d).symm

theorem opTicks_inner : R.opTicks.Inner := by
  intro r hr m hm
  obtain ⟨u,h,g⟩ := R.stored.op.inner' hr hm
  refine ⟨inOpIso u, ?_, ?_⟩
  · intro j k a
    apply outOp_injective
    rw [outOp_move, outOp_move]
    exact h a
  · intro A B f
    apply outOp_injective
    rw [outOp_seq, outOp_seq, outOp_wr, outOp_wl, outOp_wl, outOp_wr, outOp_move]
    exact g (W.outOp f)

variable [DirectedStore S]

def op : W.op.Running S :=
  R.opTicks.mkRunning R.opTicks_inner

lemma supports_of_outOp {f : W.op.Mat U V} {r : S.Region}
    (h : R.stored.op.Supports r (W.outOp f)) : R.op.stored.Supports r f := by
  intro j k a
  apply outOp_injective
  change W.outOp (R.opTicks.move j f) = W.outOp (R.opTicks.move k f)
  rw [outOp_move, outOp_move]
  exact h a

lemma isHandle_of_outOp {f : W.op.Mat U U} {r : S.Region}
    (h : R.stored.op.IsHandle r (W.outOp f)) : R.op.stored.IsHandle r f where
  supports := R.supports_of_outOp h.supports
  invol := by apply outOp_injective; exact h.invol
  release {A B} g := by
    apply R.supports_of_outOp
    change R.stored.op.Supports _ (W.outOp
      (R.opTicks.active.wl A f ≫ₐ R.opTicks.active.wr g U ≫ₐ R.opTicks.active.wl B f))
    rw [outOp_seq, outOp_seq, outOp_wl, outOp_wl, outOp_wr]
    exact h.release (W.outOp g)

lemma op_handles (h : R.HasHandles) : R.op.HasHandles := by
  intro r hr
  obtain ⟨E,a,s,b⟩ := h r hr
  refine ⟨E.op,a,W.mop s,R.isHandle_of_outOp ?_⟩
  exact b.op

end Running
end Wires

namespace Cloud

variable (B : Cloud) [B.Central] [Abel B.C.op]

def op : Cloud where
  N := B.N.op
  C := B.C.op
  W := B.W.op
  S := B.S
  R := B.R.op
  handles := B.R.op_handles B.handles

instance : B.op.Central where
  toTau := inferInstanceAs (Tau B.C.op)
  tau_range' := tau_range (C := B.C.op)
  tau_ker' := tau_ker (C := B.C.op)
  wr' d s X Y := by
    change B.N.op at X Y
    have h := congrArg Mor.op (Central.wr' d s X.unop Y.unop)
    exact h
  move' d s m X := by
    change B.N.op at X
    have h := congrArg Mor.op (Central.move' d s (show B.S.Move from m) X.unop)
    exact h

end Cloud
end OAI.NumberTheory.Langlands
