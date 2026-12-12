module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactGlow
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactThrough
public import OAI.NumberTheory.Transcendence.Curves.Cover.IsChange

/-!
# Pulling the Lamp
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site LaurentSeries L.Base

variable {B : L.Base} {A : Cover B.line}

variable {C : L.Base} {D : Cover C.line} {k : ℕ}

open TensorProduct EtSite

namespace Power

variable (h : Power B C k)


structure Change (D : Cover C.line) (A : Cover B.line) where
  i : D →+* A
  change_ring : IsChange h.algebra i

namespace Change

variable {h} (u : h.Change D A)

def restrict (x : (EtSite (Sp B.line.R)).pt) :
    Sol (OverPoint.rv x) A ≃ Sol (OverPoint.rv (h.forward x)) D :=
  (u.change_ring.sol _).trans (solCast (OverPoint.rv_push x h.algebra).symm)

lemma tr_res {x y : (EtSite (Sp B.line.R)).pt} (p : EtPath x y) (a : Sol (OverPoint.rv x) A) :
    (h.forward.sendPath p).trSol (u.restrict x a) = u.restrict y (p.trSol a) :=
  p.trSol_res a ⟨u.i,u.change_ring.commutes⟩

section
attribute [local implicit_reducible] canonical
variable [EtaleAnFacts]

def back : AnchorFiber B A ≃ AnchorFiber C D :=
  (u.restrict (point B)).trans (h.canonical.toAnchor.trSol).symm

lemma base (a : AnchorFiber B A) :
    h.canonical.toAnchor.trSol (u.back a) = u.restrict (point B) a :=
  Equiv.apply_symm_apply ..

lemma arrow {x : (EtSite (Sp B.line.R)).pt} (p : EtPath (point B) x) (a : AnchorFiber B A) :
    (h.follow p).trSol (u.back a) = u.restrict x (p.trSol a) := by
  unfold follow viaPath
  rw [FPath.trSol_trans, Equiv.trans_apply, u.base,u.tr_res]

lemma loop (g : Γ B) (a : AnchorFiber B A) :
    (h.loopMap g).trSol (u.back a) = u.back (g.trSol a) := by
  change ((h.follow g).trans h.canonical.toAnchor.symm).trSol _ = _
  rw [FPath.trSol_trans,Equiv.trans_apply,u.arrow,FPath.trSol_symm]
  rfl

lemma reads (a : AnchorFiber B A) (v : D) (r : Route B) :
    readsAt (u.back a) v (h.route r) = readsAt a (u.i v) r := by
  change (walk C (h.path r.path)).trSol _ v = _
  rw [← h.follow_walk,FPath.trSol_trans,Equiv.trans_apply,u.arrow,EtEmbedding.path_trSol]
  rfl

end
end Change

lemma exists_change (D : Cover C.line) : ∃ A, Nonempty (h.Change D A) := by
  let := h.algebra.toAlgebra
  exact ⟨Cover.ofRing _ (B.line.R ⊗[C.line.R] D), ⟨⟨_,IsChange.tensor ..⟩⟩⟩

abbrev exponent : ℕ+ := ⟨k,h.pos⟩

lemma calib {s : ℚ⸨X⸩} {f : Route C → ℂ} (a : Calibrates s f) :
    Calibrates (LaurentSeries.expand h.exponent s) (f ∘ h.route) := by
  obtain ⟨d,hd,c⟩ := a
  refine ⟨_,hd,fun r m p => ?_⟩
  rw [mapHom_expand,hasSumAt_expand]
  refine c (h.route r) ?_ (h.path_local p)
  change ‖r.z ^ k‖ < d
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (p.target.le.trans B.cuspR_le) h.pos.ne').trans_lt m

lemma cusp_expand :
    (LaurentSeries.expand (R := ℚ) h.exponent).toRingHom.comp
      (algebraMap C.line.R ℚ⸨X⸩) =
    (algebraMap B.line.R ℚ⸨X⸩).comp h.algebra := by
  apply ext_R
  rw [RingHom.comp_apply,RingHom.comp_apply,Line.cusp_t, h.algebra_t,_root_.map_pow,
    Line.cusp_t]
  change LaurentSeries.expand _ _ = _
  rw [expand_single,HahnSeries.single_pow]
  simp [exponent]

namespace Change

variable {h} (u : h.Change D A)

include u

lemma point (s : CuspPoint C D) :
    ∃ t : CuspPoint B A, ∀ v, t (u.i v) = LaurentSeries.expand h.exponent (s v) := by
  let p := (LaurentSeries.expand h.exponent).toRingHom.comp s.toRingHom
  have e (x) : p (algebraMap C.line.R D x) =
      algebraMap B.line.R ℚ⸨X⸩ (h.algebra x) := by
    change LaurentSeries.expand _ (s _) = _
    rw [AlgHom.commutes]
    exact DFunLike.congr_fun h.cusp_expand x
  exact ⟨⟨u.change_ring.lift _ p e, u.change_ring.lift_algebraMap _ p e⟩,
    u.change_ring.lift_apply _ p e⟩

variable [EtaleAnFacts]

lemma brighter (a : AnchorFiber B A) {s} (b : Bright (u.back a) s) :
    ∃ t, Bright a t := by
  obtain ⟨t,hv⟩ := u.point s
  refine ⟨t, matches_iff.mpr (fun v => ?_), fun v => ?_⟩
  · induction v using u.change_ring.induction with
    | smul x v =>
      rw [Algebra.smul_def,_root_.map_mul,AlgHom.commutes,hv]
      refine ((Calibrates.scalar x).mul (h.calib (matches_iff.mp b.matches_seed v))).congr
        (fun r => ?_)
      rw [Pi.mul_apply, Function.comp_apply,u.reads]
      unfold readsAt
      rw [_root_.map_mul,Sol.commutes]
    | add x y xh yh =>
      rw [_root_.map_add]
      exact (xh.add yh).congr (fun r => (_root_.map_add _ _ _).symm)
  · induction v using u.change_ring.induction with
    | smul x v =>
      rw [Algebra.smul_def,_root_.map_mul,AlgHom.commutes,hv]
      exact (B.hasDenom x).mul ((b.denom v).expand _)
    | add x y xh yh =>
      rw [_root_.map_add]
      exact xh.add yh

end Change

lemma lamp [EtaleAnFacts] {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Γ C →* GL n ZHat} {v : n → ℤ} {m : ℕ} [NeZero m]
    (W : Lamp ρ v m) : Nonempty (Lamp (ρ.comp h.loopMap) v m) := by
  obtain ⟨A,⟨u⟩⟩ := h.exists_change W.M
  obtain ⟨a,e⟩ := u.back.surjective W.seed
  obtain ⟨t,b⟩ := u.brighter a (s := W.expand) (by rw [e]; exact ⟨W.sums,W.denom⟩)
  exact ⟨⟨A,fun p => W.put (u.back p),
      fun g p => by rw [← u.loop]; exact W.action _ _,
      t,b.denom,a,by rw [e,W.put_seed],b.matches_seed⟩⟩

end Power
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
