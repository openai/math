module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint

/-!
# Path coherence under cutting down to a submask

The point is that the sessions
for the old and cut kernels are identical on the submask.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]
    {M : Type} [GeneralizedBooleanAlgebra M] {ω Ω : M}

namespace Imprint

variable {I J : Type} {X : I → R} {Y : J → R}
    (k : Imprint X Y M)

abbrev cut (Ω : M) : Imprint X Y M where
  ker i j a := k.ker i j (Ω ⊓ a)
  mass i j a := k.mass i j (Ω ⊓ a)

omit [Measured R] in
lemma cut_mask (le : ω ≤ Ω) (i j) (p : Finpartition ω) :
    (k.cut Ω).mask i j p = k.mask i j p := by
  unfold mask
  congr 1
  funext a
  simp only [inf_eq_right.mpr ((p.le a.prop).trans le)]

lemma cut_error (le : ω ≤ Ω) (p : Finpartition ω) :
    (k.cut Ω).error p = k.error p := by
  simp only [error, inf_eq_right.mpr le]
  congr 1; funext i
  congr 1; funext j
  congr 1
  exact Finset.sum_congr rfl fun a ha => by rw [inf_eq_right.mpr ((p.le ha).trans le)]

lemma cut_fine (le : ω ≤ Ω) (π : ℕ → Finpartition ω) :
    (k.cut Ω).Fine π ↔ k.Fine π := by
  simp only [Fine, cut_error _ le]

end Imprint

variable {b c : Base R} {s t : Format} {x : Station b s} {y : Station c t}
    {k : Imprint x.wire y.wire M} {bank : Bank R}

lemma Imprint.cut_session (le : ω ≤ Ω) (π : ℕ → Finpartition ω) :
    (k.cut Ω).session x y bank π = k.session x y bank π := by
  simp only [session, pad, k.cut_error le, k.cut_mask le]

theorem Reading.eq_cut {χ ψ} {r r' : ℝ}
    (h : Reading x y k bank ω χ ψ r)
    (le : ω ≤ Ω) (qx : Quoted x bank χ) (qy : Quoted y bank ψ)
    (h' : Reading x y (k.cut Ω) bank ω χ ψ r') : r = r' := by
  obtain ⟨π,p⟩ := h.nonempty
  rw [← h.pair p qx qy, ← h'.pair ((k.cut_fine le π).mpr p) qx qy, Imprint.cut_session le]

theorem ColorReading.eq_cut {χ ψ} {r r' : ℂ}
    (h : ColorReading x y k bank ω χ ψ r)
    (le : ω ≤ Ω) (qx : CQuoted x bank χ) (qy : CQuoted y bank ψ)
    (h' : ColorReading x y (k.cut Ω) bank ω χ ψ r') : r = r' := by
  obtain ⟨_,_,_,_,a,b,c,d,rfl⟩ := h
  obtain ⟨_,_,_,_,a',b',c',d',rfl⟩ := h'
  rw [a.eq_cut le qx.1 qy.1 a', b.eq_cut le qx.2 qy.2 b', c.eq_cut le qx.1 qy.2 c',
    d.eq_cut le qx.2 qy.1 d']

end OAI.NumberTheory.Langlands.LatticeModifications.Currency

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission Supply PIT Pair Pair.Illum DG Exchange.Borealis

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

variable {x y X Y}

theorem Single.Footprint.cut
    {gx gy} {d : Deal x.hall y.hall Z} {D : Deal X.hall Y.hall Z}
    (h : Single.Footprint x y X Y gx gy d D) (Ω : Z) :
    Single.Footprint x y X Y gx gy (d.cut Ω) (D.cut Ω) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨p,q, fun hp hq => ?_⟩
  obtain ⟨mass,ker⟩ := h hp hq
  exact ⟨funext fun w => congrFun mass (Ω ⊓ w), fun w => ker (Ω ⊓ w)⟩

namespace Currency

variable {d : Deal y.hall x.hall Z}

theorem Pose.Paired.cut_batch
    {p : Pose (.id _) x.venue.batch} {q : Pose (.id _) y.venue.batch}
    {k : Imprint p.wire q.wire Z} (h : p.Paired q k d.swap.batch) (Ω : Z) :
    p.Paired q (k.cut Ω) (d.cut Ω).swap.batch := by
  rw [Deal.cut_swap, Deal.cut_batch]
  exact ⟨fun i j w => h.test i j (Ω ⊓ w),
    fun i j => funext fun w => congrFun (h.mass i j) (Ω ⊓ w)⟩

theorem Payment.cut {χ ψ} (pay : Payment x y d χ ψ) (Ω : Z) :
    Payment x y (d.cut Ω) χ ψ := by
  obtain ⟨_,_,_,gp,gq,h,r⟩ := pay
  exact ⟨_,_,_,gp,gq,h.cut_batch Ω,r⟩

theorem Path.of_cut {ω Ω : Z} {b b'}
    (hb : Path x y (d.cut Ω) ω b) (le : ω ≤ Ω)
    (old : Path x y d ω b') : Path x y d ω b where
  pose gp gq h pp pq _ _ qx qy := by
    have r := old.pose gp gq h pp pq qx qy
    rwa [← r.eq_cut le qx qy (hb.pose gp gq (h.cut_batch Ω) pp pq qx qy)]
  booth hg hh _ _ qx qy := by
    have r := old.booth hg hh qx qy
    have c := hb.booth hg hh qx qy
    rw [Deal.cut_swap, Deal.cut_batch] at c
    rwa [← r.eq_cut le qx qy c]

end Currency
end OAI.NumberTheory.Langlands.LatticeModifications
