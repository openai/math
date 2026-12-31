module

public import OAI.NumberTheory.Langlands.ThroughCenter
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rational linearity of cloud components

For example, rational linearity on any tensor category equipped with a tensor
functor into the passive wires is enough to deduce rational linearity of:
- the passive wires;
- the cloud's category C;
- its integral matrices;
- the new passive wires on passing to the center.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section

variable {K : Ac} {C : Ac}

private lemma ns (F : AF K C) (X : K) (n : ℕ) :
    F.map (n • aid X) = n • aid (F X) :=
  (show F.map (n • aid X) = n • F.map (aid X) from map_nsmul (F.mapHom _ _) _ _).trans
    (by rw [F.map_aid])

private lemma ns_nat {X Y : C} (f : Mor X Y) (n : ℕ) :
    (n • aid X) ≫ₐ f = f ≫ₐ (n • aid Y) := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, Mor.add_seq, Mor.seq_add, ih]

private lemma ns_obj (F : AF K C) [QLinear K] (X : K) (n : ℕ) (hn : 0 < n) :
    (n • aid (F X)).IsIso := by
  rw [← ns]
  exact F.map_isIso (QLinear.isIso_nsmul_aid _ n hn)

theorem TFun.qLinear_codomain [Tensor K] [Tensor C] [QLinear K] (T : TFun K C) :
    QLinear C := by
  refine ⟨fun X n hn => ?_⟩
  let F := T.toAF.seq (tRight X)
  let e : IsoA (F (tUnit K)) X :=
    ((tRight X).iso T.unit.symm).trans (tLUnit X)
  have h := e.inv_isIso.seq ((ns_obj F (tUnit K) n hn).seq e.hom_isIso)
  rwa [ns_nat, IsoA.inv_hom_seq] at h

end

theorem Cloud.qLinear (A : Cloud) [QLinear A.N] : QLinear A.C := by
  refine ⟨fun X n hn => ?_⟩
  obtain ⟨d,Y,f,hf⟩ := Wires.Rich.cover (W := A.W) X
  have h := (ns_obj (A.W.eval d) Y n hn).epic.seq hf
  rw [ns_nat] at h
  rw [(len_faithful _).isIso_iff, and_self,
    ← (len_faithful _).epic_iff]
  exact h.of_seq

theorem Wires.qLinear_int {N C : Ac} [Abel C] [Measured C] [Depths C] [QLinear C]
    (W : Wires N C) : QLinear W.int := by
  refine ⟨fun X n hn => ?_⟩
  apply W.isIso_of_coeff _ zero_lt_one
  change ((W.win 1).map (n • aid X)).IsIso
  rw [ns]
  exact QLinear.isIso_nsmul_aid _ n hn

theorem Stored.center_isIso {N : Ac} {C : Ac} [Tensor N] {S : Store}
    {F : AF N C} {a : Active F} (d : Stored S a)
    {X Y : d.center} (f : Mor X Y) (h : (d.out.map f).IsIso) : f.IsIso := by
  let e : IsoA (F (d.orig X)) (F (d.orig Y)) := h.iso
  have he : d.Supports ⊥ e.hom := d.supports_coeArrow f
  exact ⟨d.centerMk e.inv he.inv, d.center_ext e.hom_inv, d.center_ext e.inv_hom⟩

theorem Cloud.qLinear_center (A : Cloud) [QLinear A.C] : QLinear A.center.N := by
  change QLinear A.R.stored.center
  refine ⟨fun X n hn => ?_⟩
  apply A.R.stored.center_isIso
  rw [ns]
  have := A.W.qLinear_int
  exact QLinear.isIso_nsmul_aid _ n hn

end OAI.NumberTheory.Langlands
