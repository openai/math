module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence
import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance

/-!
# Calibration on twins

Transporting steadiness to macroscopic twins (`TwinTest`). Assuming a base family of
privileged states across all strands as in `Pass`. The final EllipticTest predicate specializes
both to independent halves and to a designated base family.

We show in particular that `TwinTest` is preserved by a simultaneous paint action
on the two halves, because the corresponding gates commute with the vertical gates
(the two rotors operate on different indices). It is also preserved and reflected
by pairing independent twins slotwise (the `braid` operation) in a finite-distance
component.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return Strand
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ} {α β : Type} [Finite α] [Finite β]

variable (B n α) in
abbrev loom : Strand B where
  X i := ComplexDigits (n i) (α ⊕ α)
  alphabet _ := inferInstance
  rot i := rotorAct (n i) α

variable [StateSpace.Facts]

local notation "Lα" => loom B n α
local notation "Lβ" => loom B n β

def TwinTest (P : BaseFam B) (x : Register B n (α ⊕ α)) : Prop :=
  Steady (S := Lα) P x.rep

variable {P : BaseFam B} {x x' : Register B n (α ⊕ α)} {y : Register B n (β ⊕ β)}

namespace TwinTest

lemma steady (hx : TwinTest P x) : Steady (S := Lα) P x.rep := hx

lemma congr (hx : TwinTest P x) (hd : x.sq x' = 0) : TwinTest P x' :=
  hx.steady.congr hd

lemma via {a : (loom B n α).At} (ha : a.Represents x) :
    TwinTest P x ↔ Steady P a :=
  ⟨fun hx => hx.steady.congr (by rw [x.represents.sq_eq ha, sq_self]),
   fun h => h.congr (by rw [ha.sq_eq x.represents, sq_self])⟩

lemma geo (hx : TwinTest P x) (hx' : TwinTest P x') (h : Grounded P) (t : I) :
    TwinTest P (LimitState.geo x x' t) :=
  (via (x.represents.geo x'.represents t)).mpr (hx.steady.chord hx'.steady h t)

lemma lim {u : ℕ → Register B n (α ⊕ α)} (hu : ∀ k, TwinTest P (u k)) (h : SqLim u x) :
    TwinTest P x := by
  refine Steady.of_approx_sq fun r hr => ?_
  obtain ⟨k, hk⟩ := (h r hr).exists
  exact ⟨_, (hu k).steady, hk⟩

omit [StateSpace.Facts] in
private abbrev zipper (B : ScaledFamily ι) (n : ι → ℕ) (α β : Type) [Finite α] [Finite β] :
    Zip ((loom B n α).prod (loom B n β)) (loom B n (α ⊕ β)) where
  perm i := (Twin.binary (n i) α β).toEquiv
  rotates _ g a := Twin.binary_rotor g a.1 a.2

private lemma via_braid (h : Grounded P) :
    TwinTest P (Return.braid x y) ↔
      Steady P (mate (S := Lα) (T := Lβ) x.rep y.rep) := by
  let z := zipper B n α β
  let a := mate (S := Lα) (T := Lβ) x.rep y.rep
  have ha : (z.send a).Represents (Return.braid x y) := by
    rw [braid_rel]
    exact (x.represents.pack y.represents).run (fun _ => Twin.binary ..)
  rw [via ha]
  have e : Alike a (z.send a) := ⟨z, rfl⟩
  exact ⟨fun hh => hh.alike h e.symm, fun hh => hh.alike h e⟩

lemma braid (hx : TwinTest P x) (hy : TwinTest P y) (h : Grounded P) :
    TwinTest P (Return.braid x y) :=
  (via_braid h).mpr (hx.steady.prod hy.steady h)

lemma fst (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : y.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P x :=
  ((via_braid h).mp hb).fst h ((y.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

lemma snd (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : x.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P y :=
  ((via_braid h).mp hb).snd h ((x.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

/-! ## Horizontal painting -/

private abbrev gate (m : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) ≃+ ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) :=
  (ComplexDigits.binary ..).trans
    (((rotorAdd _ _ g).prodCongr (rotorAdd _ _ g)).trans (ComplexDigits.binary ..).symm)

private abbrev double (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :
    Tow (loom B n (α ⊕ α)) GaussianGL where
  gate i g := (gate (n i) α g).toEquiv
  comm _ g h := Equiv.ext fun u => (Twin.rotor_both h g u).symm

lemma paint (hx : TwinTest P (pair x x')) (p : RotationTree ι GaussianGL) :
    TwinTest P (pair (Return.paint p x) (Return.paint p x')) := by
  suffices TwinTest P (p.applyObj (fun i => gate (n i) α) (pair x x')) by
    unfold pair Return.paint
    rw [← RotationTree.applyObj_pack,
      ← p.applyObj_relabel _ (fun i => gate (n i) α) (fun _ => (ComplexDigits.binary ..).symm)]
    · exact this
    · intro i g a
      simp only [gate, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact (via (p.represents_apply _ (pair x x').represents)).mpr
    (hx.steady.tow (double ..) p)

end TwinTest
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
