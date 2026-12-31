module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Chains
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# The plotted discrepancy is constant on isomorphic observers

If two X observers are isomorphic *as functors*, this isomorphism
automatically relates the contact kernels via the induced active gauge on
the wires: we use Y-indexed X offers. These kernel identifications persist
after moving the gauge to the Y pocket (both kernels are passive). This
transports X-indexed Y offers with unchanged target.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
open Pair Pocket
open scoped Ac

universe u

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E] {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A}

private theorem move_le (d : Stored T A) (ex : F.Exact) {X Y : S} {U : Sb X} {V : Sb Y}
    {f : Mor (F X) (F Y)} (h : F.sub U ≤ f.pull (F.sub V)) (m : T.Move) :
    F.sub U ≤ (d.move m f).pull (F.sub V) := by
  rw [ex.sub_eq_ker_proj V, ← Mor.ker_seq, AF.sub, Mor.range_le_ker_iff] at h ⊢
  simpa only [Stored.move_seq, Stored.move_passive, Stored.move_zero] using
    congrArg (d.move m) h

private theorem move_eq (d : Stored T A) (ex : F.Exact) {X Y : S} {U : Sb X} {V : Sb Y}
    {f : IsoA (F X) (F Y)} (h : F.sub U = f.hom.pull (F.sub V)) (m : T.Move) :
    F.sub U = (d.move m f.hom).pull (F.sub V) := by
  refine le_antisymm (move_le d ex h.le m) ?_
  have inv : F.sub V = f.inv.pull (F.sub U) := by
    rw [h, ← Mor.seq_pull, f.inv_hom, Mor.aid_pull]
  refine ((d.move m f.hom).pull_mono (move_le d ex inv.le m)).trans ?_
  rw [← Mor.seq_pull, ← d.move_seq, f.hom_inv, d.move_aid, Mor.aid_pull]

private theorem reverse (ex : F.Exact) {X X' Y : S} {δ : Mor (F X) (F X')}
    {U : Sb (Y ⊗ₒ X)} {V : Sb (Y ⊗ₒ X')}
    (h : F.sub ((tBraid X Y).hom.pull U) =
      (A.wr δ Y).pull (F.sub ((tBraid X' Y).hom.pull V))) :
    F.sub U = (A.wl Y δ).pull (F.sub V) := by
  rw [ex.sub_pull, ex.sub_pull, ← Mor.seq_pull, A.wr_braid, Mor.seq_pull] at h
  exact (F.iso _).hom_epic.pull_injective h

variable [Measured S] {M : Type} [GeneralizedBooleanAlgebra M] {bank : Bank S}

private theorem kernel {x y : Hall.{u} S} {D : Deal x y M} (hD : D.Good bank)
    {j : y.ix} {ω} {v : D.OfferAt j} (h : D.Offered ω v) (i) :
    ((x.atom i).output (v.arrow ω)).ker = x.real.sub (D.ker i j ω) := by
  have := hD.left_complete
  refine (h.assembly i).ker_eq ⟨?_, ?_⟩ le_rfl
  · simp [hD.bot]
  · intro a b
    rw [hD.sup, hD.left.scale.exact.sub_inf]

variable [Measured E] {r s : T.Region} {C B : TriCat.{0}} {I J : Type u}
  {x : Pair.Stage d r C I} {y : Pair.Stage d s B J} {p : Stage.Peels d r} {q : Stage.Peels d s}
  {D : Deal (y.hall q) (x.hall p) M} (br : T.Bank r) (bs : T.Bank s)
  (gen : Generates (F (tUnit S))) (hD : D.Good bank) {i k : I}
include br gen hD

private theorem gauge (θ : AI (x.view i) (x.view k)) :
    ∃ δ : IsoA (F (x.wire i)) (F (x.wire k)), ∀ j ω,
      D.mass j i ω = D.mass j k ω ∧
      F.sub (D.ker j i ω) = (A.wl (y.wire j) δ.hom).pull (F.sub (D.ker j k ω)) := by
  let δ := (x.first i).trans ((θ.app x.seed).trans (x.first k).symm)
  have hδ (a : S) :
      (x.run i a).hom ≫ₐ (θ.app _).hom = A.wr δ.hom a ≫ₐ (x.run k a).hom := by
    refine x.wire_formula x (θ.pre x.cast).hom δ.hom ?_ br gen a
    simp only [δ, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  refine ⟨δ, fun j ω => ?_⟩
  obtain ⟨v, hv⟩ := hD.swap_lifts j ω
  refine ⟨(hv.assembly i).attains.symm.trans (((len E).iso (θ.app _)).trans
    (hv.assembly k).attains), reverse hD.right.scale.exact ?_⟩
  let φ (i : I) := ((x.hall p).atom i).output (v.arrow ω)
  have nat : φ i ≫ₐ (θ.app _).hom = A.wr δ.hom (y.wire j) ≫ₐ φ k := by
    change ((x.run i _).hom ≫ₐ (x.view i).map _) ≫ₐ _ = _
    erw [Mor.seq_assoc, θ.natural, ← Mor.seq_assoc, hδ, Mor.seq_assoc]
    rfl
  have ker (i : I) : (φ i).ker = F.sub (D.swap.ker i j ω) := kernel hD.swap hv i
  change F.sub (D.swap.ker i j ω) = (A.wr δ.hom (y.wire j)).pull (F.sub (D.swap.ker k j ω))
  erw [← ker, ← ker, ← Mor.ker_seq, ← nat, Mor.ker_seq (φ i),
    (IsoA.hom_monic _).ker, Mor.pull_bot]

include bs

private theorem rotate (θ : AI (x.view i) (x.view k)) {Ω} {v : D.OfferAt k}
    (hv : D.Offered Ω v) : ∃ w : D.OfferAt i, D.Offered Ω w ∧ w.tgt = v.tgt := by
  obtain ⟨δ, keep⟩ := gauge br gen hD θ
  obtain ⟨m, hm⟩ := bs
  let ε := d.moveIso m δ
  let e := package ε ((d.supports_move ..).mono hm)
  refine ⟨⟨v.tgt, fun a => y.cast.map e.hom ≫ₐ v.arrow a⟩, ⟨hv.pos, fun j => ?_⟩, rfl⟩
  rw [show D.mass j i = D.mass j k from funext fun a => (keep j a).1]
  refine recast_assembly_of (hv.assembly j) (A.wlIso (y.wire j) ε) (IsoA.refl _)
    (fun a => ?_) (fun a => ?_)
  · have h := move_eq d hD.left.scale.exact (f := A.wlIso _ δ) (keep j a).2 m
    change _ = (d.move m (A.wl _ δ.hom)).pull _ at h
    rw [d.move_wl] at h
    exact h
  · rw [IsoA.refl_hom, Mor.seq_aid]
    have he : A.wl (y.wire j) ε.hom ≫ₐ (y.run j (x.wire k)).hom =
        (y.run j (x.wire i)).hom ≫ₐ (y.view j).map (y.cast.map e.hom) :=
      (y.read j).natural e.hom
    change (y.run j _).hom ≫ₐ (y.view j).map (_ ≫ₐ _) = _
    erw [AF.map_seq, ← Mor.seq_assoc, ← he, Mor.seq_assoc]
    rfl

public theorem peers {ψ : B → ℝ} {Ω : M} {f : (C → ℝ) →ₗ[ℝ] ℝ}
    {ζ : (x.hall p).ix → ℝ}
    (dsc : ∀ b, ∀ {v : D.batch.OfferAt b}, D.batch.Offered Ω v →
      ψ (B.unpack v.tgt) - f b.atom.euler = total ζ b)
    (θ : AI (x.view i) (x.view k)) : ζ i = ζ k := by
  have cost (i : I) {v : D.OfferAt i} (hv : D.Offered Ω v) :
      ζ i = ψ (B.unpack v.tgt) - f ((x.hall p).atom i).euler := by
    erw [← total_unit ζ]
    exact (dsc _ (hv.batch hD.left.scale.exact)).symm
  obtain ⟨v, hv⟩ := hD.lifts k Ω
  obtain ⟨w, hw, tgt⟩ := rotate br bs gen hD θ hv
  have bill : ((x.hall p).atom i).euler = ((x.hall p).atom k).euler :=
    funext fun _ => finsum_congr fun _ => congrArg (_ * ·) ((len E).iso (θ.app _))
  rw [cost _ hv, cost _ hw, tgt, bill]

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
