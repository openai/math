module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI

/-!
# Passivity through detection

Think of the masks for pairing (paper IV) between X wires and a Y wire.
Their kernels are explicit: subobjects of tensor products.
Now substitute for Y a gauged representative B: even if the gauge is active,
it transports the *realized* kernels to realized-wire subobjects.
Are these new subobjects explicit? And are they compatible with rotating
hidden spectator positions of the gauge (`Swivel`)?

This file gives a criterion using detection.

* It suffices to have the swivel property on a strategically chosen set
  of X views, namely if they detect preservation by spectator-seed
  automorphisms (`Venue.Detects`). Then explicitness and swivel hold
  on all views.
* Indeed, preservation through an active automorphism can be tested by
  moving it into the pocket, thus observing an automorphism of the spectator
  seed uniformly through all views. Use this on automorphisms comparing
  rotated gauge against original gauge. Thus we get preservation under these
  on all views, as we had it on the detecting ones by swivel. This also gives
  the explicit answer since invariant subobjects made this way descend.
* Local form: families of kernels; in particular, all mask kernels.
  Assumptions: bank of storage for the X pocket, exact realization,
  descent of invariant ranges (`Pair.Latch`, here just its formula).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A}
  {r : T.Region}
  {X Y B : S}

/-- Image of an explicit subobject lands in another one iff it does after
any storage move on the map: test via composition vanishing. -/
lemma moved_image_le (hF : F.Exact) (m : T.Move) (f : Mor (F X) (F Y)) (U : Sb X) (V : Sb Y) :
    (d.move m f).push (F.sub U) ≤ F.sub V ↔ f.push (F.sub U) ≤ F.sub V := by
  rw [hF.sub_eq_ker_proj V]
  rw [show F.sub U = (F.map U.incl).range from rfl]
  simp only [← Mor.range_seq, Mor.range_le_ker_iff]
  simpa only [Stored.move_seq, Stored.move_passive, Stored.move_zero] using
    ((d.move_injective m).eq_iff (a := (F.map U.incl ≫ₐ f) ≫ₐ F.map V.proj) (b := 0))

lemma moved_image_eq (hF : F.Exact) (m : T.Move) (e : IsoA (F X) (F Y)) (U : Sb X) (V : Sb Y) :
    (d.move m e.hom).push (F.sub U) = F.sub V ↔ e.hom.push (F.sub U) = F.sub V := by
  have aux (e : IsoA (F X) (F Y)) : e.hom.push (F.sub U) = F.sub V ↔
      e.hom.push (F.sub U) ≤ F.sub V ∧ e.inv.push (F.sub V) ≤ F.sub U := by
    rw [Mor.push_le_iff (f := e.inv), ← e.push_eq_pull, le_antisymm_iff]
  rw [← Stored.moveIso_hom, aux, aux, Stored.moveIso_hom, Stored.moveIso_inv,
    moved_image_le hF, moved_image_le hF]

omit [Abel S] in
private lemma swivel_iff {α : IsoA (F B) (F Y)} {L : Sb (F (X ⊗ₒ B))} {K : Sb (F (X ⊗ₒ Y))} :
    Swivel d (.refl _) α L K ↔ ∀ m, (A.wl X (d.move m α.inv)).push K = L := by
  constructor
  · intro h m
    simpa using (h.across 1 m).symm
  · intro h
    refine ⟨fun m n _ => ?_⟩
    simp only [IsoA.refl_hom, Stored.move_aid, Active.map, Active.wr_aid, Mor.aid_seq]
    rw [← h n, ← Mor.seq_push, ← Active.wl_seq, ← Stored.move_seq]
    simp

lemma pull_swivel (hF : F.Exact) {X' : S} {α : IsoA (F B) (F Y)} {L : Sb (X ⊗ₒ B)}
    {K : Sb (X ⊗ₒ Y)} (h : Swivel d (.refl _) α (F.sub L) (F.sub K)) (f : Mor X' X) :
    Swivel d (.refl _) α (F.sub ((f ⊗ₐ aid B).pull L)) (F.sub ((f ⊗ₐ aid Y).pull K)) := by
  rw [swivel_iff] at h ⊢
  intro m
  have commute (X : S) (K : Sb (F (X ⊗ₒ Y))) :
      (A.wl X (d.move m α.inv)).push K = (A.wl X (d.move m α.hom)).pull K :=
    (A.wlIso X (d.moveIso m α)).symm.push_eq_pull K
  rw [commute, hF.sub_pull, hF.sub_pull, ← Mor.seq_pull, A.wl_natural, Mor.seq_pull,
    ← commute, h]

omit [Abel S] in
private lemma invariant_iff {α : IsoA (F B) (F Y)} {K : Sb (F (X ⊗ₒ Y))} (m : T.Move) :
    (A.wl X (d.move m α.inv ≫ₐ α.hom)).push K = K ↔
      (A.wl X (d.move m α.inv)).push K = (A.wl X α.inv).push K := by
  constructor
  · intro h
    simpa [← Mor.seq_push, ← Active.wl_seq, Mor.seq_assoc] using
      congrArg (A.wl X α.inv).push h
  · intro h
    rw [Active.wl_seq, Mor.seq_push, h, ← Mor.seq_push, ← Active.wl_seq]
    simp

omit [Abel S] in
private lemma swivel_invariant {α : IsoA (F B) (F Y)} {L : Sb (F (X ⊗ₒ B))}
    {K : Sb (F (X ⊗ₒ Y))} (h : Swivel d (.refl _) α L K) (m : T.Move) :
    (A.wl X (d.move m α.inv ≫ₐ α.hom)).push K = K := by
  rw [swivel_iff] at h
  rw [invariant_iff, h]
  simpa using (h 1).symm

variable (latch : ∀ ⦃X Y : S⦄ (f : Mor (F X) (F Y)),
    (∀ m, (d.move m f).range = f.range) → ∃ U, F.sub U = f.range)

include latch in
private lemma swivel_of_invariant {α : IsoA (F B) (F Y)} {K : Sb (X ⊗ₒ Y)}
    (h : ∀ m, (A.wl X (d.move m α.inv ≫ₐ α.hom)).push (F.sub K) = F.sub K) :
    ∃ L, Swivel d (.refl _) α (F.sub L) (F.sub K) := by
  obtain ⟨L, hL⟩ := latch (F.map K.incl ≫ₐ A.wl X α.inv) (by
    intro m
    rw [Stored.move_seq, Stored.move_passive, Stored.move_wl, Mor.range_seq, Mor.range_seq]
    exact (invariant_iff m).mp (h m))
  refine ⟨L, swivel_iff.mpr fun m => ?_⟩
  rw [hL, Mor.range_seq]
  exact (invariant_iff m).mp (h m)

variable [Measured S] [Measured E]
    (x : Venue d r)

/-- Observation in wire coordinates, of an automorphism
of the seed with the indicated spectator. -/
abbrev Venue.observe (e : IsoA (x.hall.w Y) (x.hall.w Y)) (i : x.ix) :
    Mor (F (x.hall.wire i ⊗ₒ Y)) (F (x.hall.wire i ⊗ₒ Y)) :=
  (x.hall.atom i).output e.hom ≫ₐ ((x.hall.atom i).run Y).inv

set_option backward.isDefEq.lazyProjDelta false

/-- To test preservation on all observed kernels, any active automorphism
on a spectator can be moved into the pocket. There it acts by observing
a single morphism. -/
private lemma pocket_test (ex : F.Exact) (br : T.Bank r) (e : IsoA (F Y) (F Y)) :
    ∃ g : IsoA (x.hall.w Y) (x.hall.w Y), ∀ (i : x.ix) (U : Sb (x.hall.wire i ⊗ₒ Y)),
      ((x.observe g i).push (F.sub U) = F.sub U ↔
        (A.wl (x.hall.wire i) e.hom).push (F.sub U) = F.sub U) := by
  obtain ⟨m, hm⟩ := br
  let p := Pocket.package (d.moveIso m e) ((d.supports_move ..).mono hm)
  refine ⟨x.stage.cast.iso p, fun i U => ?_⟩
  have key :
      x.observe (x.stage.cast.iso p) i = d.move m (A.wl (x.hall.wire i) e.hom) := by
    rw [Stored.move_wl]
    change (((x.stage.run i Y).hom ≫ₐ (x.stage.cast.seq (x.stage.view i)).map p.hom) ≫ₐ
      (x.stage.run i Y).inv) = _
    erw [← (x.stage.read i).natural p.hom, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
    rfl
  rw [key]
  exact moved_image_eq ex m (A.wlIso (x.hall.wire i) e) U U

variable {M : Type} {ι : Type} (idx : ι → x.ix)

/-- Detection through a selected family of views: testing preservation
there under an automorphism suffices for preservation at all views. -/
def Venue.Detects (K : ∀ i, M → Sb (x.hall.wire i ⊗ₒ Y)) : Prop :=
  ∀ g : IsoA (x.hall.w Y) (x.hall.w Y),
    (∀ a μ, (x.observe g (idx a)).push (F.sub (K (idx a) μ)) = F.sub (K (idx a) μ)) →
    ∀ i μ, (x.observe g i).push (F.sub (K i μ)) = F.sub (K i μ)

variable {x idx}

include latch in
theorem passivity (ex : F.Exact) (br : T.Bank r)
    {K : ∀ i, M → Sb (x.hall.wire i ⊗ₒ Y)}
    (detects : x.Detects idx K)
    {α : IsoA (F B) (F Y)}
    (h : ∀ a μ, ∃ L, Swivel d (.refl _) α L (F.sub (K (idx a) μ))) (i : x.ix) (μ : M) :
    ∃ L, Swivel d (.refl _) α (F.sub L) (F.sub (K i μ)) := by
  refine swivel_of_invariant latch fun m => ?_
  obtain ⟨g, he⟩ := pocket_test x ex br ((d.moveIso m α).symm.trans α)
  exact (he i _).mp (detects g
    (fun a ν => (he (idx a) _).mpr (swivel_invariant (h a ν).choose_spec m)) i μ)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
