module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe

import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Unique
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.Control

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG Filter

/-! # One-step disembarking from Canonical

Direct theorem for authenticating by statements. No specification
properties in the conclusion; just a literal recipe and equivalence.
-/

variable {ι : Type} (S : Test ι) (G : Graph) (M : Metal)
  {C : DGCat.{0}}

/-- No negative cohomology between generators; detection at high packets. -/
def Proc.Clear (t : Enh C (S.Rep M.C)) (g : G.Rep C.Obj) : Prop :=
  ∀ i j, C.NoNeg (g.obj i) (g.obj j) ∧
    ∀ f h : g.obj i ⟶ g.obj j,
      (∀ᶠ x in S.high,
        (S.atPacket M.C x).h.map (t.h.map f) = (S.atPacket M.C x).h.map (t.h.map h)) →
        f = h

/-- The seal request with this actual enhanced diagram and these tester prices. -/
abbrev Proc.request (Q : (ι → ℂ) → Price (S.Rep M.C).triCat)
    (a : Diag G.shape (S.Rep M.C)) : SealBase where
  K := G.shape
  T := S.Rep M.C
  eval := a
  I := (Probe.upper : Set (ι → ℂ))
  price z := Q z.1

variable {S G M} {D : DGCat.{0}}

private theorem proc_inverse (F : Enh C D) (h : IsIso (DMap.mk F)) :
    ∃ H : Enh D C, Nonempty (H.comp F ≅ C.eta) ∧ Nonempty (F.comp H ≅ D.eta) := by
  refine ⟨(inv (DMap.mk F)).rep, DMap.mk_eq.mp ?_, DMap.mk_eq.mp ?_⟩ <;>
    simp only [DMap.mk_comp, DMap.mk_rep, DMap.mk_eta, IsIso.hom_inv_id, IsIso.inv_hom_id]

/-- For casting such evidence as in `Canonical.proc`. -/
theorem proc_iso (F : Enh C D)
    (h : ∃ H : Enh D C, Nonempty (H.comp F ≅ C.eta) ∧ Nonempty (F.comp H ≅ D.eta)) :
    IsIso (DMap.mk F) := by
  obtain ⟨H,u,v⟩ := h
  exact ⟨DMap.mk H, DMap.mk_eq.mpr u, DMap.mk_eq.mpr v⟩

private theorem proc_equiv (F : Enh C D) (h : IsIso (DMap.mk F)) : F.h.IsEquivalence := by
  obtain ⟨H, ⟨u⟩, ⟨v⟩⟩ := proc_inverse F h
  exact .mk' H.h ((eqToIso (H.comp_h F).symm ≪≫ isoH u ≪≫ eqToIso C.eta_h).symm)
    (eqToIso (F.comp_h H).symm ≪≫ isoH v ≪≫ eqToIso D.eta_h)

private theorem proc_clear_rep [Stable C] {t : Enh C (S.Rep M.C)} {g k : G.Rep C.Obj}
    (h : Proc.Clear S G M t g) (w : k ≅ g) :
    Proc.Clear S G M t k := by
  intro i j
  let I := Graph.Rep.isoAt w i
  let J := Graph.Rep.isoAt w j
  refine ⟨(h i j).1.of_iso I.symm J.symm, ?_⟩
  intro f f' hf
  rw [← cancel_mono J.hom, ← cancel_epi I.inv]
  apply (h i j).2
  filter_upwards [hf] with x hx
  simp only [Functor.map_comp, hx]

private theorem proc_clear_t {t u : Enh C (S.Rep M.C)} {g : G.Rep C.Obj}
    (h : Proc.Clear S G M t g) (e : t ≅ u) :
    Proc.Clear S G M u g := by
  intro i j
  refine ⟨(h i j).1, fun f f' hf => (h i j).2 f f' ?_⟩
  filter_upwards [hf] with x hx
  rw [← cancel_mono ((S.atPacket M.C x).h.map ((isoH e).hom.app _)), ← Functor.map_comp,
    ← Functor.map_comp, (isoH e).hom.naturality, (isoH e).hom.naturality,
    Functor.map_comp, Functor.map_comp, hx]

private theorem proc_clear_reflect [Stable C] [Stable D]
    {t : Enh D (S.Rep M.C)} {g : G.Rep C.Obj} {F : Enh C D} [F.h.IsEquivalence]
    (h : Proc.Clear S G M t (g.post F.h)) : Proc.Clear S G M (t.comp F) g := by
  intro i j
  constructor
  · rw [C.noNeg_shift]
    intro n hn
    have v := D.noNeg_shift.mp (h i j).1 n hn
    obtain ⟨e⟩ := F.exact.shift (g.obj j) n
    refine ⟨fun f f' => F.h.map_injective ?_⟩
    rw [← cancel_mono e.hom]
    exact v.allEq _ _
  · intro f f' hf
    rw [t.comp_h F] at hf
    exact F.h.map_injective ((h i j).2 _ _ hf)

-- One-sided form of Price.Display.complete, same proof.
private theorem proc_mode {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
    [F.IsEquivalence] {m : Seal.Mode} (h : P.Display Q F) (c : m.Complete Q) : m.Complete P where
  direct u _ _ s := by
    obtain ⟨Y,g,k,t⟩ := c.direct u (s.map h.exact h.mapBounded)
    let e := F.objObjPreimageIso Y
    refine ⟨_, (fun i => F.preimage (g i ≫ e.inv)), (fun i => F.map_injective ?_), ?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, k]
    · simpa only [← h.cost, F.map_preimage, Q.cost_comp_iso]
  inverse d _ _ s := by
    obtain ⟨Y,g,k,t⟩ := c.inverse d (s.map h.exact h.mapBounded)
    let e := F.objObjPreimageIso Y
    refine ⟨_, (fun i => F.preimage (e.hom ≫ g i)), (fun i => F.map_injective ?_), ?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, k]
    · simpa only [← h.cost, F.map_preimage, Q.cost_iso_comp]

variable [Stable C]
  {m : Seal.Mode} {Q : (ι → ℂ) → Price (S.Rep M.C).triCat}
  {a : G.Rep (S.Rep M.C).Obj} {s u : Seal (base S G M Q a)}

private theorem proc_to {B : SealBase} {s u : Seal B}
    (cp : ∀ i, m.Complete (B.price i)) (z : s.Spec m) (z' : u.Spec m) :
    ∃ F : Enh s.S u.S, IsIso (DMap.mk F) ∧ SealRig.Displays s F u.price ∧
      Nonempty (F.comp s.gen ≅ u.gen) ∧ Nonempty (u.test.comp F ≅ s.test) := by
  obtain ⟨i⟩ := z.agreement
  obtain ⟨j⟩ := z'.agreement
  obtain ⟨F,e,d,⟨w⟩⟩ := SealRig.unique cp z z' (j ≪≫ i.symm)
  exact ⟨F, e, d, ⟨w.seed⟩, ⟨w.over⟩⟩

private theorem proc_clear_to (cp : ∀ i, m.Complete ((base S G M Q a).price i))
    (z : s.Spec m) (z' : u.Spec m) (c : Clear S G M s) :
    Proc.Clear S G M u.test u.gen.sketch := by
  obtain ⟨F,e,-,⟨i⟩,⟨j⟩⟩ := proc_to cp z' z
  have := proc_equiv F e
  refine proc_clear_t (proc_clear_reflect ?_) j
  refine proc_clear_rep (t := s.test) (g := s.gen.sketch) c ?_
  rw [← F.sketch_comp]
  exact (G.sketch _).mapIso i

private theorem proc_bridge {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
    (cp : ∀ i, m.Complete ((base S G M Q a).price i))
    (z : s.Spec m) (z' : u.Spec m) (e : C ≅ s.S)
    (d : ∀ i, (p i.val).Display (s.price i) e.hom.h)
    (w : g.post e.hom.h ≅ s.gen.sketch) :
    ∃ F : Enh C u.S, IsIso (DMap.mk F) ∧ (∀ i, (p i.val).Display (u.price i) F.h) ∧
      Nonempty (F.comp g.diag ≅ u.gen) := by
  obtain ⟨H,b,d',⟨i⟩,-⟩ := proc_to cp z z'
  refine ⟨H.comp e.hom.rep, ?_, fun x => ?_, ?_⟩
  · rw [DMap.mk_comp, DMap.mk_rep]
    infer_instance
  · rw [H.comp_h]
    exact (d x).trans (d' x)
  · have j : Nonempty (e.hom.rep.comp g.diag ≅ s.gen) := by
      rw [sketch_iso,e.hom.rep.sketch_comp,g.sketch_diag]
      exact ⟨w⟩
    obtain ⟨k⟩ := j
    rw [H.comp_assoc]
    exact ⟨(H.post _).h.mapIso k ≪≫ i⟩

variable [Fintype ι]

/-- Checkpoint consequence for any Canonical, exhibiting the actual sealing.
`C` with prices `p` and generators `g` is enhanced equivalent, compatibly,
to the output `D` of the literal transfinite Recipe for a tester diagram
exactly reading the generators. -/
theorem Canonical.proc {d : ι → ℕ} {m : Seal.Mode} {R : Roll G S.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj} (h : Canonical d S G M R m C p g) :
    (∀ i, S.Tail (R.live i)) ∧
    ∃ Q, Charter d S M Q ∧
    ∃ a : Diag G.shape (S.Rep M.C), Reads S G M R a.sketch ∧
      (∀ b : Diag G.shape (S.Rep M.C), Reads S G M R b.sketch → Nonempty (a ≅ b)) ∧
    ∃ (D : DGCat.{0}) (_ : Stable D) (x : Diag G.shape D) (t : Enh D (S.Rep M.C))
      (v : ↥(Probe.upper : Set (ι → ℂ)) → Price D.triCat),
      Nonempty (SealRig.Recipe (Proc.request S G M Q a) m x t) ∧ t.comp x = a ∧
      t.h.ReflectsIsomorphisms ∧ (∀ z, (v z).Display (Q z.val) t.h ∧ m.Complete (v z)) ∧
    ∃ (y : Diag G.shape C) (F : Enh C D),
      F.h.IsEquivalence ∧
      (∃ H : Enh D C, Nonempty (H.comp F ≅ C.eta) ∧ Nonempty (F.comp H ≅ D.eta)) ∧
      y.sketch = g ∧ Nonempty (F.comp y ≅ x) ∧
      (∀ z, (p z.val).Display (v z) F.h ∧ m.Complete (p z.val)) ∧
      Reads S G M R (g.post (t.comp F).h) ∧
      Proc.Clear S G M t x.sketch ∧ Proc.Clear S G M (t.comp F) g := by
  obtain ⟨live,Q,chart,a,rd,rd_u,s,z,c,e,de,⟨w⟩⟩ := h
  refine ⟨live,Q,chart,a.diag, by rwa [a.sketch_diag], fun b hb => ?_, ?_⟩
  · rw [sketch_iso,a.sketch_diag]
    exact rd_u _ hb
  let B := base S G M Q a
  have cp : ∀ i, m.Complete (B.price i) := by
    obtain ⟨_,lines⟩ := chart.lines
    intro i
    have ci := (chart.model lines).complete i.val
    exact ⟨fun _ => ci.directComplete, fun _ => ci.inverseComplete⟩
  obtain ⟨D,st,x,t,⟨r⟩⟩ := SealRig.recipe_exists B m
  obtain ⟨eval,v,z'⟩ := SealRig.recipe_works cp r
  refine ⟨D,st,x,t,v,⟨r⟩,eval,z'.conservative,fun i => ⟨z'.display i,z'.complete i⟩,?_⟩
  obtain ⟨F,hF,df,⟨i⟩⟩ := proc_bridge cp z z' e de w
  have := proc_equiv F hF
  have c' : Proc.Clear S G M t x.sketch := proc_clear_to cp z z' c
  refine ⟨g.diag,F,this,proc_inverse F hF,g.sketch_diag,⟨i⟩,
    fun j => ⟨df j, proc_mode (df j) (z'.complete j)⟩,?_,c',?_⟩

  · have eq : (t.comp F).comp g.diag ≅ a.diag := by
      rw [t.comp_assoc]
      exact (t.post _).h.mapIso i ≪≫ eqToIso eval
    obtain ⟨j⟩ : Nonempty (g.post (t.comp F).h ≅ a) := by
      have := sketch_iso.mp ⟨eq⟩
      rwa [(t.comp F).sketch_comp,g.sketch_diag,a.sketch_diag] at this
    obtain ⟨f⟩ := rd
    exact ⟨f.ofIso (Graph.Rep.isoPost j _)⟩
  · have ij := sketch_iso.mp ⟨i⟩
    rw [F.sketch_comp,g.sketch_diag] at ij
    exact proc_clear_reflect (proc_clear_rep c' ij.some)

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
