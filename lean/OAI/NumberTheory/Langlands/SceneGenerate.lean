module

public import OAI.NumberTheory.Langlands.TriCat.Stable.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.At
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.DG.Fibration
import OAI.NumberTheory.Langlands.DG.FullStable

/-! # Generation induction principles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open DG CategoryTheory

def CutClosed {C : TriCat} (P : Price C) (U : C → Prop) : Prop :=
  ∀ ⦃p X Y Z⦄, C.ext X Y Z → P.High p X → P.Low p Z → U Y → U X

variable {D : DGCat.{0}} [Stable D] (P : Price D.triCat)

def SeqClosed (U : D.Obj → Prop) : Prop :=
  ∀ ⦃x y : Diag seq D⦄ ⦃f : x ⟶ y⦄, P.SeqSummit x → P.SeqConv f →
    (∀ n, U (x.ob n)) → ∀ n, U (y.ob n)

def TwrClosed (U : D.Obj → Prop) : Prop :=
  ∀ ⦃x y : Diag twr D⦄ ⦃f : y ⟶ x⦄, P.TwrSummit x → P.TwrConv f →
    (∀ n, U (x.ob n)) → ∀ n, U (y.ob n)

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG CategoryTheory

structure Seal.Mode.Closed (m : Seal.Mode) {D : DGCat.{0}} [Stable D]
    (P : Price D.triCat) (U : D.Obj → Prop) : Prop where
  cut : P.CutClosed U
  seq : m.up → P.SeqClosed U
  twr : m.down → P.TwrClosed U

namespace Seal

variable {B : SealBase} {s : Seal B} {m : Mode}
  {U : s.S.Obj → Prop}

-- Avoid slow expansion through projections of DG instances.
set_option backward.isDefEq.lazyProjDelta false in

private theorem full_ready (h : s.Spec m) (st : s.S.triCat.Stable U)
    (cl : ∀ i, m.Closed (s.price i) U) :
    s.Ready m (s.S.ι U).enh s.S.eta := by
  let p := s.S.ι U
  have ff : p.QFF := s.S.ι_qff U
  have := s.S.stable_full st
  have := ff.full
  have := ff.faithful
  change s.Ready m p.enh s.S.eta
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Strict.enh_h]
    infer_instance
  · apply echo_of_bounded h.complete
    intro i
    rw [DGCat.eta_h]
    exact Price.MapBounded.refl _
  · intro i X Y Z c f g t a b y e
    let x : (s.S.full U).Obj := ⟨X,(cl i).cut ⟨f,g,t⟩ a b (st.of_iso y.2 e)⟩
    have : p.enh.h.Full := by rw [Strict.enh_h]; infer_instance
    refine ⟨x,p.enh.h.preimage (s.S.eta.h.map f ≫ e.inv),Iso.refl _,?_⟩
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  · intro allow i X hx x iso
    rw [Strict.enh_comp, DGCat.Obj.eta_comp] at iso
    have hw : (s.price i).SeqSummit ((p.post seq).obj x) :=
      Price.SeqSummit.iso hx iso.some.symm
    have hc := (h.complete i).direct allow
    obtain ⟨Y,f,hf⟩ := hc.seqConv hw
    obtain ⟨y,rfl⟩ := Diag.factor_full U Y ((cl i).seq allow hw hf fun n => (x.ob n).2)
    have hy : seq.IsConst y := by
      intro n
      have a := hf.isConst n
      rw [Strict.post_step] at a
      exact isIso_of_reflects_iso _ p.h
    let q := p.post seq
    have : q.h.Full := (ff.post seq).full
    let u : x ⟶ y := q.h.preimage f
    obtain ⟨z,v,t⟩ := (seq ⤇ (s.S.full U)).triCat.cone u
    refine ⟨y,z,u,v,t,hy,?_⟩
    rw [Strict.enh_comp]
    have tt := q.exact t
    have : q.h.map u = f := q.h.map_preimage f
    rw [this] at tt
    exact ((seq.isColim_iff tt).mp (hf.isColim hc)).2
  · intro allow i X hx x iso
    rw [Strict.enh_comp, DGCat.Obj.eta_comp] at iso
    have hw : (s.price i).TwrSummit ((p.post twr).obj x) :=
      Price.TwrSummit.iso hx iso.some.symm
    have hc := (h.complete i).inverse allow
    obtain ⟨Y,f,hf⟩ := hc.twrConv hw
    obtain ⟨y,rfl⟩ := Diag.factor_full U Y ((cl i).twr allow hw hf fun n => (x.ob n).2)
    have hy : twr.IsConst y := by
      intro n
      have a := hf.isConst n
      rw [Strict.post_back] at a
      exact isIso_of_reflects_iso _ p.h
    let q := p.post twr
    have : q.h.Full := (ff.post twr).full
    let u : y ⟶ x := q.h.preimage f
    obtain ⟨z,v,t⟩ := (twr ⤇ (s.S.full U)).triCat.cone u
    refine ⟨y,z,u,v,t,hy,?_⟩
    rw [Strict.enh_comp]
    have tt := q.exact t
    have : q.h.map u = f := q.h.map_preimage f
    rw [this] at tt
    exact ((twr.isLim_iff' tt).mp (hf.isLim hc)).2

theorem Spec.all (h : s.Spec m) (st : s.S.triCat.Stable U)
    (seed : ∀ n, U (s.gen.ob n))
    (cl : ∀ i, m.Closed (s.price i) U) (X) : U X := by
  have := s.S.stable_full st
  obtain ⟨Y,e⟩ := Diag.factor_full U s.gen seed
  obtain ⟨G,⟨i⟩,_⟩ := h.lift (k := Y) (full_ready h st cl) (by
    rw [Strict.enh_comp, DGCat.Obj.eta_comp,e]; exact ⟨Iso.refl _⟩)
  exact st.of_iso (G.ob X).2 ((vert (K := s.S.bar) s.S X).h.mapIso i)

end Seal


namespace Scene

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  [SealLaw] (h : A.Ready)
include h

theorem Ready.all {U : (A.sec m).C.Obj → Prop}
    (st : (A.sec m).C.triCat.Stable U)
    (seed : ∀ i, U ((A.gen m).obj i))
    (cl : ∀ z, z ∈ L.tube → m.Closed ((A.sec m).P.price z) U) :
    ∀ X, U X :=
  (h.spec m).all st seed fun ⟨z,hz⟩ =>
    (A.price_eq m hz) ▸ cl z hz

/-- Anything cut-closed in any detector contains images of the finite seal. -/
theorem Ready.finite {D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat} {r : ℝ} {g : A.seed.Rep D.Obj}
    {F : (A.sec .finite).C ⟶ D} (f : A.At .finite p g r F)
    {U : D.Obj → Prop}
    (st : D.triCat.Stable U) (seed : ∀ i, U (g.obj i))
    (cl : ∀ z, z ∈ L.tube → (p z).CutClosed U) :
    ∀ X, U (F.obj X) := by
  apply h.all (st.preimage F.exact)
  · intro i
    exact st.of_iso (seed i) (Graph.Rep.isoAt f.gen.some.symm i)
  · intro z hz
    refine ⟨?_,False.elim,False.elim⟩
    intro c X Y Z t a b
    obtain ⟨_,_,t⟩ := t
    exact cl z hz ⟨_,_,F.exact t⟩ ((f.shows hz).high_iff.mpr a) ((f.shows hz).low_iff.mpr b)

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications
