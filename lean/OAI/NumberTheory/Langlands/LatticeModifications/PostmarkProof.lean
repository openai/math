module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
import OAI.NumberTheory.Langlands.LatticeModifications.Hecke
import OAI.NumberTheory.Langlands.LatticeModifications.Battery
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice
import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.J.Const
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-! Empty marked spaces are discrete. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}


namespace Postmark
open isoJet

section
variable [IntegralLang p n E] [IsAlgClosed k]
  {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]

private lemma fixed (L : latSpace p k n E (CommAlgCat.of k K))
    (h : Commens L (latSpace.std p n E _)) (e : (latSpace.F p k n 1 σ).app L = L) :
    ∃ j : J p k n σ, (latSpace.translate j).app (latSpace.std p n E _) = L := by
  let A := CommAlgCat.of k K
  have : PerfectRing A p := inferInstanceAs (PerfectRing K p)
  have hw : Wired σ ((isoJet.refl p k n E ⊤).app L) := by
    rw [Wired,src_refl_app,tgt_refl_app,e]
  obtain ⟨q,hq⟩ := hw.solution (by simp)
  have bi := (Space.isIso_iff_bijective (fromGauge p k n E ⊤)).mp inferInstance A
  obtain ⟨⟨M,g⟩,rfl⟩ := bi.surjective q
  erw [fromGauge_app] at hq
  have : M = _ := (src_ofGauge ..).symm.trans hq.std
  subst M
  have e' := hq.twist
  rw [F_ofGauge, follow_refl, latSpace.F_std] at e'
  have ff : (ghostGauge.F p k n 1 σ).app g = g := congrArg Prod.snd
    (bi.injective (a₁ := (_, _)) (a₂ := (_, _)) e')
  have hg := hq.target
  rw [tgt_ofGauge,src_refl_app] at hg
  obtain ⟨x,rfl⟩ := (ghostGauge.commens_iff g).mp (by rwa [hg])
  have hx : Gauge.F σ x = x := ghostGauge.rat_injective ((ghostGauge.rat_F ..).trans ff)
  obtain ⟨j,hj⟩ := (J.map_const_bijective k).surjective (J.mk x hx)
  refine ⟨j,?_⟩
  change (latSpace.ghostAc ..).act (J.point A j) _ = _
  rw [J.point_eq,hj]
  exact hg

private abbrev Blank (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) {E : Type} (σ : Equiv.Perm E) := marked p k σ ([] : List (Step n E))

end

omit [Finite E] in
private lemma inj {x y : Blank p k n σ A} (e : x.val.tgt = y.val.tgt) : x = y := by
  rw [x.val.tgt_nil,y.val.tgt_nil] at e
  exact Subtype.ext (x.val.eq_nil.trans ((congrArg _ e).trans y.val.eq_nil.symm))

private abbrev fromJ (j : J p k n σ) : Space.pt k ⟶ Blank p k n σ :=
  marked.std .. ≫ marked.translate j _

private lemma const [IntegralLang p n E] [IsAlgClosed k]
    {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]
    (x : pegs p k n σ a (CommAlgCat.of k K)) :
    ∃ j : J p k n σ, (fromJ j).app () = x.val := by
  obtain ⟨j,h⟩ := fixed (σ := σ) x.val.val.tgt (Within.commens x.property)
    ((marked.isMarked x.val).equation.symm.trans x.val.val.tgt_nil.symm)
  exact ⟨j,inj h⟩


private lemma exists_seal [IntegralLang p n E] [IsAlgClosed k] (z : Postmark p k n σ a) :
    ∃ j, z.Seal j := by
  obtain ⟨j,hj⟩ := const (K := k) z
  exact ⟨j, Space.hom_ext fun A _ => by
    have := (fromJ j).naturality (fromBase A) ()
    rw [hj] at this
    exact this.symm⟩

private lemma cover [IntegralLang p n E] [IsAlgClosed k] (x : (pegs p k n σ a).Pt) :
    ∃ z, x ∈ Set.range (ptMap (peg z)) := by
  obtain ⟨K,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p x
  obtain ⟨j,h⟩ := const x
  let A := CommAlgCat.of k K
  have hx : point ((marked.std p k n σ).app (A := A) ()) ⊥ ∈ marked.disc 0 :=
    ⟨point ⟨(marked.std ..).app (A := A) (),Within.refl ..⟩ ⊥, rfl⟩
  have hy : ptMap (marked.translate j _) (point ((marked.std p k n σ).app (A := A) ()) ⊥) ∈ marked.disc a := by
    rw [ptMap_point, show (marked.translate j _).app ((marked.std ..).app ()) = _ from h]
    exact ⟨point x ⊥,rfl⟩
  have hb := marked.bound_overlap hx hy
  rw [zero_add] at hb
  obtain ⟨z,hz⟩ := exists_seal_iff.mpr hb
  refine ⟨z,point (A := A) () ⊥, ?_⟩
  have e : z.peg.app () = x :=
    Subtype.ext ((congrArg (fun g => g.app (A := A) ()) hz).trans h)
  erw [ptMap_point,e]


private lemma seal_std (j : J p k n σ) :
    (std p k n σ a).Seal j ↔ j ∈ J.unit .. := by
  rw [Seal, mark_std, J.mem_unit, ← Int.natCast_zero]
  constructor
  · intro h
    exact (show (std p k n σ 0).Seal j from mark_std.trans h).bounded
  · intro h
    exact Space.hom_ext fun A _ => inj (Within.zero.mp (latSpace.within_translate j A h)).symm

open scoped Witt.Laurent.PAdic

private lemma finite [IntegralLang p n E] [IsAlgClosed k] [J.Valid p k n σ] :
    Finite (Postmark p k n σ a) := by
  have op (z : Postmark p k n σ a) : IsOpen {j | z.Seal j} := by
    obtain ⟨i,h⟩ := exists_seal z
    have e : {j | z.Seal j} = (fun j => i⁻¹*j) ⁻¹' (J.unit p k n σ : Set (J p k n σ)) := by
      ext j
      change z.Seal j ↔ i⁻¹*j ∈ J.unit ..
      rw [← seal_std (a := a), Seal,Seal,mark_std,h]
      symm
      rw [← cancel_mono (marked.translate i _), Category.assoc, ← marked.translate_mul,
        mul_inv_cancel_left]
    rw [e]
    exact J.Valid.co.isOpen.preimage (continuous_const.mul continuous_id')
  obtain ⟨s,hs⟩ := (J.compact_bounded (a : ℤ)).elim_finite_subcover _ op
    (fun _ h => Set.mem_iUnion.mpr (exists_seal_iff.mpr h))
  exact Finite.of_surjective (Subtype.val : s → _) (fun z => by
    obtain ⟨i,h⟩ := exists_seal z
    obtain ⟨z',hz',h'⟩ := Set.mem_iUnion₂.mp (hs h.bounded)
    exact ⟨⟨z',hz'⟩,(h.unique h').symm⟩)

private lemma closed_peg (z : Postmark p k n σ a) : ClosedImm z.peg := by
  let L : pegs p k n σ a ⟶ latSpace p k n E :=
    ⟨fun x => x.val.val.tgt, fun _ _ => rfl⟩
  let T := latSpace.tube L (toPt _ ≫ z.peg ≫ L) 0
  have h : ClosedImm T.ι := latSpace.tube_closed _ (fun x =>
    (Within.commens x.property).trans (Within.commens (z.peg.app ()).property).symm)
  let i := T.lift z.peg (fun _ => Within.refl ..)
  have : IsIso i := ⟨toPt _,rfl,Space.hom_ext fun _ x =>
    Subtype.ext (Subtype.ext (inj (Within.zero.mp x.property).symm))⟩
  exact (ClosedImm.of_isIso i).comp h

end Postmark

variable [IntegralLang p n E] [IsAlgClosed k]

lemma postmarkAPI : PostmarkAPI p k n E where
  finite _ _ := by have := J.allValid; exact Postmark.finite
  closed_peg := Postmark.closed_peg
  cover _ _ := Postmark.cover
  exists_seal := Postmark.exists_seal
  seal_std := Postmark.seal_std
  open_peg {σ a} z := by
    have := J.allValid
    have : Finite (Postmark p k n σ a) := Postmark.finite
    have : Subsingleton (pt k).Pt :=
      ⟨fun _ _ => (OpenImm.of_isIso (ptIso k).hom).pt.injective
        ((ptSpec _).injective (Subsingleton.elim ..))⟩
    let x : (pt k).Pt := point (A := baseAlg k) () ⊥
    have : Finite (pegs p k n σ a).Pt :=
      Finite.of_surjective (fun w => ptMap (Postmark.peg w) x) (fun y => by
        obtain ⟨w,v,rfl⟩ := Postmark.cover y
        exact ⟨w, congrArg _ (Subsingleton.elim ..)⟩)
    have : T1Space (pegs p k n σ a).Pt := ⟨fun y => by
      obtain ⟨w,v,rfl⟩ := Postmark.cover y
      convert w.closed_peg.pt.isClosed_range using 1
      exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr ⟨v,rfl⟩)
        (Set.range_subset_iff.mpr fun _ => Set.mem_singleton_iff.mpr (congrArg _ (Subsingleton.elim ..)))⟩
    have h := openImm_onSet (isOpen_discrete (Set.range (ptMap z.peg)))
    obtain ⟨g,e⟩ := h.exists_lift z.peg (by rw [range_ptMap_onSet])
    have := h.perfectLocal p
    obtain ⟨f,d⟩ := z.closed_peg.exists_lift
      (PerfectLocal.perfectPresentation p _).reduced _ (range_ptMap_onSet _).le
    have : IsIso g := ⟨f,rfl,(cancel_mono (onSet _ _).ι).mp (by rw [Category.assoc,e,d,Category.id_comp])⟩
    rw [← e]
    exact (OpenImm.of_isIso g).comp h

end OAI.NumberTheory.Langlands.LatticeModifications
