module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sap
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
import OAI.NumberTheory.Langlands.LatticeModifications.OakLift
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! Comparing two lattice solutions using a key: a discrete invariant. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}


namespace isoJet
variable {j : isoJet p k n E t A} {M : latSpace p k n E A}
variable (j M) in
abbrev CanRead := CanCarry ((reverse ..).app j) M
variable (j M) in
def read (h : CanCarry ((reverse ..).app j) M) := carry _ _ h

omit [Finite E] in
lemma canRead (w : Within a ((tgt ..).app j) M) (r : (a : ℕ∞) + a ≤ t) : CanRead j M :=
  canCarry (by rw [src_reverse_app]; exact w) r

variable (h : CanCarry ((reverse ..).app j) M)

lemma congr_read {j' M'} (e : j = j') (e' : M = M') (h') :
    read _ _ h = read j' M' h' := by subst_vars; rfl

lemma map_read (φ : A ⟶ B) :
    (latSpace ..).map φ (read _ _ h) =
      read ((isoJet ..).map φ j) ((latSpace ..).map φ M)
        (by rw [Hom.naturality]; exact h.map φ) := by
  simp only [read,map_carry]
  exact carry_congr (Hom.naturality ..).symm rfl _ _

lemma read_eq {L x} (e : j = ofGauge t L x⁻¹) : read _ _ h = (latSpace.ghostAc ..).act x M := by
  subst j; unfold read
  revert h
  rw [reverse_ofGauge, inv_inv]
  exact fun _ => carry_ofGauge ..

lemma near_read (w : Within a ((tgt ..).app j) M) :
    Within a ((src ..).app j) (read _ _ h) := by
  rw [← src_reverse_app] at w
  simpa only [read,carry_src,tgt_reverse_app] using within_carry w (canCarry_src _) h


lemma read_eq_src : read _ _ h = (src ..).app j ↔ M = (tgt ..).app j := by
  refine ⟨fun e => ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_), fun e =>
    (Within.zero.mp (near_read h (Within.zero.mpr e.symm))).symm⟩
  rintro B φ ⟨L,x,d⟩
  have f := map_read h φ
  rw [e,← Hom.naturality] at f
  have d' : (isoJet ..).map φ j = ofGauge t L x⁻¹⁻¹ := by rw [inv_inv,d]
  rw [read_eq _ d', ← d,src_ofGauge] at f
  rw [← Hom.naturality,← d,tgt_ofGauge,f,← Gr.Ac.mul_act,mul_inv_cancel,Gr.Ac.one_act]

end isoJet
open isoJet

namespace oak.Fits
variable {c : isoJet p k n E l A} {j : isoJet p k n E t A} {M : latSpace p k n E A} {b : ℕ}

private lemma eval (s : sap.Stays σ b c M) {L x} (e : c = ofGauge l L x) :
    (latSpace.F p k n 1 σ).app M = (latSpace.ghostAc ..).act x M := by
  subst c; rw [← s.lang,carry_ofGauge]

lemma read_fixed (h : Fits σ a c j) (s : sap.Stays σ b c M) (r) :
    (latSpace.F p k n 1 σ).app (read j M r) = read j M r := by
  refine ZariskiSep.eq_of_locEq (h.local_lift.mono ?_)
  rintro B φ ⟨x,y,g⟩
  rw [← Hom.naturality,map_read]
  conv_lhs => rw [read_eq _ g.key]
  rw [read_eq _ ((h.map φ).lang g),latSpace.F_gauge,eval (s.map φ) g.clutch,Gr.Ac.mul_act]

end oak.Fits

lemma oak.bark {b d : ℕ} (r : (d : ℕ∞) + d ≤ t)
    (c : X ⟶ isoJet p k n E l) (j : X ⟶ isoJet p k n E t) (M : X ⟶ latSpace p k n E)
    (h : ∀ ⦃A⦄ (x : X A), oak.Fits σ a (c.app x) (j.app x))
    (s : ∀ ⦃A⦄ (x : X A), sap.Stays σ b (c.app x) (M.app x))
    (w : ∀ ⦃A⦄ (x : X A), Within d ((tgt ..).app (j.app x)) (M.app x)) :
    ∃ v : X ⟶ pegs p k n σ d, ∀ ⦃A⦄ (x : X A),
      v.app x = (Postmark.std ..).peg.app () ↔ M.app x = (tgt ..).app (j.app x) := by
  have fix {A} (x : X A) := (h x).read_fixed (s x) (canRead (w x) r)
  have bnd {A} (x : X A) := (h x).std ▸ (near_read (canRead (w x) r) (w x)).symm
  let v : X ⟶ pegs p k n σ d :=
    { app := fun x =>
        ⟨⟨(chain.nil ..).app (isoJet.read _ _ (canRead (w x) r)),(fix x).symm,(bnd x).commens⟩,bnd x⟩
      naturality := fun φ x => Subtype.ext (Subtype.ext
        (congrArg (chain.nil ..).app (by
          change isoJet.read _ _ (canRead (w (X.map φ x)) r) =
            (latSpace ..).map φ (isoJet.read _ _ (canRead (w x) r))
          rw [map_read]
          exact congr_read _ (j.naturality ..) (M.naturality ..) _))) }
  refine ⟨v, fun _ x => ?_⟩
  rw [← read_eq_src (canRead (w x) r), (h x).std]
  refine Subtype.ext_iff.trans ?_
  change (v.app x).val = (Postmark.std _ _ _ _ _).mark.app () ↔ _
  rw [Postmark.mark_std]
  refine Subtype.ext_iff.trans ?_
  exact ⟨fun h => congrArg (·.src) h, fun h => congrArg (chain.nil ..).app h⟩

private lemma overlap {Y Y' Z Z' : Space k} {f : Y' ⟶ Y} {g : Z' ⟶ Z} (hg : OpenImm g)
    (u : X ⟶ Y) (v : X ⟶ Z)
    (h : ∀ ⦃A⦄ (x : X A), u.app x ∈ Set.range f.app ↔ v.app x ∈ Set.range g.app) :
    IsOpen (ptMap u ⁻¹' Set.range (ptMap f)) := by
  have : ptMap u ⁻¹' Set.range (ptMap f) = ptMap v ⁻¹' Set.range (ptMap g) := by
    apply Set.Subset.antisymm
    · rw [← (pb.isPullback ..).range_ptMap]
      rintro _ ⟨y,rfl⟩; induction y with
      | _ A y t =>
        obtain ⟨z,e⟩ := (h y.val.1).mp ⟨_,y.property.symm⟩
        exact ⟨point z t, congrArg (point · t) e⟩
    · rw [← (pb.isPullback ..).range_ptMap]
      rintro _ ⟨y,rfl⟩; induction y with
      | _ A y t =>
        obtain ⟨z,e⟩ := (h y.val.1).mpr ⟨_,y.property.symm⟩
        exact ⟨point z t, congrArg (point · t) e⟩
  rw [this]
  exact hg.isOpen.preimage (continuous_ptMap _)


namespace sap

variable (p k n σ)
lemma open_diagonal [PostmarkAPI p k n E] [IntegralLang p n E] [LangAPI k]
    [TargetLocal (k := k) FiniteMap]
    {t : ℕ} (ht : 0 < (t : ℕ∞)) (r : (t : ℕ∞) + a + a ≤ l)
    (b : ((a+a : ℕ) : ℕ∞) + ((a+a : ℕ) : ℕ∞) ≤ t) :
    IsOpen (Set.range (ptMap (diagonal (clutch p k n σ a l)))) := by
  let f := clutch p k n σ a l
  let u := pb.fst (pb.fst f f) (oak.ooze p k n σ a t l)
  have q := pb.isPullback (pb.fst f f) (oak.ooze p k n σ a t l)
  have cl := ((oak.ooze_geo _ _ _ _ ht r).1.base q.flip).universallyClosed.isClosedMap
  have surj : Function.Surjective (ptMap u) := by
    rw [← Set.range_eq_univ, q.range_ptMap, Set.range_eq_univ.mpr (oak.ooze_surj _ _ _ _ ht r)]
    rfl
  apply (cl.isQuotientMap (continuous_ptMap _) surj).isOpen_preimage.mp
  let M := u ≫ pb.snd .. ≫ cell ..
  let o := pb.snd (pb.fst f f) (oak.ooze p k n σ a t l)
  let c := o ≫ oak.clutch ..
  let j := o ≫ oak.key ..
  have s : ∀ ⦃A⦄ (x : _), Stays (A := A) σ a (c.app x) (M.app x) := by
    rintro _ ⟨⟨⟨⟨x,y⟩,e⟩,z⟩,eqv⟩
    change x = (oak.ooze ..).app z at eqv
    subst x
    change Stays _ _ (f.app ((oak.ooze ..).app z)) ((cell ..).app y)
    rw [show f.app ((oak.ooze ..).app z) = f.app y from e]
    exact stays y

  obtain ⟨v,h⟩ := oak.bark b c j M (fun _ x => oak.fits (o.app x)) s
    (fun _ x => (oak.fits (o.app x)).bound.symm.trans (s x).near)
  apply overlap (PostmarkAPI.open_peg (Postmark.std ..)) u v
  intro A x
  refine Iff.trans ?_ ((h x).symm.trans
    ⟨fun e => ⟨(),e.symm⟩, fun ⟨_,e⟩ => e.symm⟩)
  rcases x with ⟨⟨⟨⟨x,y⟩,e⟩,z⟩,eqv⟩
  change x = (oak.ooze ..).app z at eqv
  subst x
  constructor
  · rintro ⟨_,en⟩
    exact congrArg (cell ..).app ((congrArg (fun x => x.val.2) en).symm.trans
      (congrArg (fun x => x.val.1) en))
  · intro h
    exact ⟨_,Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext e h.symm)))⟩

end sap
end OAI.NumberTheory.Langlands.LatticeModifications
