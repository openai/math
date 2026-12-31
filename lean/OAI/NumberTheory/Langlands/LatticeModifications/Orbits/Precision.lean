module

public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsBase
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Lifts
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion
import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite precision, closed basic locus, and bounded markers -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace Orbits
open uAtlas

variable (p σ w) [Fintype E] in
/-- Estimates constant good for word length. -/
@[expose] public def Safe (D : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K]
    (C : Gauge n E (Laurent p K)), C.Bounded w.length → Estimates σ C D

variable {K : Type} [Field K] [Algebra k K] [CharP K p] [IsAlgClosed K]
  [Fintype E] {D : ℕ} {b b' : Gauge n E (Laurent p K)}

public lemma Represents.estimates {x : std p k σ w l (CommAlgCat.of k K)}
    (h : Represents x b) (s : Safe p σ w D) : Estimates σ b⁻¹ D :=
  s _ _ h.bounded.inv

public lemma Represents.precision {l : ℕ} {x : std p k σ w l (CommAlgCat.of k K)}
    (h : Represents x b) (s : Safe p σ w D) (hl : 4*D < l)
    (h' : Represents x b') {q : Slopes n E} (hq : HasSlopes σ b⁻¹ q) :
    HasSlopes σ b'⁻¹ q := by
  have n := (h'.iff (by omega) _).mp h
  simpa using (h.estimates s).precision _ (n.weaken (by omega)) hq

open uBranch

section

-- Full markers, at standard base.
variable {z : std p k σ w ⊤ (CommAlgCat.of k K)}

private lemma full {z : std p k σ w ⊤ A} [PerfectRing A p]
    {b : Gauge n E (Laurent p A)} (h : Represents z b) :
    (isoJet.fullGauge ..).app z.val.1.clutch = ghostGauge.rat b := by
  rw [h, ← isoJet.ofGauge_pt, isoJet.fullGauge_ofGauge]
  rfl

private lemma toBasic (h : Represents z b)
    (d : uBranch p k σ w ⊤ ⊤ (CommAlgCat.of k K))
    (e : (atlas ..).app d = z.val.1) : Basic σ b⁻¹ := by
  obtain ⟨g,hg⟩ := full_rat d (e.symm ▸ std_base z)
  have f := (full_rat_iff _ (std_base z) _ (full h) g).mp ⟨d,e,hg.symm⟩
  refine basic_of_trivialize (H := g⁻¹) ?_
  rw [map_inv, ← mul_inv_rev, ← f]

private lemma ofBasic (h : Represents z b) (s : Safe p σ w D) (hb : Basic σ b⁻¹) :
    ∃ d, (pieceProject p k σ w D ⊤ ⊤).app d = z.val.1 := by
  obtain ⟨H,he,hH⟩ := (h.estimates s).trivialize hb
  have hf : H⁻¹ = Gauge.F σ H⁻¹ * b := by
    rw [map_inv, ← inv_inv b, ← mul_inv_rev, he]
  obtain ⟨d,e,hg⟩ := (full_rat_iff _ (std_base z) _ (full h) H⁻¹).mpr hf
  refine ⟨⟨(d, ⟨(result ..).app d, ?_⟩), rfl⟩, e⟩
  have endpt : ((result ..).app d).val.tgt = (latSpace.ghostAc ..).act
      ((fullMarker ..).app d) ((atlas ..).app d).base :=
    (full_witness d).endpoint
  rw [marked.piece_mem, endpt, hg, e, std_base, ← Lats.pt_std]
  change Within _ ((latSpace.ghostAc ..).act (ghostGauge.pt (A := CommAlgCat.of k K) (Gauge.ghost H⁻¹)) _) _
  rw [latSpace.ghost_pt, Lats.within_pt, Lats.within_ghost_iff]
  exact hH.inv

end

private lemma basicRep {l : ℕ} {x : std p k σ w l (CommAlgCat.of k K)}
    (h : Represents x b) (s : Safe p σ w D) (hl : 4*D < l) :
    (∃ d, (atlas p k σ w ⊤ ⊤ ≫ returnLeg.lower _ _ _ le_top).app d = x.val.1) ↔
      Basic σ b⁻¹ := by
  constructor
  · rintro ⟨d,e⟩
    have eb := congrArg (·.base) e
    let z := ofBase ((atlas ..).app d) (eb.trans (std_base x))
    obtain ⟨b',h'⟩ := exists_represents (by simp) z
    have el : (lowerStd le_top).app z = x := std_ext e
    have hj : Represents x b' := el ▸ h'.lower _
    exact hj.precision s hl h (toBasic h' d rfl)
  · intro hb
    obtain ⟨z,e,h'⟩ := h.lift le_top
    obtain ⟨d,ed⟩ := ofBasic h' s hb
    exact ⟨d.val.1,(congrArg ((returnLeg.lower _ _ _ le_top).app) ed).trans
      (congrArg (fun y => y.val.1) e)⟩

-- A point can be tested over an algebraically closed field.
omit [PerfectRing k p] in
private lemma ac (P : PrimeSpectrum A) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : CharP K p) (_ : IsAlgClosed K)
        (φ : A ⟶ CommAlgCat.of k K), primeMap φ ⊥ = P := by
  let F := residueAlg P
  let K := AlgebraicClosure F
  let i : F ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k F K)
  have := ZeroCast.algebra k K p
  exact ⟨K, inferInstance, inferInstance, ZeroCast.charP K p, inferInstance, toResidue P ≫ i, by simp⟩

omit [PerfectRing k p] in
private lemma hitAC {X Y : Space k} {f : X ⟶ Y} {x : Y A} {P : PrimeSpectrum A}
    (h : point x P ∈ Set.range (ptMap f)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : CharP K p) (_ : IsAlgClosed K)
      (φ : A ⟶ CommAlgCat.of k K), primeMap φ ⊥ = P ∧ ∃ y, f.app y = Y.map φ x := by
  obtain ⟨y,h⟩ := h
  induction y with
  | _ B y Q =>
    rw [ptMap_point, point_eq_iff] at h
    obtain ⟨C,ψ,φ,Pc,_,e,h⟩ := h
    obtain ⟨K,kf,ka,kc,ki,χ,rfl⟩ := ac (p := p) Pc
    exact ⟨K,kf,ka,kc,ki,φ ≫ χ, by rwa [primeMap_comp],
      X.map (ψ ≫ χ) y, by rw [f.naturality,Y.map_comp,h,Y.map_comp]⟩

section
variable {l : ℕ} [PerfectRing A p]
    {x : std p k σ w l A} {b : Gauge n E (Laurent p A)}
    (h : Represents x b) (s : Safe p σ w D) (hl : 4*D < l)
include h s hl

private lemma equations (P : PrimeSpectrum A) :
    point x.val.1 P ∈ basic p k σ w l ↔
      ∀ t, (iter σ b⁻¹ t).equations (2*D) ⊆ P.asIdeal := by
  let f := atlas p k σ w ⊤ ⊤ ≫ returnLeg.lower _ _ _ (show (l : ℕ∞) ≤ ⊤ from le_top)
  have key (K : Type) [Field K] [Algebra k K] [CharP K p] [IsAlgClosed K]
      (φ : A ⟶ CommAlgCat.of k K) :
      (∃ y, f.app y = ((std ..).map φ x).val.1) ↔
        ∀ t, (iter σ b⁻¹ t).equations (2*D) ⊆ (primeMap φ ⊥).asIdeal := by
    have h' := h.map φ
    rw [basicRep h' s hl, (h'.estimates s).basic]
    refine forall_congr' fun t => ?_
    rw [← map_inv, ← map_iter, Gauge.bounded_map_iff]
    rfl
  constructor
  · intro h
    obtain ⟨K,kf,ka,kc,ki,φ,rfl,e⟩ := hitAC (p := p) h
    exact (key K φ).mp e
  · intro h
    obtain ⟨K,kf,ka,kc,ki,φ,rfl⟩ := ac (p := p) P
    obtain ⟨y,hy⟩ := (key K φ).mpr h
    exact ⟨point y ⊥, (ptMap_point f ..).trans (by rw [hy, ← point_map]; rfl)⟩
end

public lemma Represents.basic_iff {l : ℕ} {x : std p k σ w l (CommAlgCat.of k K)}
    (h : Represents x b) (s : Safe p σ w D) (hl : 4*D < l) :
    point x.val.1 ⊥ ∈ basic p k σ w l ↔ Basic σ b⁻¹ := by
  rw [equations h s hl, (h.estimates s).basic]
  refine forall_congr' fun t => ?_
  have e : Gauge.map (Laurent.map (RingHom.id K)) (iter σ b⁻¹ t) =
      iter σ b⁻¹ t := by rw [Laurent.map_id, Gauge.map_id_apply]
  exact ((Gauge.bounded_map_iff _ _ (RingHom.id K)).symm.trans (by rw [e]))

public lemma Safe.closed {l : ℕ} (s : Safe p σ w D) (hl : 4*D < l) :
    IsClosed (ptMap (embedStd p k σ w l) ⁻¹' basic p k σ w l) := by
  rw [← isOpen_compl_iff]
  refine pt_isOpen_perfect p _ ?_
  intro A _ x
  obtain ⟨b,h⟩ := exists_represents (by exact_mod_cast (show 0 < l by omega)) x
  rw [Set.preimage_compl, isOpen_compl_iff]
  have eq : point x ⁻¹' (ptMap (embedStd ..) ⁻¹' basic p k σ w l) =
      ⋂ t, PrimeSpectrum.zeroLocus ((iter σ b⁻¹ t).equations (2*D)) := by
    ext P
    simp only [Set.mem_preimage, ptMap_point, Set.mem_iInter, PrimeSpectrum.mem_zeroLocus]
    exact equations h s hl _
  rw [eq]
  exact isClosed_iInter fun _ => PrimeSpectrum.isClosed_zeroLocus _

-- Global bound for markers: reduce to standard base using iso-jet motion.
open isoJet
section

private def Marks (a : ℕ) (x : uAtlas p k σ w ⊤ A) : Prop :=
  ∃ d, (pieceProject p k σ w a ⊤ ⊤).app d = x

private lemma Marks.move {a : ℕ} {x : uAtlas p k σ w ⊤ A} (h : Marks a x)
    (j : isoJet p k n E ⊤ A) (e) :
    Marks a (uAtlas.move le_top j x e) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨uBranch.move MarkRange.top marked.mapsBounded_piece le_top j d e,rfl⟩

omit [Fintype E] in
private lemma jetStd [PerfectRing A p] [IsLocalRing A]
    (L : latSpace p k n E A) :
    ∃ j : isoJet p k n E ⊤ A, (src ..).app j = L ∧
      (tgt ..).app j = latSpace.std p n E A := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.2 L
  obtain ⟨g,rfl⟩ := Lats.ofFrame_surjective L
  refine ⟨isoJet.pt _ _ g⁻¹, src_pt .., ?_⟩
  rw [tgt_pt, ← Lats.ofFrame_mul, inv_mul_cancel, Lats.ofFrame_one, Lats.pt_std]

set_option backward.isDefEq.respectTransparency.types false in
private lemma rebase {a : ℕ} {x : uAtlas p k σ w ⊤ (CommAlgCat.of k K)}
    (s : Safe p σ w D) (h : Marks a x) : Marks D x := by
  obtain ⟨j,e,ej⟩ := jetStd x.base
  let z := ofBase (uAtlas.move le_top j x e) ej
  obtain ⟨b,hb⟩ := exists_represents (by simp) z
  have hD : Marks D (uAtlas.move le_top j x e) := by
    obtain ⟨d,hd⟩ := h.move j e
    exact ofBasic hb s (toBasic hb d.val.1 hd)
  have h₁ := hD.move ((reverse ..).app j) (src_reverse_app _)
  have er := (src_reverse_app j).symm
  have ee : (src ..).app (follow j _ er) = x.base := by rw [src_follow, e]
  simpa only [← move_follow _ j x e _ er ee, follow_reverse, uAtlas.move_refl] using h₁

end

public lemma Safe.mark (s : Safe p σ w D) : BasicBound p k σ w D := by
  intro x h
  induction x with
  | _ A x P =>
    obtain ⟨K,kf,ka,kc,ki,φ,rfl,d,e⟩ := hitAC (p := p) h
    simp only [returnLeg.lower_refl, Category.comp_id] at e
    obtain ⟨a,ha⟩ := marked.piece_covers ((result ..).app d)
    have hm : Marks a ((uAtlas ..).map φ x) := ⟨⟨(d, ⟨_,ha⟩), rfl⟩, e⟩
    obtain ⟨d',ed⟩ := rebase s hm
    exact ⟨point d' ⊥, by rw [ptMap_point, ed, point_map]⟩

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications
