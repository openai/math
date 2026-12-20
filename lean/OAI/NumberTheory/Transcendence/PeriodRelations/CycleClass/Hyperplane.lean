module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim

import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

variable {k R : Type}

section

variable [CommRing k]

section
variable (k)

abbrev P (ι : Type) [Finite ι] : SchFT k := PSpace.rel ι (Sp k)
abbrev line : SchFT k := P k (Fin 2)

def O1 (ι : Type) [Finite ι] : (P k ι).X.Line := PSpace.relO1 ..

lemma sp_P (ι : Type) [Finite ι] : SP (P k ι) :=
  ⟨inferInstance, inferInstance⟩

lemma sp_line : SP (line k) := sp_P ..

lemma family_P (n : ℕ) :
    FamilySpace (P k (Fin n)).π n (O1 k _) :=
  FamilySpace.fst _ _

lemma sp_base : SP (SFT.base (Sp k)) :=
  ⟨inferInstanceAs (Smooth (𝟙 _)), inferInstanceAs (IsProjective (𝟙 _))⟩

end

private lemma liftOfGen {X : SchFT k} {L : X.X.Line} {ι : Type}
    {s : ι → X.X.Raw} (h : L.Generates s)
    {n : ℕ} (e : ι ↪ Fin n) :
    ∃ f : X ⟶ P k (Fin n), (f.hom.lineMap (O1 k _)).Isomorphic L := by
  let t := extend e s 0
  have ht : L.Generates t := by
    constructor
    · intro j
      by_cases a : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := a
        rw [show t (e i) = s i from e.injective.extend_apply _ _ _]
        exact h.reg i
      · simp [t, a]
    · intro x; obtain ⟨i,hi⟩ := h.exists_isUnit x
      exact ⟨e i, by simpa only [t, e.injective.extend_apply]⟩
  refine ⟨PSpace.relLift X ht.hom, ?_⟩
  have e' := PSpace.prod_lift_lineMap_relO1 X.π ht.hom
  rw [show (PSpace.relLift X ht.hom).hom.lineMap (O1 k _) = _ from e']
  exact ht.hom_lineMap

lemma exists_line (k : Type) [CommRing k] {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : line k ⟶ P k (Fin n), (f.hom.lineMap (O1 k _)).Isomorphic (O1 k _) :=
  liftOfGen (PSpace.generates_relX (Sp k) (Fin 2)) (Fin.castLEEmb hn)

/-- Write L as a difference of pullbacks of O(1), using two maps into
a common positive-dimensional projective space. -/
lemma line_difference {X : SchFT k} (hx : IsQuasiProjective X.π) (L : X.X.Line) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (f g : X ⟶ P k (Fin n)),
      (g.hom.lineMap (O1 k _) * L).Isomorphic (f.hom.lineMap (O1 k _)) := by
  have := hx
  obtain ⟨M,hM⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨d,hd,hL⟩ := (hM.eventually_globallyGenerated.and
    (hM.eventually_globallyGenerated_mul L)).exists
  obtain ⟨ι,_,s,hs⟩ := hL.exists_generates
  obtain ⟨κ,_,t,ht⟩ := hd.exists_generates
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let n := 2 + Fintype.card ι + Fintype.card κ
  obtain ⟨f,hf⟩ := liftOfGen hs ((Fintype.equivFin ι).toEmbedding.trans
    (Fin.castLEEmb (show _ ≤ n by unfold n; omega)))
  obtain ⟨g,hg⟩ := liftOfGen ht ((Fintype.equivFin κ).toEmbedding.trans
    (Fin.castLEEmb (show _ ≤ n by unfold n; omega)))
  exact ⟨n, by unfold n; omega, f, g, (hg.mul (by rfl)).trans hf.symm⟩

namespace Coh

variable [CommRing R] (H : Coh.{u} k R)

def hyper (c : H.C1) (ι : Type) [Finite ι] : H.g (P k ι) 2 :=
  c _ (O1 k ι)

def gen (c : H.C1) : H.g (line k) 2 := H.hyper c _

structure Base : Prop where
  h0 : Bijective (fun a : R => a • H.one (SFT.base (Sp k)))
  off {i : ℤ} (hi : i ≠ 0) : Subsingleton (H.g (SFT.base (Sp k)) i)

/-- Criterion for the first Chern class in terms of a generator on the line. -/
def ChernWitness (h : H.g (line k) 2) (X : SchFT k)
    (L : X.X.Line) (x : H.g X 2) : Prop :=
  ∃ (n : ℕ) (_ : 2 ≤ n) (f g : X ⟶ P k (Fin n)) (i : line k ⟶ P k (Fin n))
    (y : H.g (P k (Fin n)) 2),
    (g.hom.lineMap (O1 k _) * L).Isomorphic (f.hom.lineMap (O1 k _)) ∧
    (i.hom.lineMap (O1 k _)).Isomorphic (O1 k _) ∧
    H.pull i 2 y = h ∧ H.pull f 2 y - H.pull g 2 y = x

open Classical in
/-- Convention for the first Chern class given a generator on the line. -/
def c1Of (h : H.g (line k) 2) : H.C1 :=
  fun X L => if e : ∃ x, H.ChernWitness h X L x then e.choose else 0

section Projective

variable {H} {c : H.C1}

namespace BundleFormula

variable (h : H.BundleFormula c SP) (b : H.Base)

include h b

lemma power_basis {n j : ℕ} (hj : j < n) {i : ℤ} (hi : j*2=i) :
    Bijective (fun a : R =>
      a • H.pow (P k (Fin n)) (H.hyper c _) j hi) := by
  obtain rfl : i = 2*j := by omega
  let i : ℤ := 2*j
  let B := SFT.base (Sp k)
  let m := i - 2*j
  have hm : m = 0 := by dsimp only [m]; omega
  let t : Fin n := ⟨j,hj⟩
  have single : Bijective (Pi.single (M := fun l : Fin n => H.g B (i - 2*l.val)) t) := by
    constructor
    · exact Pi.single_injective ..
    · intro a
      refine ⟨a t, funext fun l => ?_⟩
      by_cases e : l = t
      · subst l; exact Pi.single_eq_same _ _
      · replace e : l.val ≠ j := fun f => e (Fin.ext f)
        exact (b.off (i := i - 2*l.val) (by omega)).elim _ _
  let P' := P k (Fin n)
  let f (s : ℤ) (e : i+s=i) (x : H.g B s) :=
    H.cup P' e (H.pow P' (H.hyper c _) j hi) (H.pull P'.toBase s x)
  have hf' : Bijective (f m (by rw [hm, add_zero])) := by
    have z := (h.pbf (sp_base k) (sp_P k _) P'.toBase (family_P k n) i).comp single
    convert z using 1
    funext x
    rw [comp_apply, pbfMap_apply, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rw [Pi.single_eq_same]
      rfl
    · intro l _ he; rw [Pi.single_eq_of_ne he, map_zero, map_zero]
  have hf : Bijective (f 0 (add_zero i)) := (congrArg
    (fun s => ∀ e, Bijective (f s e)) hm).mp (fun _ => hf') _
  convert hf.comp b.h0 using 1
  funext a
  simp [f, P', h.pull_one (sp_P k _) (sp_base k) P'.toBase]

lemma hyper_basis {n : ℕ} (hn : 2 ≤ n) :
    Bijective (fun a : R => a • H.hyper c (Fin n)) := by
  have hh := h.power_basis b (show 1 < n from hn) (i := 2) (by decide)
  rwa [H.pow_one] at hh

lemma gen_basis : Bijective (fun a : R => a • H.gen c) :=
  h.hyper_basis b (n := 2) le_rfl

lemma projective_zero (n : ℕ) (i : ℤ) (hi : ∀ j : ℕ, j < n → i ≠ 2*j) :
    Subsingleton (H.g (P k (Fin n)) i) := by
  have (j : Fin n) : Subsingleton (H.g (SFT.base (Sp k)) (i-2*j.val)) :=
    b.off (sub_ne_zero.mpr (hi j j.isLt))
  exact (h.pbf (sp_base k) (sp_P k _) (SFT.toBase _) (family_P k n) i).2.subsingleton

lemma restriction {n : ℕ} (hn : 2 ≤ n) (f : line k ⟶ P k (Fin n))
    (hf : (f.hom.lineMap (O1 k _)).Isomorphic (O1 k _)) :
    Bijective (H.pull f 2) := by
  rw [← Function.Bijective.of_comp_iff _ (h.hyper_basis b hn)]
  convert h.gen_basis b using 1
  funext a
  rw [comp_apply, map_smul, hyper, h.pull (sp_line k) (sp_P k _), h.iso (sp_line k) hf]
  rfl

end BundleFormula

end Projective

variable {H} {X : SchFT k}

/-- Given a generator, if restriction to a line is surjective then
`c1Of` satisfies the witness condition. -/
lemma witness_c1Of (a : H.g (line k) 2) (hx : IsQuasiProjective X.π)
    (h : ∀ {n : ℕ}, 2 ≤ n → ∀ i : line k ⟶ P k (Fin n),
      (i.hom.lineMap (O1 k _)).Isomorphic (O1 k _) → Surjective (H.pull i 2))
    (L : X.X.Line) :
    H.ChernWitness a X L (H.c1Of a X L) := by
  have e : ∃ x, H.ChernWitness a X L x := by
    obtain ⟨n,hn,f,g,hg⟩ := line_difference hx L
    obtain ⟨i,hi⟩ := exists_line k hn
    obtain ⟨y,hy⟩ := h hn i hi a
    exact ⟨_, n, hn, f, g, i, y, hg, hi, hy, rfl⟩
  rw [c1Of, dite_eq_left e]
  exact e.choose_spec

variable {c : H.C1}

/-- First Chern classes can be identified by the witness condition. -/
lemma C1Law.eq_of_witness {good : SchFT k → Prop} (le : SP ≤ good)
    (l : H.C1Law c good) (h : H.BundleFormula c SP) (b : H.Base)
    (hx : good X) {L : X.X.Line} {x} (w : H.ChernWitness (H.gen c) X L x) :
    x = c X L := by
  obtain ⟨n,hn,f,g,i,y,hg,hi,hy,rfl⟩ := w
  have hp := sp_P k (Fin n)
  obtain rfl : y = c _ (O1 k _) := by
    apply (h.restriction b hn i hi).1
    rw [hy, h.pull (sp_line k) hp, h.iso (sp_line k) hi]; rfl
  rw [l.pull hx (le _ hp), l.pull hx (le _ hp), ← l.iso hx hg, l.mul hx, add_sub_cancel_left]

lemma BundleFormula.c1Of_gen (h : H.BundleFormula c SP) (b : H.Base)
    (hx : SP X) (L : X.X.Line) :
    H.c1Of (H.gen c) X L = c X L := by
  have := hx.2
  exact h.toC1Law.eq_of_witness le_rfl h b hx (witness_c1Of _
    (IsProjective.isQuasiProjective _) (fun hn i hi => (h.restriction b hn i hi).2) _)

end Coh

end

lemma Coh.Theory.base [Field k] [Field R] {H : Coh.{u} k R}
    {c : H.C1} {cl : H.Cl} {t : H.Trace} (h : H.Theory c cl t) : H.Base where
  h0 := h.h0 (sp_base k) (inferInstanceAs (ConnectedSpace (Sp k)))
  off {i} hi := by
    rcases hi.lt_or_gt with hi | hi
    · exact h.neg (sp_base k) hi
    · exact h.high (d := 0) (sp_base k)
        (inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Sp k)))) (by simpa)

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
