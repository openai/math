module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import Mathlib.Analysis.Complex.Convex

/-!
# Higher vanishing on complex units

Via an open cover, also recording MV finiteness. The H⁰ and H¹
computations are in `Point` and `Turn`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {d : ℤ}

structure SmallMV (X : Type) [TopologicalSpace X] (d : ℤ) : Prop where
  mv : MVFinite X
  vanishing (A : Type) [AddCommGroup A] (i : ℤ) (h : d < i) : Subsingleton (cohom A X i)

namespace SmallMV

lemma mono (h : SmallMV X d) {d' : ℤ} (le : d ≤ d') : SmallMV X d' :=
  ⟨h.mv, fun A _ i hi => h.vanishing A i (le.trans_lt hi)⟩

lemma homotopyEquiv (h : SmallMV X d) (e : ContinuousMap.HomotopyEquiv X Y) :
    SmallMV Y d :=
  ⟨h.mv.homotopyEquiv e, fun A _ i hi =>
    have := h.vanishing A i hi
    (pull_qiso_equiv (A := A) e i).1.subsingleton⟩

lemma homeomorph (h : SmallMV X d) (e : X ≃ₜ Y) : SmallMV Y d :=
  h.homotopyEquiv e.toHomotopyEquiv

lemma contractible [ContractibleSpace X] : SmallMV X 0 :=
  ⟨.contractible, fun _ _ _ hi => cohom_subsingleton_contractible hi.ne'⟩

lemma empty [IsEmpty X] : SmallMV X d := by
  refine ⟨.empty, fun A _ i _ => Cx.exact_iff.mpr (fun x hx => ?_)⟩
  rw [Subsingleton.elim x 0]
  exact Cx.bdry_zero

lemma convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (h : Convex ℝ s) : SmallMV s 0 := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact .empty
  · have := h.contractibleSpace hn
    exact .contractible

private lemma mid_subsingleton {G H K : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] {f : G →+ H} {g : H →+ K} (e : Function.Exact f g)
    (hf : Subsingleton G) (hg : Subsingleton K) :
    Subsingleton H := by
  have hz (x : H) : x = 0 := by
    obtain ⟨y,rfl⟩ := (e x).mp (Subsingleton.elim ..)
    rw [hf.allEq y 0,map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma cover {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (h : s ∪ t = univ)
    (ss : SmallMV s d) (st : SmallMV t d) (si : SmallMV ↑(s ∩ t) (d-1)) :
    SmallMV X d := by
  refine ⟨.cover hs ht h ss.mv st.mv si.mv, fun A _ i hi => ?_⟩
  refine mid_subsingleton ((Cx.fiber.les (pull A (Test.cmVal t))).mid i) ?_
    (st.vanishing A i hi)
  let k := ContinuousMap.inclusion (inter_subset_left (s := s) (t := t))
  have : Subsingleton (relCohom A k i) :=
    mid_subsingleton ((Cx.fiber.les (pull A k)).left (sub_add_cancel i 1))
      (si.vanishing A (i-1) (by omega)) (ss.vanishing A i hi)
  exact (relPull_inter (A := A) s t (by rwa [hs.interior_eq,ht.interior_eq]) i).1.subsingleton

lemma preimage {f : Y → X} (hf : IsEmbedding f) {s : Set X} (hs : s ⊆ range f)
    (h : SmallMV s d) : SmallMV ↑(f ⁻¹' s) d :=
  h.homeomorph (hf.homeomorphOfSubsetRange hs).symm

lemma sub_preimage {t s : Set X} (hst : s ⊆ t) (h : SmallMV s d) :
    SmallMV ↑((Subtype.val : t → X) ⁻¹' s) d :=
  h.preimage IsEmbedding.subtypeVal (by simpa using hst)

lemma union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (ss : SmallMV s d) (st : SmallMV t d) (si : SmallMV ↑(s ∩ t) (d-1)) :
    SmallMV ↑(s ∪ t) d := by
  refine cover (hs.preimage continuous_subtype_val) (ht.preimage continuous_subtype_val)
    (by rw [← preimage_union]; ext x; exact iff_of_true x.property trivial)
    (ss.sub_preimage subset_union_left) (st.sub_preimage subset_union_right) ?_
  rw [← preimage_inter]
  exact si.sub_preimage (inter_subset_left.trans subset_union_left)

lemma slitPlane : SmallMV Complex.slitPlane 0 := by
  have := Complex.starConvex_one_slitPlane.contractibleSpace ⟨1, by simp⟩
  exact contractible

lemma complex_nonzero : SmallMV {z : ℂ // z ≠ 0} 1 := by
  change SmallMV ↥({z : ℂ | z ≠ 0}) _
  let s := Complex.slitPlane
  let t := Neg.neg ⁻¹' s
  have ht : SmallMV t 0 := slitPlane.preimage (Homeomorph.neg ℂ).isEmbedding
    (fun _ _ => (Homeomorph.neg ℂ).surjective _)
  rw [show {z : ℂ | z ≠ 0} = s ∪ t by
    ext z
    constructor
    · exact Complex.mem_slitPlane_or_neg_mem_slitPlane
    · rintro (h|h)
      · exact Complex.slitPlane_ne_zero h
      · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero h)]
  refine union Complex.isOpen_slitPlane (Complex.isOpen_slitPlane.preimage continuous_neg)
    (slitPlane.mono (by decide)) (ht.mono (by decide)) ?_
  rw [show s ∩ t = {z | 0 < z.im} ∪ {z | z.im < 0} by
    ext z
    simp [t,s, Complex.mem_slitPlane_iff]
    grind]
  have h : IsLinearMap ℝ Complex.im := Complex.imCLM.toLinearMap.isLinear
  rw [sub_self]
  refine union (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const)
    (convex (convex_halfSpace_gt h 0)) (convex (convex_halfSpace_lt h 0)) ?_
  rw [show ({z : ℂ | 0 < z.im} ∩ {z | z.im < 0}) = ∅ from
    eq_empty_of_forall_notMem (fun z h => lt_asymm (show 0 < z.im from h.1) h.2)]
  exact empty

lemma complex_units : SmallMV ℂˣ 1 :=
  complex_nonzero.homeomorph unitsHomeomorphNeZero.symm

end SmallMV

lemma cohom_subsingleton_neg {A : Type} [AddCommGroup A] {i : ℤ} (h : i < 0) :
    Subsingleton (cohom A X i) := by
  rw [Cx.exact_iff]
  intro x hx
  rw [(isGE i h).allEq x 0]
  exact Cx.bdry_zero

lemma cohom_subsingleton_units {A : Type} [AddCommGroup A] {i : ℤ}
    (h : i ≠ 0) (h' : i ≠ 1) :
    Subsingleton (cohom A ℂˣ i) := by
  rcases lt_or_ge i 0 with h|_
  · exact cohom_subsingleton_neg h
  · exact SmallMV.complex_units.vanishing A i (by omega)

lemma MVFinite.complex_units : MVFinite ℂˣ := SmallMV.complex_units.mv

end OAI.NumberTheory.Transcendence.Betti
