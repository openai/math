module

public import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! Interleaving stamped and standard keys. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {w : List (Step n E)}
    {a a' : ℕ} {l l' : ℕ∞}
    {A : CommAlgCat.{0} k} {X : Space k}
    {f g : X ⟶ marked p k σ w} {j : J p k n σ}

variable {t t' t'' : ℕ∞}

omit [Finite E] in
lemma J.Stamp.le (h : j.Stamp t t') : t' ≤ t := by
  obtain ⟨_,_,e⟩ := h
  exact (le_self_add.trans le_self_add).trans e

lemma untranslate (e : g ≫ marked.translate j w = f) :
    f ≫ marked.translate j⁻¹ w = g := by
  rw [← e,Category.assoc,← marked.translate_mul,inv_mul_cancel,
      marked.translate_one,Category.comp_id]

namespace uBranch

variable (s : j.Stamp t t') (e : g ≫ marked.translate j w = f)

lemma stamp_key (x : over t l f A) :
    (tagKey ..).app ((stampOver s e).app x) =
      castAfter _ ((tagKey ..).app x) (stampCan s x.val.1) := rfl

omit [Finite E] in
lemma lowerOver_key (x : over t l f A) (u : t' ≤ t) (v : l' ≤ l) :
    (tagKey ..).app ((lowerOver f u v).app x) = (isoJet.lower u).app ((tagKey ..).app x) := rfl

@[reassoc]
lemma lowerOver_stamp (h : l ≤ l') :
    lowerOver f le_rfl h ≫ stampOver s e =
      stampOver s e ≫ lowerOver g le_rfl h := by
  refine Space.hom_ext fun A x => over_ext rfl ?_ rfl

  simp only [Space.comp_app (stampOver ..),Space.comp_app (lowerOver ..),stamp_key,lowerOver_key,isoJet.lower_refl,id_app]

lemma stamp_undo {i} (s' : J.Stamp i t' t'') (e' : f ≫ marked.translate i w = g)
    (hj : j * i = 1) :
    stampOver s e ≫ stampOver s' e' = lowerOver f (s'.le.trans s.le) (le_refl l) := by
  refine Space.hom_ext fun A x => over_ext ?_ ?_ rfl
  · rw [← Space.comp_app,Category.assoc, stampOver_project, stampOver_project,
        ← Space.comp_app,lowerOver_project, returnLeg.lower_refl,Category.comp_id]
  · simp only [Space.comp_app (stampOver ..),stamp_key,lowerOver_key,stampJet]
    refine ZariskiSep.eq_of_locEq
      ((locally_gauge_src _ ((tagKey ..).app x) (key_src x.val.1)).mono ?_)
    rintro B φ ⟨g,hg⟩
    simp only [map_castAfter,map_ofGauge,J.point_map,latSpace.map_std,
      ← hg,castAfter_ofGauge,mul_assoc, ← map_mul,hj,map_one,mul_one]
    rw [← Hom.naturality, ← hg,latSpace.map_std,lower_ofGauge]

end uBranch

lemma J.can_stamp (j : J p k n σ) (t a : ℕ) (w : List (Step n E)) :
    ∃ u : ℕ, j.Stamp u t ∧ MarkRange w a u ⊤ := by
  obtain ⟨_,b,h,_⟩ := j.exists_allows 0
  refine ⟨max (t+b+b) (MarkRange.threshold w a), ⟨b,h,?_⟩, ⟨?_,le_top⟩⟩
  · simpa only [Nat.cast_add] using Nat.cast_le (α := ℕ∞) |>.mpr (le_max_left (t+b+b) _)
  · exact Nat.cast_le.mpr (le_max_right ..)

end OAI.NumberTheory.Langlands.LatticeModifications
