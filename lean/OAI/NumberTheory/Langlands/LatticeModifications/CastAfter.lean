module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetShift
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.GD

/-! # Composing by a jet not quite at the same lattice -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} [Finite E]
variable (j : isoJet p k n E l A) (r : isoJet p k n E m A)
    (h : CanShift l r ((tgt ..).app j))

def castAfter (h : CanShift l r ((tgt ..).app j)) : isoJet p k n E l A :=
  follow j (shift _ r _ h) (src_shift _).symm

lemma map_castAfter (φ : A ⟶ B) :
    (isoJet ..).map φ (castAfter j r h) =
      castAfter ((isoJet ..).map φ j) ((isoJet ..).map φ r)
        (by rw [Hom.naturality]; exact h.map φ) := by
  simp only [castAfter,map_follow,map_shift,Hom.naturality]

@[simp] lemma castAfter_ofGauge
    (L M : latSpace p k n E A) (a b : ghostGauge p k n E A) (h') :
    castAfter (ofGauge l L a) (ofGauge m M b) h' = ofGauge l L (b*a) := by
  simp [castAfter]

lemma castAfter_refl (L : latSpace p k n E A) (h') :
    castAfter j ((refl p k n E m).app L) h' = j := by
  simp only [castAfter, ← ofGauge_one,shift_ofGauge]
  simp only [ofGauge_one,follow_refl]

lemma castAfter_follow (s : isoJet p k n E m A) (e) (h₁ h₂) :
    castAfter j (follow r s e) h₁ = castAfter (castAfter j r h) s h₂ := by
  refine ZariskiSep.eq_of_locEq ((((locally_gauge j).and (locally_gauge r)).and (locally_gauge s)).mono ?_)
  rintro B φ ⟨⟨⟨L,a,ha⟩,⟨M,b,hb⟩⟩,⟨N,c,hc⟩⟩
  simp only [map_castAfter,map_follow,← ha,← hb,← hc,castAfter_ofGauge,follow_ofGauge,mul_assoc]

lemma lower_castAfter {l' m' : ℕ∞} (hl : l' ≤ l) (hm : m' ≤ m) (h₁) :
    (lower hl).app (castAfter j r h) = castAfter ((lower hl).app j) ((lower hm).app r) h₁ := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge j).and (locally_gauge r)).mono ?_)
  rintro B φ ⟨⟨L,a,ha⟩,⟨M,b,hb⟩⟩
  simp only [map_castAfter,← Hom.naturality,← ha,← hb,castAfter_ofGauge,lower_ofGauge]

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
