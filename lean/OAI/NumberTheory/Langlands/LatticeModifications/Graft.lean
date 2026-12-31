module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sap
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.SpacePullback

/-! Raising levels on oak. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}

open isoJet

namespace oak
variable {c : isoJet p k n E l A} {j : isoJet p k n E t A}

lemma Fits.trim (h : Fits σ a c j) (i : u ≤ t) :
    Fits σ a c ((lower i).app j) := by
  have f := h.fires.lower i
  have r : CanShift u c ((tgt ..).app j) := by
    obtain ⟨d,w,e⟩ := h.room
    exact ⟨_,w,(add_le_add (add_le_add i le_rfl) le_rfl).trans e⟩
  have eq : (lower i).app (shift _ _ _ h.room) = shift _ _ _ r := by
    have e : (lower (le_refl l)).app c = c := by simp
    have r' : CanShift u ((lower (le_refl l)).app c) _ := e.symm ▸ r
    simpa using shift_lower h.room i le_rfl r'
  rw [eq] at f
  exact (of_fires h.bound f).1

lemma fits_drop (e : m ≤ l) (r : t + a + a ≤ m) :
    Fits σ a ((lower e).app c) j ↔ Fits σ a c j := by
  have aux (h : Within a ((src ..).app c) ((tgt ..).app j)) :
      ∃ r₁ r₂, shift t ((lower e).app c) ((tgt ..).app j) r₁ =
        shift t c ((tgt ..).app j) r₂ := by
    refine ⟨⟨a, by rwa [src_lower_app], r⟩,⟨a,h,r.trans e⟩,?_⟩
    erw [← shift_lower _ le_rfl]; simp
    exact ⟨a,h,r.trans e⟩

  constructor <;> intro h
  · have w := h.bound
    rw [src_lower_app] at w
    obtain ⟨_,_,g⟩ := aux w
    exact (of_fires w (g ▸ h.fires)).1
  · obtain ⟨_,_,g⟩ := aux h.bound
    exact (of_fires (by rw [src_lower_app]; exact h.bound) (g.symm ▸ h.fires)).1

variable (p k n σ a l)
def trim (i : u ≤ t) : oak p k n σ a t l ⟶ oak p k n σ a u l :=
  lift (clutch ..) (key .. ≫ lower i) (fun _ x => (fits x).trim i)

lemma trim_ooze (i : u ≤ t) :
    trim p k n σ a l i ≫ ooze .. = ooze .. :=
  Space.hom_ext fun _ _ => Subtype.ext (Prod.ext rfl (tgt_lower_app ..))

lemma trim_geo [LangAPI k] [TargetLocal (k := k) FiniteMap]
    {t u : ℕ} (hu : 0 < (u : ℕ∞)) (i : (u : ℕ∞) ≤ t) (r : (t : ℕ∞) + a + a ≤ l) :
    FiniteMap (trim p k n σ a l i) ∧ Etale (trim p k n σ a l i) := by
  obtain ⟨f,e⟩ := ooze_geo p k n σ hu ((add_le_add (add_le_add i le_rfl) le_rfl).trans r)
  obtain ⟨f',e'⟩ := ooze_geo p k n σ (hu.trans_le i) r
  rw [← trim_ooze _ _ _ _ _ _ i] at f' e'
  exact ⟨Diag.cancel _ f' (FiniteMap.proper f).separated.diagonal.finiteMap, Diag.cancel _ e' e.etale_diag.etale⟩


lemma trim_alg [IntegralLang p n E] (hu : 0 < u) (i : u ≤ t) (r : t + a + a ≤ l)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [PerfectRing K p] :
    Function.Surjective ((trim p k n σ a l i).app (A := CommAlgCat.of k K)) := by
  rintro ⟨⟨c,j⟩,h⟩
  change Fits σ a c j at h
  have g : CanShift t c ((tgt ..).app j) := ⟨a,h.bound,r⟩
  have e : (lower i).app (shift _ _ _ g) = shift _ _ _ h.room := by
    have g' : CanShift u ((lower (le_refl l)).app c) ((tgt ..).app j) := by simpa using h.room
    simpa using shift_lower g i le_rfl g'
  have f := h.fires
  rw [← e] at f
  have : PerfectRing (CommAlgCat.of k K) p := inferInstanceAs (PerfectRing K p)
  obtain ⟨j',hj,e'⟩ := f.lift hu i
  exact ⟨⟨(c,j'),(of_fires h.bound hj).1⟩,Subtype.ext (Prod.ext rfl e')⟩


variable {a l}

def drop (e : m ≤ l) (r : t + a + a ≤ m) : oak p k n σ a t l ⟶ oak p k n σ a t m :=
  lift (clutch .. ≫ lower e) (key ..) (fun _ x => (fits_drop e r).mpr (fits x))

lemma drop_pb (e : m ≤ l) (r : t + a + a ≤ m) :
    IsPullback (drop p k n σ e r) (clutch ..) (clutch ..) (lower e) := by
  refine isPullback_of_app rfl (fun _ _ _ h h' =>
    Subtype.ext (Prod.ext h' (congrArg (key p k n σ a t m).app h))) ?_
  rintro A ⟨⟨c,j⟩,h⟩ c' hc
  change c = (lower e).app c' at hc
  subst c
  exact ⟨⟨(c',j),(fits_drop e r).mp h⟩,rfl,rfl⟩

end oak
end OAI.NumberTheory.Langlands.LatticeModifications
