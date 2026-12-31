module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Feels.Miss
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Subbox

/-!
# Contact coordinates in a short collar

Normalize cell coordinates at each panel by a scalar of the
entrance depth. Their constant coefficients read finer contact
through the available precision (tag depths, predecessor margin).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Profile

variable {n : ℕ} {E : Type} {P : Profile n E}

section

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R} {I : ℝ → Ideal R} {p : ℝ}

lemma DepthOK.close_twist (h : D.DepthOK I p) {x y : Coset n E A R} {s : ℝ}
    (hs : 0 < s) (c : Coset.Close (I s) x y) :
    Coset.Close (I (p*s)) (D.twist x) (D.twist y) := by
  cases x
  obtain ⟨g,rfl,t⟩ := c.frame
  rw [twist_mk,twist_mk]
  exact Coset.close_mk_of_congr (h.F_congr hs t)

end

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p]
    {π : E ≃ E} {t : P.Panel → Tag p K}
    {d d' : P.BoxIdx → ℝ} {a : P.Panel → unitBall K} {L : ℝ}

/-- A collar with its precision and its entrance scales. -/
structure Dial (t : P.Panel → Tag p K) (d : P.BoxIdx → ℝ)
    (a : P.Panel → unitBall K) (L : ℝ) : Prop where
  pos : 0 < L
  tag (i) : (t i).α - p ∈ integralDepth p K L
  margin (i) : L ≤ d (P.outIdx i)
  prev (i : P.Leg) : d (.inl i.succ) + L ≤ d (.inl i.castSucc)
  norm (i) : ‖a i‖ = Real.exp (-d (P.outIdx i))
  native : Native p d

section

variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]

/-- Scale up column perturbations to dial units in the sense:
input in units, output physical. Also defined for arc families. -/
def dialScale (a : P.Panel → unitBall K) (v : P.SliceIdx → WittVector p (unitBall K)) (j) :=
  WittVector.teichmuller p (a j.1) * v j

/-- Neighbor with dial coordinates `v`. -/
def Framed.turn [NormPowClass K] [CharP K p] [PerfectRing K p] {t : P.Panel → Tag p K}
    (x : (ofTag P π t).Framed) (a : P.Panel → unitBall K) (v) :=
  x.perturb (depth p K) (dialScale a v)

end

namespace Dial

variable (f : Dial t d a L)
    (h : (ofTag P π t).DepthOK (depth p K) p)
    (x : (ofTag P π t).Framed) (v : P.SliceIdx → WittVector p (unitBall K))

include f

lemma inBox :
    InBox (fun s => (depth p K s).comap
      (algebraMap (WittVector p (unitBall K)) (Witt.Frame p K))) d (dialScale a v) := by
  intro j
  simp only [comap_depth]
  exact Ideal.mul_mem_right _ _ (Contact.depth_teich.mpr (f.norm j.1).le)

lemma exists_turn (k : (ofTag P π t).BoxOK (depth p K) p) {y}
    (hy : String.Box (depth p K) d x.string y) :
    ∃ v, (x.turn a v).string = y := by
  obtain ⟨z,hz,e⟩ := x.exists_perturb k f.native _ hy
  simp_rw [Profile.InBox, comap_depth] at hz
  choose v c using fun j => Contact.teich_dvd (f.norm _) (hz j)
  rw [show z = dialScale a v from funext c] at e
  exact ⟨v,e⟩

include h

lemma turn_box : String.Box (depth p K) d x.string (x.turn a v).string :=
  (x.perturb_box h f.native (f.inBox v)).string h f.native

lemma feels_turn (i : P.Panel) {r : ℝ} (hr : r ≤ L) :
    x.Feels i (depth p K (d (P.outIdx i) + r)) (x.turn a v).string
      (WittVector.teichmuller p (a i) • (fun j => v ⟨i,j⟩)) := by
  refine Framed.feels_perturb h f.native (f.inBox v) ?_
  cases i with
  | inl i => exact h.anti ((add_le_add le_rfl hr).trans (f.prev i))
  | inr _ => trivial

lemma short (hd : Native p d') (lo : d ≤ d') (hi : ∀ i, d' (P.outIdx i) ≤ d (P.outIdx i) + L) :
    String.Box (depth p K) d' x.string (x.turn a v).string ↔
      ∀ j, ‖WittVector.constantCoeff (v j)‖ ≤
        Real.exp (-(d' (P.outIdx j.1) - d (P.outIdx j.1))) := by
  have a (i) := sub_le_iff_le_add'.mpr (hi i)
  have e (i) := (f.feels_turn h x v i (a i)).close_short (f.norm i)
    (sub_nonneg.mpr (lo _)) (Contact.shallower (a i) (f.tag i))
  simp_rw [add_sub_cancel] at e
  constructor
  · rintro b ⟨i,j⟩; exact (e i).mp (b.post i) j
  · intro b
    exact String.box_of_post h hd (f.native.pos _) ((f.turn_box h x v).lat _)
      (fun i => (e i).mpr (fun j => b ⟨i,j⟩))

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.Tags
