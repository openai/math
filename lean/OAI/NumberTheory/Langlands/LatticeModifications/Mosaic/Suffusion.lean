module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Sound
import OAI.NumberTheory.Langlands.AG.PennonPatch
import OAI.NumberTheory.Langlands.AG.QC.Sec.PatchSec
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.Dense

/-!
# The sound region is closed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open IsLocalRing QC Pennon
variable [Finite E] [Grass.API] (a : Mosaic w)

omit [PerfectRing k p] [Grass.API] in
private lemma specialization_residue [PerfectRing A p] [IsLocalRing A] (x : X A) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p)
      (φ : A ⟶ B), Function.Surjective φ.hom.toRingHom ∧
      ∃ t, point (X.map φ x) t = point x (closedPoint A) ∧ Subsingleton (PrimeSpectrum B)
        ∧ IsReduced B := by
  let B := CommAlgCat.of k (ResidueField A)
  let φ : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (ResidueField A))
  have hs : Function.Surjective φ.hom.toRingHom := residue_surjective
  have : Nontrivial B := inferInstanceAs (Nontrivial (ResidueField A))
  have : IsReduced B := inferInstanceAs (IsReduced (ResidueField A))
  refine ⟨B,?_,φ,hs,(⊥ : PrimeSpectrum (ResidueField A)),?_,
    inferInstanceAs (Subsingleton (PrimeSpectrum (ResidueField A))),this⟩
  · have := commAlg_zeroCast p B
    have := ZeroCast.charP B p
    apply PerfectRing.ofSurjective
    intro y
    obtain ⟨y,rfl⟩ := hs y
    obtain ⟨z,he⟩ := (pfrobEquiv A p).surjective y
    exact ⟨φ.hom.toRingHom z, (map_pow _ z p).symm.trans (congrArg φ.hom.toRingHom he)⟩
  · rw [point_map]
    exact congrArg (point x) (PrimeSpectrum.ext (ker_residue))

private lemma deepen [IsLocalRing A] [IsDomain A] [PerfectRing A p] [PerfectRing B p]
    {x : a.bearings p k A} {y : a.bearings p k B}
    (φ : A ⟶ B) (h : (a.bearings p k).map φ x = y)
    (hs : Function.Surjective φ.hom.toRingHom) (hy : a.Hits y.1)
    (ha : ∃ u : x.2.sub, u.val = (a.heading p k).eval x.1)
    (hne : (a.heading p k).eval x.1 ≠ 0) (q) :
    point y q ∈ a.within p k := by
  obtain ⟨u,e⟩ := ha
  have rz : (sheet (a.sextant p k)).map φ h u = 0 :=
    Subtype.ext (show (a.sextant p k).map φ (base h) u.val = 0 from by
      rw [e,(a.heading p k).naturality φ (base h),(a.hits_iff_heading _).mp hy])
  obtain ⟨f⟩ := Line.Frame.nonempty (flag (a.sextant p k)) x
  have fx : f.coeff u ≠ 0 := fun hc =>
    hne (e.symm.trans (congrArg Subtype.val
      (f.coeff_injective (hc.trans f.coeff_zero.symm))))
  have fz : φ (f.coeff u) = 0 := by
    erw [← Line.Frame.coeff_map f φ h]
    exact (congrArg (f.map φ h).coeff rz).trans (f.map φ h).coeff_zero
  have low : a.Low y.1 (f.map φ h).vec.val := by
    rw [Line.Frame.vec_map]
    exact a.low_specialize φ (base h) hs (f.coeff u) (IsRegular.of_ne_zero fx) fz
      f.vec.val ((congrArg Subtype.val (f.coeff_smul_vec u)).trans e)
  let z : a.inset p k B := ⟨⟨y.1,hy⟩,y.2⟩
  obtain ⟨v,hv⟩ := (a.low_iff_plumb z.1 _).mp low
  refine ⟨point z q,(a.temper p k).le z (fun s => ⟨(f.map φ h).coeff s • v,?_⟩) q,ptMap_point ..⟩
  rw [QC.Hom.app_smul,hv]
  exact congrArg Subtype.val ((f.map φ h).coeff_smul_vec s)

variable (p k)

lemma sound_closed : IsClosed (a.sound p k) := by
  have hu := (a.sextant_bundle p k).pull (a.overChart p k)
  apply closed_of_perfect_local p
  · exact fun _ x =>
      (PatchClosed.of_closed ((a.aligned p k).closed.preimage (continuous_point _))).inter
      (((a.soundingSection p k).patch_nonvanishing hu x).union
        (.of_closed ((a.within_closed p k).preimage (continuous_point _))))
  intro A _ _ _ x hx
  have sp (q) : point x ⊥ ⤳ point x q :=
    ((PrimeSpectrum.le_iff_specializes ..).mp bot_le).map (continuous_point _)
  have al (q) := (sp q).mem_closed (a.aligned p k).closed hx.1
  refine ⟨al _,?_⟩
  rcases hx.2 with hn|hw
  · by_cases h : point x (closedPoint A) ∈ (a.soundingSection p k).nonvanishing
    · exact Or.inl h
    right
    obtain ⟨B,_,φ,hs,t,et,_,_⟩ := specialization_residue (p := p) x
    have hz := (a.soundingSection p k).eval_zero_of_fiber hu ((a.bearings p k).map φ x)
      (fun q => by rw [Subsingleton.elim q t,et,Sec.zeroSet_eq]; exact h)
    rw [← et]
    exact deepen a φ rfl hs ((a.hits_iff_heading _).mpr hz)
      ((a.aligned p k).iff x al)
      (fun e => (a.soundingSection p k).zeroSet_subset
        ((a.soundingSection p k).mem_zeroSet (x := x) e _) hn) t
  · exact Or.inr ((sp _).mem_closed (a.within_closed p k) hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
