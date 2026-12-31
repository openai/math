module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Sector
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Finite sectors of a single-slot branch

The close-pair test for palette descent over a fixed degree sector reduces
to remarkings in a compact set (independent of level) with pitch zero,
even under arbitrary base change of the testing field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

namespace Roster

variable (R : Roster) (a : ℕ)

@[expose]
public def border : Set R.JAll :=
  { j | ∀ i, (J.gauge (j i)).Bounded ↑(a+a : ℕ) ∧ R.pitch (j i) = 0 }

public lemma compact_border [R.Valid] : IsCompact (R.border a) :=
  isCompact_pi_infinite fun _ =>
    (J.compact_bounded ..).inter_right (isClosed_eq R.continuous_pitch continuous_const)

public lemma keystone_border (t) : (R.keystone t : Set _) ⊆ R.border a := by
  intro j hj i
  have u := J.congruence_le_unit (hj i trivial)
  exact ⟨(J.mem_unit.mp u).weaken (Int.natCast_nonneg _), R.pitch_unit _ u⟩

public lemma inv_border {j} (hj : j ∈ R.border a) : j⁻¹ ∈ R.border a := by
  intro i
  rw [Pi.inv_apply,map_inv,R.pitch_inv,(hj i).2,neg_zero]
  exact ⟨(hj i).1.inv,rfl⟩

public lemma mul_border {j k t} (hj : j ∈ R.keystone t) (hk : k ∈ R.border a) :
    j * k ∈ R.border a := by
  intro i
  have u := J.congruence_le_unit (hj i trivial)
  rw [Pi.mul_apply,map_mul,R.pitch_mul,(hk i).2,add_zero]
  exact ⟨(zero_add (↑(a+a : ℕ) : ℤ) ▸ (J.mem_unit.mp u).mul (hk i).1), R.pitch_unit _ u⟩

public lemma border_zero : R.border 0 = R.JBox := by
  ext j
  change (∀ i, (J.gauge (j i)).Bounded ↑(0+0 : ℕ) ∧ R.pitch (j i) = 0) ↔ _
  rw [add_zero,Nat.cast_zero]
  constructor
  · exact fun h i _ => J.mem_unit.mpr (h i).1
  · exact fun h i => ⟨J.mem_unit.mp (h i trivial), R.pitch_unit _ (h i trivial)⟩

public lemma div_border {j k : R.JAll}
    (hj : ∀ i, (J.gauge (j i)).Bounded a)
    (hk : ∀ i, (J.gauge (k i)).Bounded a)
    (e : ∀ i, R.pitch (j i) = R.pitch (k i)) :
    j * k⁻¹ ∈ R.border a := by
  intro i
  rw [Pi.mul_apply,Pi.inv_apply,R.pitch_mul,R.pitch_inv,e,add_neg_cancel,map_mul,map_inv,Nat.cast_add]
  exact ⟨(hj i).mul (hk i).inv,rfl⟩

end Roster

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]

namespace Badge

@[expose]
public def sector (b : Badge S A) (i : R.I) (t : PrimeSpectrum A) : ℤ :=
  R.indexEnd (point (b.pole.1 i) t)

public lemma sector_smul (b : Badge S A) (j : R.JAll) (i t) :
    (j • b).sector i t = b.sector i t + R.pitch (j i) := by
  rw [sector,sector,← R.indexEnd_translate,ptMap_point,b.pole_smul]
  rfl

public lemma sector_eq {b : Badge S A} {S' : Shape R} {b' : Badge S' A} {i}
    (e : b.g i = b'.g i) (t) :
    b.sector i t = b'.sector i t := by
  rw [sector,sector,pole_land,pole_land,
    R.indexEnd_point,R.indexEnd_point,
    Shape.Mark.land_tgt,Shape.Mark.land_tgt,e]

end Badge

namespace Eon.Valid

variable {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

@[expose]
public def stamp : h.piece i ⟶ S.pole i :=
  pb.fst .. ≫ pb.snd .. ≫ (marked.piece ..).ι

@[expose]
public def sector (x : (h.piece i).Pt) : ℤ :=
  R.indexEnd (ptMap (h.stamp i) x)

@[expose]
public def cellar (δ : ℤ) : Set (h.piece i).Pt :=
  { x | h.sector i x = δ }

public lemma cellar_clopen (δ) : IsClopen (h.cellar i δ) :=
  (isClopen_discrete ({δ} : Set ℤ)).preimage
    (R.continuous_indexEnd.comp (continuous_ptMap _))

public lemma cellar_stable (δ) : (h.ppAct i).gd.Stable (h.cellar i δ) := by
  intro u
  obtain ⟨K,_,_,_,_,d,rfl⟩ := pointPerfect R.p u
  simp only [cellar, Set.mem_ofPred_eq, sector, ptMap_point]
  rfl

public lemma sector_band (x) : h.sector i x ∈ R.band a := by
  obtain ⟨K,_,_,_,_,d,rfl⟩ := pointPerfect R.p x
  rw [sector,ptMap_point,R.indexEnd_point]
  exact R.indexLat_band d.1.1.1.2.2

variable {h i} in
public lemma Named.sector {b : Badge S A} {d : h.piece i A} (hd : h.Named i b d) (t) :
    h.sector i (point d t) = b.sector i t := by
  rw [Badge.sector, Valid.sector, ptMap_point, hd.pole]
  rfl

variable {h i} in
lemma Named.within {b : Badge S A} {d : h.piece i A} (hd : h.Named i b d) :
    Within a (b.pole.1 i).1.tgt (latSpace.std _ _ _ _) := by
  rw [hd.pole]
  exact d.1.1.1.2.2

variable [Subsingleton R.I] [S.SirenLaw]

public lemma prox_border (δ) : (h.detector i).Prox (h.cellar i δ) ⊆ R.border a := by
  rintro j ⟨A', hA, hf, b, d, d', hd, hd', t, e, e'⟩ y
  obtain rfl := Subsingleton.elim i y
  change h.Named i _ _ at hd hd'
  change h.sector i _ = δ at e e'
  rw [hd.sector] at e
  rw [hd'.sector, Badge.sector_smul, e] at e'
  refine ⟨?_, by omega⟩
  have : Nontrivial A' := hf.nontrivial
  have h1 := hd.within.map (latSpace.shrinkHom_translate (A := A') (j i))
  have h2 := hd'.within
  rw [b.pole_smul] at h2
  have hh : Within (a+a)
      ((latSpace.translate (j i)).app (latSpace.std _ _ _ A')) (latSpace.std _ _ _ _) :=
    h1.symm.trans h2
  rw [← Lats.pt_std, latSpace.translateCoords,Lats.within_pt] at hh
  exact (Gauge.bounded_laurent_map_iff (algebraMap R.k A').injective ..).mp
    ((Lats.within_ghost_iff ..).mp hh)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

