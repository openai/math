module

import OAI.NumberTheory.Langlands.FRep.SimpleBase
public import OAI.NumberTheory.Langlands.FRep.Transport
public import OAI.NumberTheory.Langlands.Compatibility
public import OAI.NumberTheory.Langlands.Operations
public import OAI.NumberTheory.Langlands.CoreReciprocity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.CompanionsProof
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.RootsMap

/-!
# Sharing cuspidal constituents at a matrix model
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
  {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ}


variable [LocalWDData]

inductive Share (ι : QpBar p ≃+* ℂ) (κ : QpBar q ≃+* ℂ) :
    FRep (QpBar p) (AbsGal F) → FRep (QpBar q) (AbsGal F) → Prop where
  | zero : Share ι κ 0 0
  | cusp {X Y n} (σ : RealCusp F n) (w : ℤ) :
      IrredGeom n X → IrredGeom n Y → Reciprocal ι X σ → Reciprocal κ Y σ →
      AllPlaces ι X σ w → AllPlaces κ Y σ w → Share ι κ X Y
  | prod {X X' Y Y'} : Share ι κ X Y → Share ι κ X' Y' → Share ι κ (X.prod X') (Y.prod Y')
  | iso {X X' Y Y'} : Share ι κ X Y → X.Iso X' → Y.Iso Y' → Share ι κ X' Y'

/-- The last (cuspidal compatibility) clause of the common models theorem,
automatic for any matrix model. -/
class ModelSharing : Prop where
  share : ∀ {F : Type} [Field F] [NumberField F]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {j : AlgClosure ℚ →+* QpBar p}
    {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ}
    {E : IntermediateField ℚ (AlgClosure ℚ)}
    {K : Type} [NormedField K] {σ : E →+* K}
    (M : X.MatrixModel j E σ) (τ : K →+* QpBar q),
    Continuous τ → (∀ x : E, ι (j x) = κ (τ (σ x))) → Share ι κ X (M.generic.map τ)

omit [LocalWDData] in
theorem Reciprocal.transfer (c : X.Companions j Y j')
    (a : ∀ x, ι (j x) = κ (j' x))
    {n : ℕ} {σ : RealCusp F n} (h : Reciprocal ι X σ) :
    Reciprocal κ Y σ := by
  filter_upwards [c.roots,h] with v hr hv
  obtain ⟨u,e,e'⟩ := hr
  unfold FRep.aFrobRoots at e e'
  rw [hv, ← FRep.euler_map, ← FRep.euler_map, v.gFrob_eq,
    FRep.euler_eq, FRep.euler_eq, FRep.roots_inv, FRep.roots_inv,
    FRep.roots_map, FRep.roots_map, ← e, ← e']
  rw [Multiset.map_map (f := ⇑j), Multiset.map_map (f := ⇑j'),
    show ι.toRingHom ∘ j = κ.toRingHom ∘ j' from funext a]

variable [CompanionsTheorem] [CompanionsCompatibility] [CompanionsOperations] [GeoAPI]

theorem share (hp : ∀ n, 0 < n → Reciprocity F ι n) (hq : ∀ n, 0 < n → Reciprocity F κ n)
    (c : X.Companions j Y j') (a : ∀ x, ι (j x) = κ (j' x)) :
    Share ι κ X Y := by
  refine c.induction ?_ (fun _ _ => Share.prod) (fun u v h => h.iso u v)
  intro X Y c hz
  rcases hz with rfl | s
  · refine Share.zero.iso (.refl _) ((FRep.iso_zero_iff _).mpr ?_).symm
    rw [← c.dim,FRep.dim_zero]
  have x : IrredGeom X.dim X := ⟨s,c.left,rfl⟩
  have y : IrredGeom X.dim Y := ⟨c.simple.mp s,c.right,c.dim.symm⟩
  obtain ⟨σ,h⟩ := ((hp _ s.dim_pos).forward x).exists
  have g := h.transfer c a
  obtain ⟨w, hw⟩ := ((hp _ s.dim_pos).all_places x h).2
  obtain ⟨w', hw'⟩ := ((hq _ s.dim_pos).all_places y g).2
  have r : (w:ℚ) = w' := by rw [← hw.weight, ← hw'.weight, c.compatible.arithWeight]
  obtain rfl : w = w' := by exact_mod_cast r
  exact .cusp σ w x y h g hw hw'

theorem modelSharing
    (h : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (ι : QpBar p ≃+* ℂ) (n : ℕ), 0 < n → Reciprocity F ι n) :
    ModelSharing where
  share := by
    intro F _ _ p q _ _ X j ι κ E K _ σ M τ ht e
    let k := κ.symm.toRingHom.comp (ι.toRingHom.comp j)
    have c := M.compatible τ ht k fun x =>
      κ.injective ((e x).symm.trans (κ.apply_symm_apply _).symm)
    exact (share (h ι) (h κ) c (fun _ => (κ.apply_symm_apply _).symm)).iso
      (.refl _) (FRep.map_ofMatrix_iso ..).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep

/-- Polynomial formulation of the good-place condition. -/
theorem companions_iff [PeriodRings]
    {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)
    (Y : FRep (QpBar q) (AbsGal F)) (k : AlgClosure ℚ →+* QpBar q) :
    X.Companions j Y k ↔
      X.Geometric ∧ Y.Geometric ∧ X.Semisimple ∧ Y.Semisimple ∧
      ∀ᶠ v : FinPlace F in Filter.cofinite, ∃ P : Polynomial (AlgClosure ℚ),
        P.map j = X.charpoly v.aFrob ∧ P.map k = Y.charpoly v.aFrob := by
  constructor
  · intro h
    refine ⟨h.left,h.right,h.ss,h.ss',?_⟩
    filter_upwards [h.roots] with v hv
    obtain ⟨u,e,e'⟩ := hv
    unfold aFrobRoots at e e'
    rw [charpoly_eq,charpoly_eq,← e,← e']
    exact ⟨(u.map (Polynomial.X - Polynomial.C ·)).prod, by
      simp [Polynomial.map_multiset_prod, Multiset.map_map]⟩
  · rintro ⟨x,y,s,t,h⟩
    refine ⟨x,y,s,t,?_⟩
    filter_upwards [h] with v hv
    obtain ⟨P,e,e'⟩ := hv
    have sP : P.Splits := IsAlgClosed.splits _
    refine ⟨P.roots, ?_, ?_⟩
    · rw [aFrobRoots, roots, ← e, sP.roots_map]
    · rw [aFrobRoots, roots, ← e', sP.roots_map]

end OAI.NumberTheory.Langlands.FRep
