module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFrob

/-! # Frobenius relabelling of jet isomorphisms -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E E' E'' : Type}
  {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]
  (d : ℤ) (σ : E ≃ E') {l : ℕ∞}

lemma Lats.SameJet.frob {L : Lats p n E R} {g g'}
    (h : L.SameJet l g g') :
    (L.frob d σ).SameJet l (Gauge.ghostFrob d σ g) (Gauge.ghostFrob d σ g') :=
  fun i => h.map (pfrobPow R p d) (σ.symm i)

lemma Lats.frob_refl (L : Lats p n E R) : L.frob 0 (Equiv.refl E) = L :=
  funext fun i => by
    change (L i).map (pfrobPow R p 0) = _
    rw [pfrobPow_zero, Lat.map_id]

lemma Lats.frob_trans (L : Lats p n E R) (d') (τ : E' ≃ E'') :
    L.frob (d'+d) (σ.trans τ) = (L.frob d σ).frob d' τ :=
  funext fun i => by
    change (L (σ.symm (τ.symm i))).map (pfrobPow R p (d'+d)) =
      ((_ : Lat p n R).map _).map _
    rw [pfrobPow_add, Lat.map_comp]

end


namespace isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}
  {E' E'' : Type} (d : ℤ) (σ : E ≃ E')

variable (p k n l) in
def F : isoJet p k n E l ⟶ isoJet p k n E' l :=
  lift (fun L g => pt l (L.frob d σ) (Gauge.ghostFrob d σ g))
    (fun φ L g => by rw [map_pt,Lats.map_frob,Gauge.map_ghostFrob])
    (fun h => pt_same (h.frob d σ))

@[simp] lemma F_pt [PerfectRing A p] (L : Lats p n E A) (g) :
    (F p k n l d σ).app (pt l L g) = pt l (L.frob d σ) (Gauge.ghostFrob d σ g) := by
  simp [F]

@[simp] lemma F_refl : F p k n l 0 (Equiv.refl E) = 𝟙 _ :=
  isoJet.hom_ext (by intros; simp [Gauge.ghostFrob_refl, Lats.frob_refl])

lemma F_trans (d') (τ : E' ≃ E'') :
    F p k n l (d'+d) (σ.trans τ) = F p k n l d σ ≫ F p k n l d' τ :=
  isoJet.hom_ext (by intros; simp [Gauge.ghostFrob_trans,Lats.frob_trans])


@[reassoc (attr := simp)] lemma F_symm :
    F p k n l d σ ≫ F p k n l (-d) σ.symm = 𝟙 _ := by
  rw [← F_trans]; simp

@[reassoc (attr := simp)] lemma symm_F :
    F p k n l (-d) σ.symm ≫ F p k n l d σ = 𝟙 _ := by
  rw [← F_trans]; simp

instance : IsIso (F p k n l d σ) := ⟨_, F_symm .., symm_F ..⟩

@[reassoc (attr := simp)] lemma F_src :
    F p k n l d σ ≫ src .. = src .. ≫ latSpace.F p k n d σ := by
  apply pi.hom_ext
  intro i
  apply isoJet.hom_ext
  intros
  simp only [Space.comp_app, F_pt, src_pt, latSpace.F_pt]

@[reassoc (attr := simp)] lemma F_tgt :
    F p k n l d σ ≫ tgt .. = tgt .. ≫ latSpace.F p k n d σ := by
  apply pi.hom_ext
  intro i
  apply isoJet.hom_ext
  intros
  simp only [Space.comp_app, F_pt, tgt_pt, latSpace.F_pt, Lats.frob_gauge]

@[reassoc (attr := simp)] lemma F_lower (h : m ≤ l) :
    F p k n l d σ ≫ lower h = lower h ≫ F p k n m d σ :=
  isoJet.hom_ext (by intros; simp)

end isoJet
end OAI.NumberTheory.Langlands.LatticeModifications
