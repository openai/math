module

public import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Mass

/-! # Mass difference is locally constant -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p] {n : ℕ}
  {X : Space k} {A B : CommAlgCat.{0} k}
namespace lat

variable (p k n) in
lemma mass_exists :
    ∃ f : (lat p k n).Pt → ℤ, ∀ (K : Type) [Field K] [Algebra k K]
      [ZeroCast K p] [PerfectRing K p] (x : lat p k n (CommAlgCat.of k K)),
      f (point x ⊥) = (lattice x).mass :=
  valuesPerfect p _ (fun _ _ _ _ _ _ _ _ _ _ φ x => by
    rw [← map_lattice,Lat.mass_map])

variable (p k n) in
def mass : (lat p k n).Pt → ℤ := (mass_exists ..).choose

lemma mass_field {K : Type} [Field K] [Algebra k K]
    [ZeroCast K p] [PerfectRing K p] (L : Lat p n (CommAlgCat.of k K)) :
    mass p k n (point L.pt ⊥) = L.mass := by
  rw [mass,(mass_exists ..).choose_spec K,lattice_pt]

def weight [PerfectRing A p] (L : Lat p n A) (t : PrimeSpectrum A) : ℤ :=
  mass p k n (point L.pt t)

lemma weight_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    (L : Lat p n A) (t : PrimeSpectrum B) :
    weight L (primeMap φ t) = weight (L.map φ.hom.toRingHom) t := by
  rw [weight,weight,Lat.pt_map,point_map]

variable [PerfectRing A p]

lemma weight_shrink (L : Lat p n A) (i : ℤ) (t) :
    weight (shrinkBy i L) t = weight L t - i * n := by
  obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
  rw [weight_map,weight_map,weight,weight,mass_field,mass_field,
    Lat.map_shrink,Lat.mass_shrink]

lemma weight_mul (g h : MatUnit n (Ghost p A)) (t) :
    weight (Lat.ofFrame (g*h)) t = weight (Lat.ofFrame g) t + weight (Lat.ofFrame h) t := by
  obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
  simp only [weight_map]
  rw [weight,weight,weight,mass_field,mass_field,mass_field]
  simp [Lat.map_ofFrame,Lat.mass_mul]

private lemma weight_integral (g : MatUnit n (Ghost p A)) (x : WittVector p A)
    (e : g.val.det = algebraMap _ _ x) (t) (i : ℤ) :
    i ≤ - weight (Lat.ofFrame g) t ↔ ∀ j < i, (Laurent.of x).digit j ∈ t.asIdeal := by
  obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
  rw [weight_map,weight,mass_field,Lat.map_ofFrame,← WithTop.coe_le_coe,
    ← Lat.mass_ofFrame, Lat.detOrd]
  change _ ≤ Laurent.ord (Ghost.fieldEquiv p K (((Ghost.map φ.hom.toRingHom).mapMatrix _).det)) ↔ _
  rw [← RingHom.map_det,e,Ghost.map_witt,Ghost.fieldEquiv_witt,
    ← Laurent.map_of,Laurent.le_ord_iff]
  simp only [Laurent.Fil,Laurent.digit_map]
  rfl

private lemma framed (g h : MatUnit n (Ghost p A)) (l : Lat.ofFrame g ≤ Lat.ofFrame h)
    (i : ℤ) : IsOpen {t | weight (Lat.ofFrame h) t - weight (Lat.ofFrame g) t < i} := by
  obtain ⟨D,e⟩ := Columns.span_le_iff (A := WittVector p A) (g := h) (g' := g) |>.mp l
  let k' := h⁻¹ * g
  have ek : k'.val.det = algebraMap _ _ D.det := by
    rw [show k'.val = (algebraMap _ _).mapMatrix D from ?_, ← RingHom.map_det]
    unfold k'
    rw [Units.val_mul, ← e]
    exact Units.inv_mul_cancel_left ..
  let S := Set.range fun j : Set.Iio i => (Laurent.of D.det).digit j
  suffices {t | weight (Lat.ofFrame h) t - weight (Lat.ofFrame g) t < i} =
      (PrimeSpectrum.zeroLocus S)ᶜ from
    this.symm ▸ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  ext t
  rw [Set.mem_ofPred,← not_le,show g = h * k' by unfold k'; simp,
    weight_mul,sub_add_eq_sub_sub,sub_self,zero_sub,weight_integral k' D.det ek]
  simp [PrimeSpectrum.mem_zeroLocus,S,Set.subset_def]

private lemma open_le {L M : Lat p n A} (h : L ≤ M) (i : ℤ) :
    IsOpen {t | weight M t - weight L t < i} := by
  let S := {t | weight M t - weight L t < i}
  refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
  obtain ⟨a,ha,e⟩ := LatGlue.locally_lattice L t
  obtain ⟨b,hb,e'⟩ := LatGlue.locally_lattice M t
  let φ := toAway (a*b)
  let f := primeMap φ
  obtain ⟨u,rfl⟩ := exists_primeMap_toAway (t.isPrime.mul_notMem ha hb)
  refine ⟨f '' (f ⁻¹' S), Set.image_preimage_subset _ _,
    (isOpenEmbedding_primeMap_toAway _).isOpenMap _ ?_, ⟨u, ht,rfl⟩⟩
  have hab : IsUnit (φ a * φ b) :=
    (map_mul φ.hom a b) ▸ isUnit_toAway _
  rw [(Commute.all ..).isUnit_mul_iff] at hab
  obtain ⟨g,eg⟩ := e φ hab.1
  obtain ⟨g',eg'⟩ := e' φ hab.2
  rw [show LatGlue.lattice g = Lat.ofFrame g from (Lat.ofFrame_eq g).symm] at eg
  rw [show LatGlue.lattice g' = Lat.ofFrame g' from (Lat.ofFrame_eq g').symm] at eg'
  change IsOpen {t | weight _ (primeMap φ t) - weight _ (primeMap φ t) < _}
  simp_rw [weight_map,eg,eg']
  exact framed _ _ (eg ▸ eg' ▸ Lat.map_mono _ h) _

private lemma open_lt {L M : Lat p n A} (h : Commens L M) (i : ℤ) :
    IsOpen {t | weight L t - weight M t < i} := by
  obtain ⟨d,_,h⟩ := h
  convert open_le h (i + d*n) using 1
  ext t
  simp only [Set.mem_ofPred,weight_shrink]
  omega

lemma Close.mass_lt {f g : X ⟶ lat p k n} (h : Close f g) (i : ℤ) :
    IsOpen {t | mass p k n (ptMap f t) - mass p k n (ptMap g t) < i} := by
  apply pt_isOpen_perfect p
  intro A _ x
  convert open_lt (h.lattice x) i using 1
  ext t; simp [weight, pt_lattice]

lemma Close.mass_lc {f g : X ⟶ lat p k n} (h : Close f g) :
    IsLocallyConstant (fun t => mass p k n (ptMap f t) - mass p k n (ptMap g t)) := by
  intro S
  refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
  let a := mass p k n (ptMap f t) - mass p k n (ptMap g t)
  refine ⟨_, ?_, (h.mass_lt (a+1)).inter (h.symm.mass_lt (-a+1)), ?_⟩
  · intro u hu
    simp only [Set.mem_inter_iff,Set.mem_ofPred] at hu
    rw [Set.mem_preimage, show mass p k n (ptMap f u) - mass p k n (ptMap g u) = a by omega]
    exact ht
  · simp only [Set.mem_inter_iff,Set.mem_ofPred]
    unfold a; omega

end lat
end OAI.NumberTheory.Langlands.LatticeModifications
