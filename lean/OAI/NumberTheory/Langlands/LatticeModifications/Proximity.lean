module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
public import OAI.NumberTheory.Langlands.LatticeModifications.Trail
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion

/-! # Proximity via the branch key -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt Space

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}

section
variable {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]

lemma Lats.sameJet_ghost_iff (g : Gauge n E (Laurent p k)) (t : ℕ) :
    SameJet t (std p n E k) g.ghost 1 ↔ g.Bounded 0 ∧ g.Near t := by
  have fil (e : E) (d : ℤ) := Lat.matrix_fil_iff ((g e).val - 1) d
  simp only [← Lat.mem_shrink] at fil
  simp only [map_sub,map_one, Matrix.sub_mulVec] at fil
  have b := within_ghost_iff g 0
  simp at b
  rw [← b]
  constructor
  · intro h
    refine ⟨by simpa using h.tgt, fun e => (fil e _).mpr ?_⟩
    have s := (h e).sub t le_rfl
    rw [(h e).tgt] at s
    rw [show (1 : Gauge n E (Ghost p k)) e = 1 from rfl, Lat.gauge_one] at s
    exact s
  · rintro ⟨h,f⟩ e
    refine ⟨?_,fun m hm => ?_⟩
    · rw [show (1 : Gauge n E (Ghost p k)) e = 1 from rfl, Lat.gauge_one]
      exact congrFun h e
    · rw [show Lat.gauge .. = _ from congrFun h e]
      exact (fil e _).mp (f.weaken (Int.ofNat_le.mpr (Nat.cast_le.mp hm)) e)

lemma J.map_mem_congruence_iff {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
    {σ : Equiv.Perm E} (j : J p k n σ) (t : ℕ)
    {f : k →+* R} (hf : Function.Injective f) :
    j.map f ∈ congruence p R n σ t ↔ j ∈ congruence p k n σ t := by
  have fil (d : ℤ) (x : MatFamily n E (Laurent p k)) :
      (MatFamily.map (Laurent.map f) x).Fil d ↔ x.Fil d :=
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      Laurent.fil_map_iff hf
  simp only [mem_congruence, mem_unit, Gauge.Bounded, Gauge.Near,
    show (j.map f).gauge = Gauge.map (Laurent.map f) j.gauge from rfl,
    ← map_inv, Gauge.matrix_map, fil]
  rw [← fil t, map_sub,map_one]

lemma latSpace.sameJet_point_iff [Finite E] {σ : Equiv.Perm E}
    (j : J p k n σ) (t : ℕ) (A : CommAlgCat.{0} k) [PerfectRing A p] [FaithfulSMul k A] :
    SameJet t (std p n E A) (J.point A j) 1 ↔ j ∈ J.congruence p k n σ t := by
  rw [J.point_eq, ← Lats.pt_std, ← map_one ghostGauge.pt, sameJet_pt]
  rw [← j.map_mem_congruence_iff t (FaithfulSMul.algebraMap_injective k A),
      J.mem_congruence, J.mem_unit]
  exact Lats.sameJet_ghost_iff (j.map (algebraMap k A)).gauge t

namespace uBranch
open isoJet latSpace

variable [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
    {A : CommAlgCat.{0} k}
    {a : ℕ} {q t l : ℕ∞}
    {d d' : dataSpace p k σ w t l A}

lemma Witness.proximity {x x' b b'}
    (h : Witness d x b) (h' : Witness d' x' b')
    (ek : d.2.2 = d'.2.2)
    (hd : (marked.piece p k σ w a).mem d.2.1) (e : q + a + a ≤ t) :
    SameJet q d.1.base x x' := by
  have w := h.key_bound hd
  rw [h.key, tgt_ofGauge] at w
  rw [h.key,h'.key] at ek
  simpa using! (SameJet.inv ek).nearby w.symm e

lemma Witness.ext {x x' b b'}
    (h : Witness d x b) (h' : Witness d' x' b')
    (r : MarkRange w a t l) (hd : (marked.piece p k σ w a).mem d.2.1)
    (ea : d.1 = d'.1) (ek : d.2.2 = d'.2.2) :
    d = d' := by
  have ej := (h.proximity h' ek hd r.span).F 1 σ
  let l₀ := (w.length : ℕ∞) + w.length
  have ac (x : ghostGauge p k n E A) :=
    transport_ofGauge (c := d.1.path) (l := l₀)
      ((latSpace.F p k n 1 σ).app d.1.base) (fx σ x)
      (canTransport (by rw [src_ofGauge, d.1.src]) le_rfl)
  refine Prod.ext ea (Prod.ext (Subtype.ext ?_) ek)
  rw [h.path,h'.path, ← ea, ← ac, ← ac]
  simp only [fx]
  rw [latSpace.SameJet] at ej
  simp only [l₀, ej]

lemma ext_of_bounded
    (r : MarkRange w a t l) {d d' : uBranch p k σ w t l A}
    (hd : (marked.piece p k σ w a).mem ((result ..).app d))
    (ea : (atlas ..).app d = (atlas ..).app d')
    (ek : (key ..).app d = (key ..).app d') :
    d = d' := by
  refine Subtype.ext (ZariskiSep.eq_of_locEq
    (((locally_witness d.property).and (locally_witness d'.property)).mono ?_))
  rintro B φ ⟨⟨_,_,h⟩,⟨_,_,h'⟩⟩
  exact h.ext h' r ((marked.piece ..).map φ hd)
    (congrArg ((uAtlas ..).map φ) ea) (congrArg ((isoJet ..).map φ) ek)

variable (t l)

abbrev shed (d : uBranch p k σ w ⊤ ⊤ A) : uBranch p k σ w t l A :=
  (lower p k σ w le_top le_top).app d

lemma shed_key (d : uBranch p k σ w ⊤ ⊤ A) :
    (key ..).app (shed t l d) =
      ofGauge t (latSpace.std p n E A) ((fullMarker ..).app d)⁻¹ := by
  change (isoJet.lower le_top).app d.val.2.2 = _
  rw [(full_witness d).key,lower_ofGauge]

variable {t l}

lemma proximity {d d' : uBranch p k σ w ⊤ ⊤ A}
    (hd : (marked.piece p k σ w a).mem ((result ..).app d))
    (hh : shed t l d = shed t l d') (e : q + a + a ≤ t) :
    SameJet q ((atlas ..).app d).base
      ((fullMarker ..).app d) ((fullMarker ..).app d') := by
  have ek := congrArg (key ..).app hh
  rw [shed_key,shed_key] at ek
  have w := (full_witness d).key_bound hd
  rw [(full_witness d).key, tgt_ofGauge] at w
  simpa using! (SameJet.inv ek).nearby w.symm e

lemma shed_eq_iff {t : ℕ} [PerfectRing A p] [FaithfulSMul k A]
    {d d' : uBranch p k σ w ⊤ ⊤ A}
    (r : MarkRange w a t l)
    (hd : (marked.piece p k σ w a).mem ((result ..).app d))
    (ea : (atlas ..).app d = (atlas ..).app d')
    (j : J p k n σ)
    (em : (fullMarker ..).app d' = J.point A j * (fullMarker ..).app d) :
    shed t l d = shed t l d' ↔ j ∈ J.congruence p k n σ t := by
  have ea' : (atlas ..).app (shed t l d) = (atlas ..).app (shed t l d') :=
    congrArg (returnLeg.lower _ _ _ (le_top : l ≤ _)).app ea
  rw [show _ ↔ _ from Iff.intro (congrArg (key ..).app)
    (ext_of_bounded r hd ea'), shed_key,shed_key,
    ← sameJet_point_iff j t A, ← latSpace.SameJet]
  constructor
  · intro h
    have := h.mul (.refl _ _ ((fullMarker ..).app d'))
    rw [mul_inv_cancel, em,mul_assoc,mul_inv_cancel,mul_one] at this
    exact this
  · intro h
    simpa [em] using h.mul (.refl _ _ ((fullMarker ..).app d')⁻¹)

end uBranch
end
end OAI.NumberTheory.Langlands.LatticeModifications

