module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Canon
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.CRT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

/-- Lattice on xy from relaxing gluing; recover y by restriction. -/
def double (x y : P.T) := P.lat x ⊓ P.lat y

lemma lat_double (x y : P.T) : P.lat (x*y) ≤ P.double x y :=
  le_inf (P.lat_mono (dvd_mul_right ..)) (P.lat_mono (dvd_mul_left ..))

lemma on_double (x y : P.T) : P.On (x*y) (P.double x y) :=
  (P.on_lat _).mono (P.lat_double x y)


variable {P} {x y : P.T} {a b : P.F} {L M : P.Lattice}
namespace Fork

variable (h : P.Fork x y)
include h

lemma goes (ha : a ∈ P.lat x) : P.focusOn x y * a ∈ P.double x y :=
  ⟨(P.on_lat x).of_eq (by simp [h.focus]) ha,
    (P.on_lat y).of_zero (by simp [h.focus])⟩

/-- Projection to one component of the relaxed lattice
descends modulo the unrelaxed one; its kernel is the box cut. -/
lemma lands : P.focusOn x y * a ∈ P.lat (x*y) ↔ a ∈ P.cut x y := by
  rw [mem_lat,mem_cut]
  constructor
  · rintro ⟨t,e⟩
    have ey := P.atX_mono (dvd_mul_left y x) e.symm
    rw [map_mul,h.focus.2,zero_mul,P.atX_ι_zero h.right] at ey
    obtain ⟨t,rfl⟩ := ey
    exact ⟨t, by simpa only [map_mul,h.focus.1,one_mul]
      using P.atX_mono (dvd_mul_right x y) e⟩
  · rintro ⟨t,e⟩
    exact ⟨y*t,h.combine (by rw [map_mul,h.focus.1,one_mul,e])
      (by simp [h.focus,P.atX_self])⟩

lemma onto (ha : a ∈ P.double x y) :
    ∃ z ∈ P.lat x, a - P.focusOn x y * z ∈ P.lat (x*y) := by
  obtain ⟨t,e⟩ := P.mem_lat.mp ha.2
  refine ⟨a - P.ι t, sub_mem ha.1 (P.ι_lat _ _), P.mem_lat.mpr ⟨t, h.combine ?_ ?_⟩⟩
  · simp [h.focus]
  · rw [map_sub,map_mul,h.focus.2,zero_mul,sub_zero,e]

lemma rix_double :
    rix (P.lat (x*y)) (P.double x y) = mult x y := by
  rw [← P.rix_cut h.left]
  symm
  exact rix_via ((P.focusOn x y) • LinearMap.id)
    (fun _ _ => h.lands.symm) (fun _ => h.goes) (fun _ => h.onto)

/-- Gap equality is the criterion for joint lift of two inputs. -/
lemma joint :
    P.focusOn x y * a + P.focusOn y x * b ∈ P.lat (x*y) ↔
      ∃ z ∈ P.lat (x*y), P.atX x z = P.atX x a ∧ P.atX y z = P.atX y b := by
  constructor
  · exact fun e => ⟨_,e, by simp [h.focus,h.symm.focus]⟩
  · rintro ⟨z,g,l,r⟩
    exact (P.on_lat _).of_eq (h.combine (by simp [h.focus,h.symm.focus,l])
      (by simp [h.focus,h.symm.focus,r])) g

lemma rix_relax (k : P.lat y ≤ L) :
    rix (P.lat (x*y)) (P.lat x ⊓ L) = mult x y * rix (P.lat y) L := by
  have m := (P.on_lat y).mono k
  have i : rix (P.double x y) (P.lat x ⊓ L) = rix (P.lat y) L := by
    refine rix_via LinearMap.id
      (fun _ e => ⟨fun g => g.2,fun g => ⟨e.1,g⟩⟩) (fun _ e => e.2) ?_
    intro z hz
    obtain ⟨w,l,r⟩ := h.glue 0 z
    refine ⟨w, ⟨(P.on_lat _).of_eq l (zero_mem _), m.of_eq r hz⟩, (P.on_lat _).of_zero ?_⟩
    simp [r]
  rw [← i, ← h.rix_double]
  exact (rix_mul (P.lat_double x y) (inf_le_inf le_rfl k)).symm

end Fork

end OAI.NumberTheory.RankCircuits.WPrism
