module

public import OAI.NumberTheory.Langlands.Witt.MFZPow
public import OAI.NumberTheory.Langlands.LatticeModifications.Mer
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Vertex

/-!
# Meromorphic frame shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable (σ : E ≃ E) (i : ℤ)

namespace Tag

lemma mer_F (t : Tag p K) : (WB.frob ^ i) t.mer = (t.F i).mer :=
  WB.frob_zpow_of i _

lemma merZ_F (t : Tag p K) :
    Units.map (MF.frob ^ i).toRingHom.toMonoidHom t.merZ = (t.F i).merZ :=
  Units.ext ((MF.frob_zpow_ofWB _ _).trans (congrArg _ (mer_F i t)))

end Tag

namespace Gauge

def merF : Gauge n E M →* Gauge n E M := shiftMap σ (MF.frob ^ i).toRingHom

def intF : Gauge n E R →* Gauge n E R := shiftMap σ (Frame.frob ^ i).toRingHom

def wbF : Gauge n E B →* Gauge n E B := shiftMap σ (WB.frob ^ i).toRingHom

lemma merF_of (x : Gauge n E R) :
    merF σ i (map MF.of x) = map MF.of (intF σ i x) := by
  ext; exact MF.frob_zpow_of ..

lemma merF_ofWB (x : Gauge n E B) :
    merF σ i (map MF.ofWB x) = map MF.ofWB (wbF σ i x) := by
  ext; exact MF.frob_zpow_ofWB ..

lemma map_merF {L : Type} [NormedCommRing L] [IsUltrametricDist L] [NormOneClass L]
    [NormPowClass L] [CharP L p] [PerfectRing L p]
    (f : K →+* L) (hf) (x : Gauge n E M) :
    map (MF.map p f hf) (merF σ i x) = merF σ i (map (MF.map p f hf) x) := by
  ext; exact MF.map_frob_zpow ..

lemma Pole.merF {b} {x : Gauge n E M} (hx : x.Pole b) :
    Pole (merF σ i x) ((p : ℝ)^i * b) := by
  have hp : 0 ≤ (p : ℝ)^i := by positivity
  have key (x : Gauge n E M) (h : (matrix x).Pole b) :
      (matrix (Gauge.merF σ i x)).Pole ((p : ℝ)^i * b) := by
    intro e j k
    change ‖(MF.frob ^ i) (matrix x (σ.symm e) j k)‖ ≤ _
    rw [MF.norm_frob_zpow,mul_comm,Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) (h ..) hp
  exact ⟨key _ hx.1, by rw [← map_inv]; exact key _ hx.2⟩

lemma Balanced.merF {x : Gauge n E M} (hx : x.Balanced) :
    Balanced (merF σ i x) := by
  have key (x : Gauge n E M) (e : E) (h : ‖(matrix x (σ.symm e)).det‖ ≤ 1) :
      ‖(matrix (Gauge.merF σ i x) e).det‖ ≤ 1 := by
    rw [Gauge.merF, matrix_shiftMap, MatFamily.shiftMap_apply, ← RingHom.map_det]
    change ‖(MF.frob ^ i) _‖ ≤ 1
    rw [MF.norm_frob_zpow]
    exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
  exact ⟨fun _ => key _ _ (hx.1 _), by rw [← map_inv]; exact fun _ => key _ _ (hx.2 _)⟩

lemma Clean.merF {b} {x : Gauge n E M} (hx : x.Clean b) :
    Clean (merF σ i x) ((p : ℝ)^i * b) :=
  ⟨hx.balanced.merF .., hx.pole.merF ..⟩

lemma merF_diag (s : Step n E) (t : Tag p K) :
    merF σ i (s.diag t.merZ) = (s.map σ).diag (t.F i).merZ := by
  rw [merF, Step.shift_diag, Tag.merZ_F]

lemma intF_diag (s : Step n E) (t : Tag p K) :
    intF σ i (s.diag t.z) = (s.map σ).diag (t.F i).z := by
  rw [intF, Step.shift_diag, Tag.F_z]

end Gauge

namespace Coset

def merF : Coset n E A R → Coset n E A R :=
  shiftMap σ (Witt.frob ^ i).toRingHom (Frame.frob ^ i).toRingHom (Frame.frob_zpow_algebraMap i)

lemma merF_mk (x : Gauge n E R) :
    merF σ i (mk A x) = mk A (Gauge.intF σ i x) := rfl

lemma merF_mk_mer {f : Gauge n E M} {X : Coset n E A R} (hf : mk B f = toMer X) :
    mk B (Gauge.merF σ i f) = toMer (merF σ i X) := by
  obtain ⟨x,rfl⟩ := mk_surjective X
  rw [merF_mk,toMer_mk, ← Gauge.merF_of]
  exact congrArg (shiftMap σ (WB.frob ^ i).toRingHom
    (MF.frob ^ i).toRingHom (MF.frob_zpow_ofWB i)) hf

end Coset

lemma Step.Modifies.merF {s : Step n E} {t : Tag p K} {X Y : Coset n E A R}
    (h : s.Modifies t.z X Y) :
    (s.map σ).Modifies (t.F i).z (X.merF σ i) (Y.merF σ i) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨Gauge.intF σ i x,rfl, by rw [Coset.merF_mk, map_mul, Gauge.intF_diag]⟩

end OAI.NumberTheory.Langlands.LatticeModifications
