module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic
public import OAI.NumberTheory.Langlands.ED.Code.Surface

/-! Surface tapes: seeded construction, line restriction and mass. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {L : Type} [AddCommGroup L] [Phases]

/-- Pair of probes. -/
abbrev Axes (L : Type) := Fin 2 → L

def run (x : Axes L) (p : Dir) : L := ∑ i, p i • x i

namespace Badge

variable (b : Badge L)

def sweep (x : Axes L) := Matrix.of (fun i j => b.v (x j) i)

/-- Gram matrix of two probes. -/
def gram (x : Axes L) : Mat :=
  (b.sweep x)ᵀ * b.B * b.sweep x

lemma gram_symm (x) : (b.gram x).IsSymm := by
  simp [Matrix.IsSymm, gram, b.symm.eq, Matrix.mul_assoc]

lemma sweep_mul (x) (p) : b.sweep x *ᵥ p = b.v (run x p) := by
  ext i
  simp [sweep, mulVec, dotProduct, run, mul_comm]

lemma deg_gram (x p) : deg (b.gram x) p = b.q (run x p) := by
  rw [gram, deg_pull, sweep_mul, q]

def offset (x) (a : Plane) := mp (b.sweep x) *ᵥ a

lemma offset_add (x a t) : b.offset x (a+t) = b.offset x a + b.offset x t :=
  mulVec_add ..

lemma offset_along (x p a s) :
    b.offset x (along p a s) = b.path (run x p) (b.offset x a) s := by
  rw [offset, along_pull, sweep_mul]; rfl

def bow (x : Axes L) (z : b.Pts) : Plane :=
  (mp (b.sweep x))ᵀ *ᵥ (mp b.B *ᵥ z)

lemma bow_offset (x z a) : b.bow x (z + b.offset x a) =
    b.bow x z + mp (b.gram x) *ᵥ a := by
  rw [bow, bow, offset, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    gram, mp_mul, mp_mul, mp_transpose, mulVec_mulVec]

lemma twist_gram (x z p a) :
    twist (b.gram x) (b.bow x z) p a =
    b.tw (run x p) (z + b.offset x a) := by
  rw [gram, bow, twist_pull, b.sweep_mul, tw]
  simp only [twist, offset, mulVec_add, add_zero]
  rw [add_comm]

variable [Division] [TorsionData]

def skin (x) (D : Mat) (u : Plane) (z : b.Pts) :=
  viaGauge (fun t => b.c (z + b.offset x t))
    (multiCode (D + b.gram x) (u + b.bow x z))

lemma mem_skin {x D u z f} :
    f ∈ b.skin x D u z ↔
    ∀ p a, (fun s => f (along p a s)) ∈
      b.scroll (run x p) (deg D p) (twist D u p a) (z + b.offset x a) := by
  simp only [skin, mem_viaGauge, mem_multiCode, twist_add, deg_add, twist_gram,
    deg_gram, Pi.mul_apply, offset_along, mem_scroll]
  simp only [path, along, add_assoc]

variable [UnaryLaws]

def shell (x : Axes L) (D : Mat) (u : Plane) : Band Plane b.Ids where
  code r := b.skin x D u (origin r)
  adr s := redV (b.offset x s)
  finite := by
    classical
    let J i := Fin ((deg (D + b.gram x) (Pi.single i 1)).toNat + 1)
    choose t ht using fun i => distinct (J i)
    refine ⟨Finset.univ.image (fun j : ∀ i, J i => fun i => t i (j i)), ?_⟩
    intro r f hf hz
    rw [skin, mem_viaGauge] at hf
    have := multi_grid_zero hf ht (by intro i; simp only [J, Fintype.card_fin]; omega)
      (by intro j; rw [Pi.mul_apply, hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        zero_mul])
    exact funext fun s => (mul_eq_zero.mp (congrFun this s)).resolve_right (b.ne _)

/-- Positive range. -/
def Sunny (D : Mat) : Prop := D.IsSymm ∧ 0 < D.det ∧ 0 < D 0 0

lemma shell_rank [SurfaceLaws] {x D} (h : Sunny (D + b.gram x)) (u r) :
    Module.finrank K0 ((b.shell x D u).code r) = (D + b.gram x).det.toNat :=
  (finrank_viaGauge _ (fun _ => b.ne _) _).trans
    (SurfaceLaws.positive h.1 h.2.1 (p := Pi.single 0 1) (by simpa [deg] using h.2.2) _)

variable [PhaseLaws]

lemma shell_mem {x D u z f} :
    f ∈ (b.shell x D u).code (redV z) ↔ f ∈ b.skin x D u z := by
  simp only [shell, mem_skin, ← track_at, map_add, red_origin]

omit [UnaryLaws] [PhaseLaws] in
lemma skin_shift {x D u z f} (hf : f ∈ b.skin x D u z) (a) :
    (fun s => f (s+a)) ∈ b.skin x D (u + mp D *ᵥ a) (z + b.offset x a) := by
  rw [skin, mem_viaGauge] at hf ⊢
  rw [bow_offset, add_add_add_comm, ← add_mulVec, ← mp_add]
  simpa only [Pi.mul_def, offset_add, add_comm (b.offset _ _) (b.offset _ a),
    add_assoc] using multi_shift hf a

lemma skin_phase {x D u z f} (hf : f ∈ b.skin x D u z) {l} (hl : Periods l) :
    (fun s => pairing l s * f s) ∈ b.skin x D (u+l) z := by
  rw [skin, mem_viaGauge] at hf ⊢
  rw [add_right_comm]
  convert multi_phase hf hl using 1
  funext s
  simp only [Pi.mul_apply]
  ring




end Badge


variable {C : Ac.{0}} [Space C] [Abel C] {X : C} [Division] [TorsionData] [UnaryLaws]

namespace Tile

variable (t : Tile L X)

def canopy (x D u) := (t.badge.shell x D u).tape t.grid

lemma canopy_mass [SurfaceLaws] [Measured C] {x D}
    (h : Badge.Sunny (D + t.badge.gram x)) (u) :
    (t.canopy x D u).mass = (D + t.badge.gram x).det * len C X := by
  rw [canopy, Band.mass _ _ (t.badge.shell_rank h u)]
  congr 1; exact_mod_cast Int.toNat_of_nonneg h.2.1.le

variable [PhaseLaws] {x : Axes L} {D : Mat} {u : Plane} {f : Plane → El X}

lemma canopy_line (hf : f ∈ t.canopy x D u) (p a) :
    (fun s => f (along p a s)) ∈ t.roll (run x p) (deg D p) (twist D u p a) := by
  refine Band.reindex _ (redV (t.badge.offset x a)) ?_ ?_ hf
  · simp only [Badge.shell, Badge.offset_along, Badge.red_path, Badge.track, implies_true]
  · intro r w hw
    obtain ⟨z, rfl⟩ := redV_onto r
    rw [Badge.shell_mem, Badge.mem_skin] at hw
    rw [← map_add, Badge.track_at]
    exact hw p a

lemma canopy_shift (hf : f ∈ t.canopy x D u) (a) :
    (fun s => f (s+a)) ∈ t.canopy x D (u + mp D *ᵥ a) := by
  refine Band.reindex _ (redV (t.badge.offset x a)) ?_ ?_ hf
  · intro s
    simp only [Badge.shell, Badge.offset_add, map_add]
    exact add_comm ..
  · intro r w hw
    obtain ⟨z, rfl⟩ := redV_onto r
    rw [Badge.shell_mem] at hw
    rw [← map_add, Badge.shell_mem]
    exact t.badge.skin_shift hw a

lemma canopy_phase (hf : f ∈ t.canopy x D u) {l} (hl : Periods l) :
    (fun s => pairing l s • f s) ∈ t.canopy x D (u+l) :=
  Band.transfer id _ 0 (fun _ => (zero_add _).symm) (fun _ _ hw => by
    rw [add_zero]; exact t.badge.skin_phase hw hl) hf

end Tile


namespace Mosaic

variable (a : Mosaic L X)

def surface (x D u) := Tape.collect a.split (fun i => (a.tile i).canopy x D u)

lemma surface_mass [Measured C] [SurfaceLaws] {x D}
    (h : ∀ i, Badge.Sunny (D + (a.tile i).badge.gram x)) (u) :
    (a.surface x D u).mass =
      ∑ i, (D + (a.tile i).badge.gram x).det * len C (a.piece i) := by
  rw [surface, Tape.mass_collect]
  exact Finset.sum_congr rfl (fun i _ => (a.tile i).canopy_mass (h i) u)

lemma mem_surface {x D u f} : f ∈ a.surface x D u ↔
    ∀ i, (fun s => a.split.proj i (f s)) ∈ (a.tile i).canopy x D u :=
  Tape.mem_collect ..

variable [PhaseLaws] {x : Axes L} {D : Mat} {u : Plane} {f : Plane → El X}

lemma line (hf : f ∈ a.surface x D u) (p z) :
    (fun s => f (along p z s)) ∈ a.curve (run x p) (deg D p) (twist D u p z) :=
  a.mem_curve.mpr (fun i => (a.tile i).canopy_line (a.mem_surface.mp hf i) p z)

lemma surface_shift (hf : f ∈ a.surface x D u) (z) :
    (fun s => f (s+z)) ∈ a.surface x D (u + mp D *ᵥ z) :=
  a.mem_surface.mpr (fun i => (a.tile i).canopy_shift (a.mem_surface.mp hf i) z)

lemma surface_phase (hf : f ∈ a.surface x D u) {l} (hl : Periods l) :
    (fun s => pairing l s • f s) ∈ a.surface x D (u+l) :=
  a.mem_surface.mpr (by simp; exact fun i => (a.tile i).canopy_phase (a.mem_surface.mp hf i) hl)

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
