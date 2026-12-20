module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Mesh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

open Real
variable {p : Nat.Primes}

namespace Mesh
variable (g : Mesh p)

def At (I : Band) (i : g.Tile) (j : ℤ) := (g.layer i j).Inside I

variable {g} {I L : Band} {i : g.Tile} {j k : ℤ}

lemma At.left (h : g.At I i j) : I.a < rho p j * (g.cell i).a :=
  Band.a_scale _ (rho_pos ..) ▸ h.1

lemma At.right (h : g.At I i j) : rho p j * (g.cell i).b < I.b :=
  Band.b_scale _ (rho_pos ..) ▸ h.2

lemma At.sep (h : g.At I i j) (h' : g.At L i k) (b : I.b ≤ L.a) : j < k := by
  apply (rho_strict p).lt_iff_lt.mp
  apply lt_of_mul_lt_mul_right _ (g.cell i).pos.le
  exact lt_trans (mul_lt_mul_of_pos_left (g.cell i).lt (rho_pos ..))
    (h.right.trans (b.trans_lt h'.left))

lemma at_scale (g : Mesh p) (I i j k) :
    g.At (I.scale (rho p k)) i (j+k) ↔ g.At I i j := by
  rw [At, layer, add_comm, rho_add, Band.scale_mul _ (rho_pos ..) (rho_pos ..),
    Band.scale_inside_scale (rho_pos ..)]
  rfl

lemma At.unique (h : g.At I i j) (h' : g.At I i k) (s : Slim p I) : j = k := by
  have sep : I.b ≤ (I.scale (rho p 1)).a := by rw [Band.a_scale _ (rho_pos ..),rho_one]; exact s
  have := h.sep ((g.at_scale ..).mpr h') sep
  have := h'.sep ((g.at_scale ..).mpr h) sep
  omega


lemma At.mono (h : g.At I i j) (b : I ⊆ L) : g.At L i j :=
  Band.Inside.trans_superset h b

lemma At.bound (h : g.At I i j) (b : I.b ≤ rho p k) : j ≤ k :=
  (rho_strict p).le_iff_le.mp ((le_mul_of_one_le_right (rho_pos ..).le
    ((g.cell_a i).trans (g.cell i).lt.le)).trans (h.right.le.trans b))

variable (g)

open Classical in
def active (I : Band) : Finset g.Tile :=
  Finset.univ.filter (fun i => ∃ j, g.At I i j)

lemma mem_active : i ∈ g.active I ↔ ∃ j, g.At I i j := by simp [active]

def lap (I : Band) (i : g.Tile) : ℤ := Classical.epsilon (g.At I i)

variable {g}

lemma lap_at (h : i ∈ g.active I) : g.At I i (g.lap I i) :=
  Classical.epsilon_spec (g.mem_active.mp h)

lemma At.active (h : g.At I i j) : i ∈ g.active I := g.mem_active.mpr ⟨_,h⟩

lemma At.lap (h : g.At I i j) (s : Slim p I) : g.lap I i = j :=
  (lap_at h.active).unique h s

variable (g)
lemma active_mono (b : I ⊆ L) : g.active I ⊆ g.active L :=
  fun _ h => ((lap_at h).mono b).active

lemma active_scale (I k) : g.active (I.scale (rho p k)) = g.active I := by
  ext i; rw [mem_active,mem_active]
  exact ⟨fun ⟨j,h⟩ => ⟨j-k,(g.at_scale _ _ _ k).mp (by rwa [sub_add_cancel])⟩,
    fun ⟨_,h⟩ => ⟨_,(g.at_scale ..).mpr h⟩⟩

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
