module
public import OAI.NumberTheory.RankCircuits.Flags.Round

/-!
# Uniform meshes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth
set_option synthInstance.maxSize 4096

variable {G : Scale}

/-- Inclusive endpoints and widths in [d,e]. -/
structure HasMesh (s : Grain G) (a b d e : ℝˢ) : Prop where
  lo : s.lo = a
  hi : s.hi = b
  lower (i) : d ≤ s.width i
  fine : s.Fine e

theorem HasMesh.upper {s : Grain G} {a b d e} (h : s.HasMesh a b d e) (i) :
    s.width i ≤ e := h.fine.2 i

/-- n equal steps of signed width r. -/
@[internal] def linePoints (a r : ℝˢ) (n : ℕˢ) : HFinset ℝˢ :=
  ★((Finset.range (n+1)).image (fun i : ℕ => a + i * r))

theorem linePoints_mem {a r x n} :
    x ∈ linePoints a r n ↔ ∃ i : ℕˢ, i ≤ n ∧ a + (i : ℝˢ)*r = x := by
  standardize; simp

theorem linePoints_card (a r : ℝˢ) (n : ℕˢ) :
    (HFinset.card (linePoints a r n) : ℝˢ) ≤ (n : ℝˢ)+1 := by
  standardize; exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))

def line (G : Scale) (a r : ℝˢ) (n : ℕˢ)
    (ma : G.Mod a := by score_mod) (mr : G.Mod r := by score_mod)
    (mn : G.Mod n := by score_mod) : Grain G where
  points := linePoints a r n
  nonempty := ⟨_,linePoints_mem.mpr ⟨n,le_rfl,rfl⟩⟩
  light := ⟨by trop [linePoints_card a r n]⟩
  mod := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := linePoints_mem.mp hx
    have : (i : ℝˢ) ≤ n := by exact_mod_cast h
    trop

@[legal] theorem legal_line : Legal (@line G) := by unfold line; legal

variable {s : Grain G} {a r : ℝˢ} {n : ℕˢ}

theorem line_mem {ma mr mn x} :
    x ∈ line G a r n ma mr mn ↔ ∃ i : ℕˢ, i ≤ n ∧ a + (i : ℝˢ)*r = x :=
  linePoints_mem

theorem line_card {ma mr mn} :
    ((line G a r n ma mr mn).card : ℝˢ) ≤ (n : ℝˢ)+1 := by
  rw [card,index,HFinset.hcard_sub]; exact linePoints_card ..

theorem line_mesh {ma mr mn} (hr : 0 ≤ r) :
    (line G a r n ma mr mn).HasMesh a (a + (n : ℝˢ) * r) r r := by
  set s := line G a r n ma mr mn
  have hw (c : s.cell) : s.width c = r := by
    obtain ⟨i,_,ei⟩ := line_mem.mp (s.left_mem c)
    obtain ⟨j,hj,ej⟩ := line_mem.mp (s.right_mem c)
    have t : 0 < ((j : ℝˢ)-i)*r := by
      rw [sub_mul,sub_pos]
      simpa using (ei.trans_lt (s.left_lt_right c)).trans_eq ej.symm
    have h : (i : ℝˢ) < j ∧ 0 < r := by trop only [t,hr]
    have u : i+1 ≤ j := by
      standardize with h; exact_mod_cast h.1
    have v : ((i+1 : ℕˢ) : ℝˢ) ≤ j := by exact_mod_cast u
    have w : a + ((i+1 : ℕˢ) : ℝˢ) * r ∈ s :=
      line_mem.mpr ⟨_,u.trans hj,rfl⟩
    push_cast at v w
    unfold width; cash [right_le (i := c) w (by cash)]
  refine ⟨?_,?_,fun c => (hw c).ge,hr,fun c => (hw c).le⟩
  · refine le_antisymm (lo_le (line_mem.mpr ⟨0,by standardize; simp, by simp⟩)) ?_
    obtain ⟨i,_,ei⟩ := line_mem.mp s.lo_mem
    trop
  · refine le_antisymm ?_ (le_hi (line_mem.mpr ⟨n,le_rfl,rfl⟩))
    obtain ⟨i,u,ei⟩ := line_mem.mp s.hi_mem
    have v : (i : ℝˢ) ≤ n := by exact_mod_cast u
    cash

/-- n equal intervals between a and b (or just {a} when n=0). -/
def uniform (G : Scale) (a b : ℝˢ) (n : ℕˢ)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod)
    (mn : G.Mod n := by score_mod) :=
  line G a ((b-a)/n) n ma (by
    have : (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) := by standardize; exact_mod_cast (show n=0 ∨ 1 ≤ n by omega)
    trop) mn

@[legal] theorem legal_uniform : Legal (@uniform G) := by unfold uniform; legal

theorem uniform_mesh {b ma mb mn} (ab : a ≤ b) (hn : 0 < n) :
    (uniform G a b n ma mb mn).HasMesh a b ((b-a)/n) ((b-a)/n) := by
  unfold uniform
  have : 0 < (n : ℝˢ) := by exact_mod_cast hn
  conv => arg 3; rw [show b = a + n * ((b-a)/n) by cash]
  exact line_mesh (by trop)

@[internal] def meshCount (a b d : ℝˢ) := max (hnceil ((b-a)/d)) 1

theorem meshCount_spec {b d : ℝˢ} (ab : a ≤ b) (p : 0 < d) :
    0 < meshCount a b d ∧
    (meshCount a b d : ℝˢ) ≤ (b-a)/d + 1 ∧
    min (b-a) (d/2) ≤ (b-a) / meshCount a b d ∧
    (b-a) / meshCount a b d ≤ d := by
  standardize with ab p
  have e : 0 ≤ (b-a)/d := div_nonneg (sub_nonneg.mpr ab) p.le
  have l := Nat.le_ceil ((b-a)/d)
  have u := Nat.ceil_lt_add_one e
  refine ⟨by omega,?_⟩
  rcases le_or_gt ⌈(b-a)/d⌉₊ 1 with h|h
  · rw [max_eq_right h]; push_cast at *
    have : (⌈(b-a)/d⌉₊ : ℝ) ≤ 1 := by exact_mod_cast h
    rw [div_one]
    exact ⟨by linarith,min_le_left ..,(div_le_one p).mp (l.trans this)⟩
  · have : (2 : ℝ) ≤ ⌈(b-a)/d⌉₊ := by exact_mod_cast h
    rw [max_eq_left h.le]; push_cast
    refine ⟨u.le, le_trans (min_le_right ..) ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have v : (⌈(b-a)/d⌉₊ : ℝ)/2 ≤ (b-a)/d := by linarith
      rw [le_div_iff₀ p] at v; linarith
    · rwa [div_le_iff₀ (by linarith), mul_comm, ← div_le_iff₀ p]

def mesh (G : Scale) (a b d : ℝˢ) (ab : a ≤ b) (p : 0 < d)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod)
    (md : G.Mod d⁻¹ := by score_mod) :=
  uniform G a b (meshCount a b d) ma mb (by trop [meshCount_spec ab p])

@[legal] theorem legal_mesh : Legal (@mesh G) := by unfold mesh; legal

theorem mesh_spec {b d ab p ma mb md} :
    (mesh G a b d ab p ma mb md).HasMesh a b (min (b-a) (d/2)) d := by
  set s := mesh G a b d ab p ma mb md
  obtain ⟨pos,_,l,r⟩ := meshCount_spec ab p
  have h : s.HasMesh a b ((b-a)/meshCount a b d) ((b-a)/meshCount a b d) := by
    unfold s mesh; exact uniform_mesh ab pos
  exact ⟨h.lo,h.hi, fun i => l.trans (h.lower i),p.le,fun i => (h.upper i).trans r⟩

theorem mesh_card {b d ab p ma mb md} :
    ((mesh G a b d ab p ma mb md).card : ℝˢ) ≤ (b-a)/d + 2 :=
  by
    unfold mesh uniform
    refine line_card.trans ?_
    linarith [(meshCount_spec ab p).2.1]

theorem exists_fine (G : Scale) (a b d : ℝˢ) (ab : a ≤ b) (p : 0 < d)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod)
    (md : G.Mod d⁻¹ := by score_mod) :
    ∃ s : Grain G, s.lo = a ∧ s.hi = b ∧ s.Fine d :=
  ⟨mesh G a b d ab p ma mb md,mesh_spec.lo,mesh_spec.hi,mesh_spec.fine⟩

end OAI.NumberTheory.RankCircuits.NSA.Grain
