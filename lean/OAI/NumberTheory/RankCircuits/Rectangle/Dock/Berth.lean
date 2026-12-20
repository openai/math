/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Room
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Nib

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

def ghost {I : Type} (s : Stamp) : A.Land I :=
  fun c => lanes I (c.room s).ghost

def berth {I : Type} (s : Stamp) (a : Gauge) : A.Land I :=
  fun c => lanes I ((c.room s).berth a)

attribute [lane_reduce] ghost berth Cabin.berth_zero

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def ghost (s : Slot) : z.soil p := ★[A := z.atlas p](A.ghost s)

@[internal] def berth (s : Slot) (a : Mode) : z.soil p := ★[A := z.atlas p](A.berth s a)

@[internal] abbrev plain (s : Slot) : z.soil p := z.berth s .canon

lemma ghost_wind (s) (u : z.Wind p) : u ◃ z.ghost s = z.ghost s := by
  astd; funext; simp only [lane_reduce,Cabin.ghost_shift]

lemma ghost_mono {s t} (l : t ≤ s) : z.ghost (p := p) s ≤ z.ghost t := by
  astd with l; intro c; exact lanes_mono _ (c.room_part l).ghost

lemma ghost_off {s} {c : z.Cell p} (h : ¬ c.Lit s) (K) : K ≤ₗ[c] z.ghost s := by
  astd with h; intro _ _
  rw [Atlas.ghost,(c.room s).ghost_off (Atlas.Chip.room_off h)]
  exact mem_lanes.mpr (fun _ => Submodule.mem_top)


lemma ghost_all {s} {c : z.Cell p} (h : ¬ c.Lit s) (x : z.yarn c) : x ∈ₗ z.ghost s := by
  astd with h
  change x ∈ lanes _ (c.room s).ghost
  rw [(c.room s).ghost_off (Atlas.Chip.room_off h)]
  exact mem_lanes.mpr (fun _ => Submodule.mem_top)

lemma ghost_sends (r : z.Pen p) (s) : r.Sends (z.ghost s) (z.ghost s) := by
  rw [←Rod.pull_iff]
  astd; intro c x hx
  change r c x ∈ lanes _ (c.room s).ghost
  let a := (c.room s).code
  have : ∃ y, x = a • y := by
    have d (i) : c.P.ι a ∣ x i := Ideal.mem_span_singleton.mp (mem_lanes.mp hx i)
    choose y e using d
    exact ⟨y,funext (fun i => (e i).trans (Algebra.smul_def a _).symm)⟩
  obtain ⟨y,rfl⟩ := this
  rw [map_smul]
  exact mem_lanes.mpr (fun i => Ideal.mem_span_singleton.mpr ⟨(r c y) i,Algebra.smul_def a _⟩)


lemma ghost_le (s a) : z.ghost (p := p) s ≤ z.berth s a := by
  astd; intro c; exact lanes_mono _ ((c.room s).on_berth a)

lemma berth_pad {s t} (l : t ≤ s) (a) :
    z.berth s a ⊔ z.ghost t = z.berth (p := p) t a := by
  astd with l; funext c; simp only [lane_reduce,(c.room_part l).berth]

lemma berth_mono {s t} (l : t ≤ s) (a) :
    z.berth (p := p) s a ≤ z.berth t a :=
  le_sup_left.trans_eq (z.berth_pad l a)

lemma plain_eq (s) : z.plain (p := p) s = z.earth ⊔ z.ghost s := by
  astd; funext c; simp only [lane_reduce]; rfl

lemma berth_twist (s a e) :
    z.berth s (a.twist e) = z.ballast e ◃ z.berth (p := p) s a := by
  astd; funext; simp only [lane_reduce,Cabin.berth_twist]

lemma jib_off_berth {q} (h : q ≠ p) (s a e) :
    z.jib q e ◃ z.berth s a = z.berth (p := p) s a := by
  astd with h; funext c; simp only [lane_reduce,mast_off _ h]


@[internal] def _root_.OAI.NumberTheory.RankCircuits.Square.Mode.tare (a : Mode) : Mode := ★(⟨a.shape,0⟩)

lemma berth_tare (s a) :
    z.berth (p := p) s a = z.ballast a.shift ◃ z.berth s a.tare := by
  rw [← berth_twist,show a.tare.twist a.shift = a by standardize; simp]

lemma berth_shape {a b : Mode} (h : a.shape ≤ b.shape) (l : b.shift ≤ a.shift) (s) :
    z.berth (p := p) s a ≤ z.berth s b := by
  rw [z.berth_tare s a,z.berth_tare s b]
  refine (z.ballast_anti l _).trans ((z.ballast b.shift).mono ?_)
  astd with h; intro c; simp only [lane_reduce]; exact (c.room s).rack_mono h

end Params
end OAI.NumberTheory.RankCircuits.Square
