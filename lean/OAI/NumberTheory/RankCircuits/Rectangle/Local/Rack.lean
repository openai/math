module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Crate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

register_simp_attr lane_reduce

variable {ι : Type} {P}
variable (X Y : P.Lattice)

lemma lanes_le [Nonempty ι] : lanes ι X ≤ lanes ι Y ↔ X ≤ Y :=
  ⟨fun h x m => mem_lanes.mp (h ((mem_lanes (x := fun _ => x)).mpr (fun _ => m)))
      Classical.ofNonempty,
    lanes_mono _⟩

lemma lanes_inj [Nonempty ι] : lanes ι X = lanes ι Y ↔ X = Y := by simp [le_antisymm_iff,lanes_le]

lemma lanes_sup : lanes ι X ⊔ lanes ι Y = lanes ι (X ⊔ Y) := by
  refine le_antisymm (sup_le (lanes_mono _ le_sup_left) (lanes_mono _ le_sup_right))
    (fun r m => ?_)
  choose x hx y hy e using (fun i => Submodule.mem_sup.mp (mem_lanes.mp m i))
  exact Submodule.mem_sup.mpr ⟨_,mem_lanes.mpr hx,_,mem_lanes.mpr hy,funext e⟩

lemma lanes_inf : lanes ι X ⊓ lanes ι Y = lanes ι (X ⊓ Y) := by
  ext; simp [mem_lanes,forall_and]

lemma lanes_shift (u : P.Fˣ) :
    (lanes ι X).map ((u : P.F) • LinearMap.id) = lanes ι (u ◉ X) := by
  refine le_antisymm ?_ (fun r m => ?_)
  · rintro _ ⟨x,h,rfl⟩; exact mem_lanes.mpr (fun i => in_shift u (mem_lanes.mp h i))
  choose x hx e using (fun i => mem_shift.mp (mem_lanes.mp m i))
  exact ⟨_,mem_lanes.mpr hx,funext e⟩


lemma lanes_unshift (u : P.Fˣ) :
    (lanes ι X).comap ((u : P.F) • LinearMap.id) = lanes ι (u⁻¹ ◉ X) := by
  ext
  rw [Submodule.mem_comap,mem_lanes,mem_lanes]
  refine forall_congr' (fun _ => ?_)
  symm
  rw [← cancel_shift u, ← shift_mul,mul_inv_cancel,shift_one]
  rfl

variable [Fintype ι]

def penNib (A : Matrix ι ι P.F) : (ι → P.F) →ₗ[P.T] (ι → P.F) :=
  (Matrix.mulVecLin A).restrictScalars _

lemma penNib_le (A : Matrix ι ι P.F) :
    lanes ι X ≤ (lanes ι Y).comap (penNib A) ↔
      ∀ i j, A i j ⊡ X ≤ Y := by
  classical
  constructor
  · intro h i j
    refine scale_le.mpr (fun x hx => ?_)
    have m : A.mulVec (Pi.single j x) ∈ lanes ι Y :=
      h (mem_lanes.mpr (by intro k; simp [Pi.single_apply]; split <;> simp [hx]))
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using mem_lanes.mp m i
  · exact fun h _ m => mem_lanes.mpr fun i =>
      sum_mem (fun j _ => h i j (in_scale _ (mem_lanes.mp m j)))

end OAI.NumberTheory.RankCircuits.WPrism
