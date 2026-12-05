module
public import OAI.Yamabe.Manifolds.Tube.Identification
public import Mathlib.Topology.Instances.AddCircle.Real

namespace OAI

/-! The torus collar and its periodization. -/

namespace Yamabe.Boundary

noncomputable section
@[expose] public section

abbrev TorusCylinder := ℝ × UnitAddTorus (Fin 3)
def periodize (z : TorusCylinder) : UnitAddTorus (Fin 4) :=
  @Fin.cons 3 (fun _ => UnitAddCircle) z.1 z.2

@[simp] theorem periodize_zero (z : TorusCylinder) : periodize z 0 = z.1 := rfl

@[simp] theorem periodize_succ (z : TorusCylinder) (i : Fin 3) : periodize z i.succ = z.2 i := by simp [periodize]

open Manifolds Set Filter Topology

def times : Side → Set ℝ
  | .neg => Iic 0
  | .pos => Ici 0
  | .both => univ

def slab (s : Side) : Set TorusCylinder := times s ×ˢ univ

theorem mem_slab {s : Side} {x : TorusCylinder} : x ∈ slab s ↔ x.1 ∈ times s := by
  simp [slab]

theorem zero_mem_times (s : Side) : (0 : ℝ) ∈ times s := by
  cases s <;> simp [times]

theorem span_side (s : Side) {r : ℝ} (hr : 0 < r) :
    s.span r = Ioo (-r) r ∩ times s := by
  ext x
  rcases s with _|_|_
  · simp only [times, Side.span, mem_Ioc, mem_inter_iff, mem_Ioo, mem_Iic]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a,b.trans_lt hr⟩,b⟩,
      fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩⟩
  · simp only [times, Side.span, mem_Ico, mem_inter_iff, mem_Ioo, mem_Ici]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨(neg_neg_of_pos hr).trans_le a,b⟩,a⟩,
      fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩⟩
  · simp [times, Side.span]

theorem dom_mem_nhdsWithin_slab {X : Type*} (t : Tube X (UnitAddTorus (Fin 3)))
    {x : TorusCylinder} (hx : x ∈ t.domain) : t.domain ∈ 𝓝[slab t.side] x := by
  simp only [Tube.domain, Tube.span, span_side _ t.width_pos] at hx ⊢
  apply mem_of_superset (inter_mem
    (mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt
      (isOpen_Ioo.mem_nhds hx.1.1))) self_mem_nhdsWithin)
  exact fun y hy => ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩

theorem dom_subset_slab {X : Type*} (t : Tube X (UnitAddTorus (Fin 3))) :
    t.domain ⊆ slab t.side := by
  simp only [Tube.domain, Tube.span, span_side _ t.width_pos]
  exact fun y hy => ⟨hy.1.2,hy.2⟩

theorem slit_nhdsBasis (s : Side) :
    (𝓝[times s] (0 : ℝ)).HasBasis (0 < ·) s.span := by
  have h : (𝓝 (0 : ℝ)).HasBasis (0 < ·) (fun r => Ioo (-r) r) := by
    exact (Metric.nhds_basis_ball (x := (0 : ℝ))).congr (fun _ => Iff.rfl) (by simp [Real.ball_eq_Ioo])
  exact (h.inf_principal (times s)).congr (by simp) (fun r hr => (span_side s hr).symm)

namespace Jet

def nb (s : Side) : Filter TorusCylinder := comap Prod.fst (𝓝[times s] (0 : ℝ))

theorem nb_basis (s : Side) :
    (nb s).HasBasis (0 < ·) (fun r => s.span r ×ˢ univ) := by
  simpa only [nb, prod_univ] using (slit_nhdsBasis s).comap (fun z : TorusCylinder => z.1)

theorem eventually_nb {s : Side} {P : TorusCylinder → Prop} :
    (∀ᶠ z in nb s, P z) ↔ ∀ᶠ t in 𝓝[times s] (0 : ℝ), ∀ y, P (t,y) := by
  rw [(nb_basis s).eventually_iff, (slit_nhdsBasis s).eventually_iff]
  simp
  exact exists_congr fun i => and_congr Iff.rfl ⟨fun h a ha b => h a b ha, fun h a b ha => h ha b⟩

theorem nhdsWithin_le_nb (s : Side) (y : UnitAddTorus (Fin 3)) :
    𝓝[slab s] ((0,y) : TorusCylinder) ≤ nb s := by
  exact map_le_iff_le_comap.mp
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx.1))

theorem at_zero {s : Side} {P : TorusCylinder → Prop}
    (h : ∀ᶠ z in nb s, P z) (y) : P (0, y) :=
  ((eventually_nb.mp h).self_of_nhdsWithin (zero_mem_times s)) y

theorem dom_mem_nb {X : Type*} (t : Tube X (UnitAddTorus (Fin 3))) :
    t.domain ∈ nb t.side := (nb_basis _).mem_of_mem t.width_pos

theorem slab_mem_nb (s : Side) : slab s ∈ nb s :=
  mem_comap.mpr ⟨times s,self_mem_nhdsWithin,fun _ hz => ⟨hz, trivial⟩⟩

theorem nb_le_both (s : Side) : nb s ≤ nb .both :=
  comap_mono (nhdsWithin_mono _ (subset_univ _))

end Jet

end

end

end Yamabe.Boundary

end OAI
