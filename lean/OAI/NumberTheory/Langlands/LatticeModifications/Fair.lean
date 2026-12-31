module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weather.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Descend

/-!
# FairWeather gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

variable {n : ℕ} {E : Type}

namespace Gauge
section

variable {A B : Type} [CommRing A] [CommRing B]

def Atop (g : Gauge n E B) (H : Subring B) : Prop :=
  (∀ e i j, matrix g e i j ∈ H) ∧
  (∀ e i j, matrix g⁻¹ e i j ∈ H)

variable {g h : Gauge n E B} {H : Subring B}

lemma Atop.mono (hg : g.Atop H) {S} (le : H ≤ S) : g.Atop S :=
  ⟨fun e i j => le (hg.1 e i j),fun e i j => le (hg.2 e i j)⟩

lemma Atop.inv (hg : g.Atop H) : (g⁻¹).Atop H :=
  ⟨hg.2,by simpa using hg.1⟩

lemma atop_map (f : A →+* B) (hf : ∀ a, f a ∈ H) (x : Gauge n E A) :
    (map f x).Atop H := by
  rw [Atop, ← map_inv]
  exact ⟨fun _ _ _ => hf _,fun _ _ _ => hf _⟩

lemma atop_iff :
    g.Atop H ↔ ∃ x, map H.subtype x = g :=
  ⟨fun hg => (map_range_iff H.subtype_injective _).mpr
    ⟨fun e i j => ⟨⟨_,hg.1 e i j⟩,rfl⟩,fun e i j => ⟨⟨_,hg.2 e i j⟩,rfl⟩⟩,
   by rintro ⟨x,rfl⟩; exact atop_map _ (fun a => a.2) x⟩

lemma Atop.one : Atop (1 : Gauge n E B) H :=
  atop_iff.mpr ⟨1,map_one _⟩

lemma Atop.mul (hg : g.Atop H) (hh : h.Atop H) : Atop (g*h) H := by
  obtain ⟨x,rfl⟩ := atop_iff.mp hg
  obtain ⟨y,rfl⟩ := atop_iff.mp hh
  exact atop_iff.mpr ⟨x*y,map_mul ..⟩

lemma Atop.det (hg : g.Atop H) (e) : (matrix g e).det ∈ H := by
  obtain ⟨x,rfl⟩ := atop_iff.mp hg
  rw [matrix_map,MatFamily.map_apply,← RingHom.map_det]
  exact (matrix x e).det.2

lemma atop_diag (s : Step n E) (z : Bˣ) (hz : z.val ∈ H) (hi : (z⁻¹).val ∈ H) :
    (s.diag z).Atop H :=
  let u : Hˣ := ⟨⟨_,hz⟩,⟨_,hi⟩,Subtype.ext z.val_inv,Subtype.ext z.inv_val⟩
  atop_iff.mpr ⟨s.diag u,by rw [s.map_diag]; rfl⟩

end
end Gauge

open Wall Wall.Weather

open _root_.OAI.NumberTheory.Langlands.Witt AG Filter

variable {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
  {D : CFF.FunctionField k}

local notation "L" => Laurent p D.Generic

namespace Wall.Weather

open Classical in
def boundaries (w : D.Places) : Filter (Finset D.Places) :=
  Filter.map (fun T => Finset.erase T w) atTop

instance (w : D.Places) : (boundaries w).NeBot := by unfold boundaries; infer_instance

lemma boundaries_good (w : D.Places) :
    ∀ᶠ T : Finset D.Places in boundaries w, w ∉ T := by
  classical
  rw [boundaries, eventually_map]
  exact (.of_forall fun _ => Finset.notMem_erase _ _)


lemma boundaries_subset {w : D.Places} {T : Finset D.Places} (h : w ∉ T) :
    ∀ᶠ T' in boundaries w, T ⊆ T' := by
  classical
  rw [boundaries, eventually_map]
  exact ((eventually_ge_atTop T).mono fun _ le _ ha =>
    Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, le ha⟩)

lemma eventually_outside {w} {x : L} (hx : x ∈ fair p D w) :
    ∀ᶠ T : Finset D.Places in boundaries w, x ∈ outside p D T := by
  have h : {v | x ∉ regular p D v}.Finite := hx.2.2
  have hw : w ∉ h.toFinset := by simpa using hx.2.1
  filter_upwards [boundaries_subset hw] with T hT
  rw [outside_iff]
  exact fun v hv => by_contra fun hn => hv (hT (h.mem_toFinset.mpr hn))

end Wall.Weather

namespace Gauge

variable {x y : Gauge n E (Laurent p D.Generic)} {w : D.Places}

/-- Fair with both-way determinant normalization. -/
def Sunny (D : CFF.FunctionField k) (x : Gauge n E (Laurent p D.Generic))
    (w : D.Places) : Prop :=
  x.Atop (fair p D w) ∧ x.DetNoPole D

lemma sunny_of_clearDay (h : x.Atop (clearDay p D)) : x.Sunny D w :=
  ⟨h.mono clearDay_le_fair,fun e => clearDay_noPole.mp (h.det e),
    fun e => clearDay_noPole.mp (h.inv.det e)⟩

lemma DetNoPole.inv (h : x.DetNoPole D) : (x⁻¹).DetNoPole D :=
  ⟨h.2,by simpa using h.1⟩

lemma DetNoPole.mul (hx : x.DetNoPole D) (hy : y.DetNoPole D) : (x*y).DetNoPole D := by
  simp only [DetNoPole, mul_inv_rev,map_mul,Pi.mul_apply,Matrix.det_mul,
    ← clearDay_noPole] at *
  exact ⟨fun e => mul_mem (hx.1 e) (hy.1 e),
    fun e => mul_mem (hy.2 e) (hx.2 e)⟩

lemma Sunny.one : Sunny (p := p) (n := n) (E := E) D 1 w := sunny_of_clearDay .one

lemma Sunny.inv (h : x.Sunny D w) : (x⁻¹).Sunny D w := ⟨h.1.inv,h.2.inv⟩

lemma Sunny.mul (hx : x.Sunny D w) (hy : y.Sunny D w) : (x*y).Sunny D w :=
  ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩

lemma Sunny.diag (s : Step n E) : (s.diag (Laurent.pu p D.Generic)).Sunny D w :=
  sunny_of_clearDay (atop_diag s _ (natCast_mem _ _) inv_p_clearDay)

lemma Atop.fair_temper (h : x.Atop (fair p D w)) : x.Temper D :=
  ⟨fun e i j => (h.1 e i j).1,fun e i j => (h.2 e i j).1⟩

lemma Atop.fair_F (h : x.Atop (fair p D w)) (s : Equiv.Perm E) :
    (Gauge.F s x).Atop (fair p D w) :=
  ⟨fun _ _ _ => frob_fair (h.1 ..),
   by rw [← map_inv]; exact fun _ _ _ => frob_fair (h.2 ..)⟩

lemma Atop.eventually_outside [Finite E] (h : x.Atop (fair p D w)) :
    ∀ᶠ T : Finset D.Places in boundaries w, x.Atop (outside p D T) := by
  simp only [Atop,eventually_and,eventually_all]
  exact ⟨fun _ _ _ => Weather.eventually_outside (h.1 ..),
    fun _ _ _ => Weather.eventually_outside (h.2 ..)⟩

lemma atop_onRing_iff (B : Subalgebra k D.Generic)
    [PerfectRing B p] [ZeroCast B p] :
    x.Atop (onRing p D B) ↔ ∃ y, map (Laurent.map B.val.toRingHom) y = x :=
  (map_range_iff (onRing_inj B) _).symm

lemma detNoPole_one (h : ∀ e, (matrix x e).det = 1) : x.DetNoPole D := by
  refine ⟨fun e => clearDay_noPole.mp (by rw [h]; exact one_mem _), fun e => ?_⟩
  have he : (matrix x⁻¹ e).det = 1 := by
    simpa [h] using congrArg Matrix.det (congrFun (matrix_inv_mul_matrix x) e)
  rw [he]
  exact clearDay_noPole.mp (one_mem _)

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
