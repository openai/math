module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayRun
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.AlgebraicGeometry.Langlands.CFF.Net
import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectPlaces

/-! # Short frames give bounded evaluation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Filter Wall _root_.CategoryTheory

variable {G : Ground} {F : FieldOver G}
  {D : CFF.FunctionField G.k} {L V : Finset D.Places}
  {I : Type} {J : I → Fount F} (Γ : ∀ i, CFF.Frame F.K V (J i).A) {l : Filter I}

lemma mild_evalReg (short : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, LegsBound (Γ i) V r)
    (s : L ⊆ V) (a : D.reg L) :
    Mild l (fun i => F.evalReg D (Γ i) s a) := by
  let g w := -(D.ord w a : ℝ)
  obtain ⟨b,h⟩ := (L.finite_toSet.image g).bddAbove
  let c := max b 1
  have pos : 0 < c := zero_lt_one.trans_le (le_max_right ..)
  intro r hr
  filter_upwards [short _ (div_pos hr pos)] with i hi
  exact (F.norm_evalReg_le D (Γ i) s (div_pos hr pos).le pos.le
    (fun _ _ hw => hi _ (s hw) _) a (fun _ hw => neg_le.mp
      ((h (Set.mem_image_of_mem g hw)).trans (le_max_left ..)))).trans_eq
        (congrArg Real.exp (div_mul_cancel₀ r pos.ne'))

def Clears (s : L ⊆ V) (t : Set (D.Reg L)) : Prop :=
  ∀ a ∈ t, IsUnit (D.regReg (Finset.coe_subset.mpr s) a)

variable {t : Set (D.Reg L)}

lemma eventually_clears (fin : t.Finite) (nz : 0 ∉ t) :
    ∀ᶠ V in (atTop : Filter (Finset D.Places)), ∃ s : L ⊆ V, Clears s t := by
  classical
  have e : ∀ᶠ w in cofinite, ∀ a ∈ t, (a.val)⁻¹ ∈ D.localRing w :=
    (eventually_all_finite fin).mpr fun a _ => D.regular_cofinite _
  obtain ⟨u,m,h⟩ := eventually_iff_exists_mem.mp e
  have f : (uᶜ).Finite := m
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop f.toFinset] with V s p
  refine ⟨s,fun a ha => isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹,D.mem_reg.mpr fun w hw =>
    h w (by_contra fun g => hw (p (f.mem_toFinset.mpr g))) a ha⟩,Subtype.ext (mul_inv_cancel₀ ?_)⟩⟩
  exact fun z => nz ((show a = 0 from Subtype.ext z) ▸ ha)

lemma mist_evalReg (short : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, LegsBound (Γ i) V r)
    {s : L ⊆ V} (c : Clears s t) :
    Mist (C := J) t l (AlgHom.pi fun i => F.evalReg D (Γ i) s) where
  mild a := mild_evalReg Γ short s a
  inv a ha := by
    obtain ⟨b,h⟩ := isUnit_iff_exists_inv.mp (c a ha)
    refine ⟨_,mild_evalReg Γ short le_rfl b,funext fun i => ?_⟩
    change F.evalReg D (Γ i) s a * _ = 1
    rw [F.evalReg_restrict D _ s le_rfl a (D.regReg (Finset.coe_subset.mpr s) a) rfl,
      ←map_mul,h,map_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
