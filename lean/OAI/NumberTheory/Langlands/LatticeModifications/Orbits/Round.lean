module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Precision
public import OAI.NumberTheory.Langlands.AG.SceneAffine

import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Stabilize
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ArenaJet
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Lifts
import OAI.NumberTheory.Langlands.AG.GrScene

/-! # Dimension of orbits -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ}

private lemma add_band (n : ℕ) (E : Type) [Fintype E] (le : l ≤ u) :
    Nat.card (Band (n := n) (E := E) (fun _ => (l : ℤ)) (fun _ => (u : ℤ))) +
    jetDim n E l = jetDim n E u := by
  rw [card_band]
  have em : Fintype.card (Entries n E) = gaugeDim n E := by
    simp [Entries,gaugeDim,Nat.card_eq_fintype_card,pow_two,mul_comm]
  simp only [Finset.sum_const,Finset.card_univ,em,smul_eq_mul]
  rw [mul_comm,jetDim,jetDim,← add_mul]
  congr 1
  omega

variable (hr : Room w l u) (pos : 0 < (u : ℕ∞))
    {x : (std p k σ w l).BasePts} {b : Gauge n E (Laurent p k)}


omit [Fintype E] in
include hr in
private lemma deep (h : Represents x b) (X : Mat p n E k) (hx : X.Fil u) :
    (L σ b⁻¹ X).Fil l := by
  have le : l + w.length + w.length ≤ u := by unfold Room at hr; exact_mod_cast hr
  have hb := h.bounded.inv
  have hf := (MatFamily.fil_F σ X).mpr hx
  exact (hx.weaken (by omega)).sub (((hb.1.mul hf).mul hb.2).weaken (by omega))

variable (h : Represents x b)
    {z m : ℕ} (hz : 0 < z) (rz : Room w 0 z)
    (hzu : (z : ℕ∞) ≤ u)
include h hz rz hzu

private lemma hinge (hl : 0 < l) (g : Gauge n E (WittVector p k)) (hg : (delta g).Fil z) :
    jetPerf.trunc u g ∈ (actStd _ _ _ _ hr pos).kStab x ↔
      (L σ b⁻¹ (delta g)).Fil l := by
  have ez := path_act_trivial hr pos x (by exact_mod_cast hz) rz hzu (jetPerf.trunc u g)
    (by rw [jetPerf.lower_trunc,trunc_one]; exact hg)
  have e : L σ b⁻¹ 1 = 0 := by
    change 1 - matrix b⁻¹ * MatFamily.F σ 1 * matrix (b⁻¹)⁻¹ = _
    rw [map_one,mul_one,matrix_mul_matrix_inv,sub_self]
  rw [delta,map_sub,e,sub_zero]
  exact (h.stabilize hr pos hl g).trans (and_iff_right ez)

variable [SceneAPI k] [PadDimAPI p k] [Scene (jetPerf p k n E u)]

private lemma sandwich [Scene (std p k σ w l)] [Scene (jetPerf p k n E m)] (zm : z ≤ m)
    (hl : 0 < l) (le : (m : ℕ∞) ≤ u)
    (S : AddSubgroup (Mat p n E k))
    (hs : Packed z u (buffer S σ b⁻¹ l))
    (high : ∀ X : Mat p n E k, X.Fil m → X ∈ S)
    (fin : ((jetPerf.lower le).app '' ((actStd _ _ _ _ hr pos).kStab x :
      Set (jetPerf p k n E u).BasePts)).Finite) :
    kdim (arena z u (buffer S σ b⁻¹ l)) = kdim
      ((actStd _ _ _ _ hr pos).kStab x : Set (jetPerf p k n E u).BasePts) := by
  have hz' : 1 ≤ (z : ℤ) := by omega
  obtain ⟨f,ink⟩ := ink_jet (p := p) (k := k) (n := n) (E := E) hz' u
  rw [← hs.good.inj f (fun _ _ _ _ e => ink.injective hz' e)]
  have iff := hinge hr pos h hz rz hzu hl
  apply le_antisymm
  · apply kdim_mono
    rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
    have low := hs.low _ hX
    obtain ⟨g,rfl⟩ := delta_surj (low.weaken hz')
    rw [ink _ low]
    exact (iff g low).mpr (box_const.mp hX.2)
  · rw [Gr.Ac.hom_count (jetPerf.lower_isHom le) _ ((actStd _ _ _ _ hr pos).kStab_kSet x),
      kdim_finite fin (Set.Nonempty.image _ (OneMemClass.coe_nonempty _)),zero_add]
    apply kdim_mono
    rintro a ⟨ha,ea⟩
    obtain ⟨g,rfl⟩ := jetPerf.trunc_surj pos a
    rw [Set.mem_preimage,jetPerf.lower_trunc,Set.mem_singleton_iff,trunc_one] at ea
    have low := ea.weaken (show (z : ℤ) ≤ m by omega)
    have hX : delta g ∈ buffer S σ b⁻¹ l :=
      ⟨high _ ea,box_const.mpr ((iff _ low).mp ha)⟩
    exact ⟨_,⟨_,hX,rfl⟩,ink _ low⟩

omit h hz rz hzu [Scene (jetPerf p k n E u)]

public lemma Safe.onOrbit [Scene (std p k σ w l)]
    {D : ℕ} (s : Safe p σ w D) (hl : w.length + w.length + 12*D < l)
    (models : ∀ t : ℕ, 0 < t → Scene (jetPerf p k n E t))
    (dim_actor : dim (jetPerf p k n E u) = jetDim n E u)
    (x : (std p k σ w l).BasePts) :
    OnOrbit hr pos x := by
  have le : l ≤ u := by exact_mod_cast hr.le
  have up : 1 ≤ (u : ℕ∞) := by exact_mod_cast (show 1 ≤ u by omega)
  have := models u (by omega)
  have : Scene (jetPerf p k n E 1) := models 1 (by omega)
  let a := actStd p k σ w hr pos
  have fin : ((jetPerf.lower up).app '' (a.kStab x : Set (jetPerf p k n E u).BasePts)).Finite :=
    s.finite_stabilizer_image hr pos (by omega) (m := 1) up (by omega) x
  have c := a.component_stabilizer x _ fin
  rw [(jetPerf.lower_isHom up).one] at c
  refine ⟨?_,?_,fun _ => c, a.orbitSet_locallyClosed x, ?_,
    fun _ => (a.finite_stabilizer_image x _ fin).1⟩
  · intro g _ _ _ h h' hq
    exact h.invariant s hr pos (by omega) g h' hq
  · intro g hg
    exact jet_power up g (ratPt_injective _ (c hg))
  · intro b q h hq
    let z := w.length + w.length + 1
    let m := z + 6*D
    have := models m (by omega)
    obtain ⟨H,d,t,td,low,high,gap,image⟩ :=
      (h.estimates s).rectangles hq (z := z) (m := m) (by omega)
    obtain ⟨hs,e⟩ := buffer_count td (l := l) (u := u) (by omega) low
      (fun X hX => high X (hX.weaken (by omega))) image (deep hr h)
    have rz : Room w 0 z := by
      unfold Room
      rw [zero_add]
      exact_mod_cast (show w.length + w.length ≤ z by omega)
    have zm : z ≤ m := by omega
    have mu : (m : ℕ∞) ≤ u := by exact_mod_cast (show m ≤ u by omega)
    have zu : (z : ℕ∞) ≤ u := by exact_mod_cast (show z ≤ u by omega)
    rw [sandwich hr pos h (by omega) rz zu zm (by omega) mu _ hs high
      (s.finite_stabilizer_image hr pos (by omega) mu (by omega) x)] at e
    refine ⟨_,gap.symm,?_⟩
    apply kdim_cancel (OneMemClass.coe_nonempty ((actStd p k σ w hr pos).kStab x))
    rw [← Gr.Ac.orbit_count, dim_actor, add_assoc, add_comm (Nat.cast _), ← add_band n E le,Nat.cast_add]
    rw [← e]
    rw [add_comm (kdim _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
