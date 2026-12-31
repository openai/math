module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.AG.SceneAffine
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Round
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Crystalline
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsBase
import OAI.NumberTheory.Langlands.AG.GrScene
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! # Assembly of the orbit theorem -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ}

variable {D : ℕ} [SceneAPI k] [Scene (std p k σ w l)] [Scene (jetPerf p k n E u)]

private lemma low (a : Arithmetic p n σ) (c : Crystalline p k σ w l D)
    (hr : Room w l u) (pos : 0 < (u : ℕ∞))
    (h : ∀ x : (std p k σ w l).BasePts, OnOrbit hr pos x) :
    Low p k σ w l := by
  have aux {v} (hv : Room w l v) (x : (std p k σ w l).BasePts) (P) :
      ∃ m : ℕ, (jetDim n E l : WithBot ℕ∞) + m ≤ orbitSize hv x P ∧
        (Neutral σ w → point x.val.1 P ∉ basic p k σ w l → 2 ≤ n ∧ n ≤ m) := by
    obtain ⟨b,hb⟩ := c.lifts x
    obtain ⟨q,hq⟩ := (a.classification b⁻¹).exists_slopes
    obtain ⟨m,g,e⟩ := (h x).dimension hb hq
    have bot : P = ⊥ := Subsingleton.elim _ _
    subst P
    refine ⟨m, ?_, ?_⟩
    · have pv : 0 < v := lt_of_lt_of_le (by exact_mod_cast c.pos) hv.le
      rw [← e,orbitSize,neighbors_eq_top hv pv,← neighbors_eq_top hr pos,neighbors_eq_range hr pos]
      apply dimSet_mono
      apply of_trace_sub ((actStd _ _ _ _ hr pos).orbitSet_constructible x)
        (Scene.of_closed isClosed_closure)
      rw [Gr.Ac.trace_orbit]
      rintro _ ⟨g,_,rfl⟩
      rw [Gr.Ac.orbitMap_base]
      exact subset_closure ⟨_,⟨g,rfl⟩,rfl⟩
    · intro hw hx
      have hbal := (c.neutral hb hq).mpr hw
      have ne : q ≠ 0 := fun e => hx ((c.basic hb).mp (by subst q; exact hq))
      have le := (a.classification _).le_gap hq hbal ne
      rw [g] at le
      exact ⟨hbal.rank ne, by exact_mod_cast le⟩
  constructor
  · intro v hv x P
    obtain ⟨m,e,_⟩ := aux hv x P
    rw [← Nat.cast_add] at e
    exact le_trans (by exact_mod_cast Nat.le_add_right _ _) e
  · intro hw v hv x P hx
    obtain ⟨m,e,f⟩ := aux hv x P
    obtain ⟨_,_⟩ := f hw hx
    rw [← Nat.cast_add] at e
    refine lt_of_lt_of_le ?_ e
    exact_mod_cast (show jetDim n E l < jetDim n E l + m by omega)
  · intro hw v hv x P hx
    obtain ⟨m,e,f⟩ := aux hv x P
    exact (add_le_add le_rfl (by exact_mod_cast (f hw hx).2)).trans e
  · intro hw v hv x P hx
    obtain ⟨_,_,f⟩ := aux hv x P
    exact (f hw hx).1

omit [SceneAPI k] [Scene (std p k σ w l)] [Scene (jetPerf p k n E u)]
variable (p k σ w)

public structure Coliseum : Prop where
  scene : SceneAPI k
  pad : PadDimAPI p k
  floor : ∀ t : ℕ, 0 < t → Scene (std p k σ w t)
  group : ∀ t : ℕ, 0 < t → Scene (jetPerf p k n E t)
  dim_actor : ∀ t : ℕ, 0 < t → dim (jetPerf p k n E t) = jetDim n E t

public theorem assemble (a : Arithmetic p n σ)
    (geom : ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k], Coliseum p k σ w) :
    OrbitTheorem p σ w := by
  obtain ⟨D,s⟩ := a.safe w
  refine ⟨a,w.length + w.length + 12*D + 1,D, ?_⟩
  intro l hl k _ _ _
  obtain ⟨_,_,floor,group,dim⟩ := geom k
  have c := crystalline (k := k) a s (show 4*D < l by omega)
  have := floor l c.pos
  have r (u : ℕ) (hr : Room w l u) (pos : 0 < (u : ℕ∞)) :=
    s.onOrbit (k := k) hr pos hl group (dim u (by exact_mod_cast pos))
  refine ⟨c, ?_, r⟩
  let u := l + w.length + w.length
  have hr : Room w l u := by simp [Room,u]
  have pos : 0 < u := by omega
  have := group u pos
  exact low a c hr (by exact_mod_cast pos) (r _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
