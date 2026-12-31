module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Fog
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Descent of linear and mass charges through the fog quotient
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open DG CategoryTheory Limits Filter Topology

variable {I : Type} (g : Gauge I) {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C)

lemma valid [BUP.Law] : (g.fog P).Valid := by
  let Q : BUP.Prices C := fun i => (P i).scale (g.weight i) 0
  have eq : g.fog P = BUP.large g.u C Q := by
    unfold fog BUP.large
    congr 1
    · simp only [Q,Cuts.Ioc,Price.scale_high,Price.scale_low,sub_zero]
    · funext X
      rw [bar_eq_zero]
      change _ = Tendsto (fun i => (Q i).mass (X i)) g.f (𝓝 0)
      simp only [Q,Price.scale_mass _ (g.pos _)]
  rw [eq]
  exact BUP.Law.large ..

abbrev Meter (χ : Fam C) (X : (g.fog P).pre.Obj) := g.bar (fun i => χ i (X.val i))

variable {g P} {χ : Fam C}

lemma reads
    (h : ∀ {X Y}, ((g.fog P).ob X ≅ (g.fog P).ob Y) → g.Meter P χ X = g.Meter P χ Y) :
    g.Reads P χ := by
  intro X Y i
  suffices ∀ X, ∀ _ : (g.fog P).ob X ≅ Y, g.value P χ Y = g.Meter P χ X from this X i
  exact Classical.epsilon_spec (p := fun z => ∀ X, ∀ _ : (g.fog P).ob X ≅ Y, z = g.Meter P χ X)
    ⟨_, fun _ j => h (i ≪≫ j.symm)⟩

public theorem clear [BUP.Law] (g : Gauge I) (P : BUP.Prices C) : g.Clear P := by
  let K := g.fog P
  have v : K.Valid := g.valid P
  have := v.pre_stable
  have f := v.verdier.toFractions
  have mass : g.Reads P (fee P) := by
    refine reads ?_
    intro X Y e
    have step {A B} (s : A ⟶ B) (i : IsIso (K.q.h.map s)) :
        g.Meter P (fee P) B = g.Meter P (fee P) A := by
      obtain ⟨Z,_,t⟩ := K.pre.triCat.cone s
      have z : g.Meter P (fee P) Z = 0 := f.isZero_iff.mp ((K.q.exact t).iso₁_iff.mp i)
      refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans ?_ z.le))
      rw [Meter,Meter,← bar_sub, ← bar_abs]
      exact g.le fun j => (P j).abs_mass_sub_left (((K.eval j).exact t).ext)
    obtain ⟨_,s,r,i,h⟩ := f.roof e.hom
    exact (step s i).trans (step r (by rw [← h]; infer_instance)).symm
  have ch {χ M} (b : Bound P χ M) : IsCharge (C := K.pre.triCat) (g.Meter P χ) := by
    intro A B Z t
    unfold Meter
    rw [← bar_add]
    exact g.congr (.of_forall fun j => b.charge j (t.map (K.eval j).exact))
  have bd {χ M} (b : Bound P χ M) (X) :
      |g.Meter P χ X| ≤ g.u.std M * g.Meter P (fee P) X := by
    rw [Meter,Meter,← bar_mul, ← bar_abs]
    exact g.le fun j => b.bound j _
  have rs {χ M} (b : Bound P χ M) : g.Reads P χ := by
    refine reads (f.charge_eq K.q.exact (ch b) ?_)
    intro X z
    simpa [show g.Meter P (fee P) X = 0 from z] using bd b X
  refine ⟨v,mass,?_,rs,?_,?_⟩
  · intro Y
    obtain ⟨X,⟨i⟩⟩ := v.exists_rep Y
    rw [Gauge.mass,mass _ i]
    exact ⟨fun h => f.isZero_iff.mp (h.of_iso i),fun z => (f.isZero_iff.mpr z).of_iso i.symm⟩
  · rintro χ M b A B Z ⟨_,_,t⟩
    obtain ⟨_,_,_,_,_,i,j,k,u,_,_⟩ := f.triangleLift K.q.exact t
    rw [rs b _ i,rs b _ j,rs b _ k]
    exact ch b u.ext
  · intro χ M b Y
    obtain ⟨X,⟨i⟩⟩ := v.exists_rep Y
    rw [Gauge.mass,mass _ i,rs b _ i]
    exact bd b X

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
