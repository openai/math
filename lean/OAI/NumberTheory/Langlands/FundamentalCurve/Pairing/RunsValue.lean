module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.RunsMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Mobile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Null
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Sketch

/-!
# Runs and values

On an equipped panel (packed, shielded), runs that are Written admit bills;
runs for zero have vanishing bills. Written runs always exist for aligned
pairs if mobile. This will give the unique tropical symbol.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable (L : Orders D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
open Filter Topology

variable [Lattice P]

/-- Hypotheses for run valuation. -/
structure Equipped (d : Deco X.base.unop) : Prop where
  valid : m.Valid
  fresh : K.Fresh b
  packed : F.Packed d
  shield (s ρ) : 0 ≤ ρ → L.Fits s ρ → Shield L X F d s ρ

variable {L X F m} [L.Law] [NeZero n] [Points.HeightAPI k] {d : Deco X.base.unop}
  {r : Reach L X d} {t : K.T n} {p : P} {z : ℕ → Trop k d.Mer}

lemma Aligned.written [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    (h : Aligned L X F m t p)
    (r : Reach L X d) (v : m.Valid) (M : Mobile X F m d) :
    ∃ z, Runs F m r t p z ∧ F.Written d z := by
  obtain ⟨z,w⟩ := h.runs r
  obtain ⟨q,f,R,hq,hf,_,he,hm,a⟩ := M.pick (F.eventually_written d z)
  refine ⟨_, ?_, hq⟩
  have u (s) : TestMap L X L X q.pull LinearMap.id s s :=
    hf ▸ TestMap.pull L f s
  have e := w.map r v v a hm (fun s => ⟨_,u s⟩) monotone_id q.hom
  rwa [he, K.id_pullT] at e

variable [Points.AccessAPI k]

lemma Sketch.cheap {x} (h : Sketch F m r t p x z) (f : K.Fresh b) (v : m.Valid) :
    ∃ ε : ℕ → ℝ, ∀ i, F.Cheap d (z i) (ε i) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨_,w,e⟩ := h i
  rw [← e]
  exact w.cheap r f v

lemma Sketch.moving {x} (h : Sketch F m r t p x z) (f : K.Fresh b) (v : m.Valid)
    (P : F.Packed d) :
    ∀ᶠ q in F.folds d, ∃ (ε : ℕ → ℝ) (c : Cost X.base.unop), c.Valid d ∧
      ∀ i, c.Covers d.mer |Trop.map q.hom.merMap.hom (z i)| (ε i) := by
  obtain ⟨ε,he⟩ := h.cheap f v
  filter_upwards [P.cover he] with q hq
  obtain ⟨c,hc,hc'⟩ := hq
  exact ⟨ε,c,hc,fun i => by rw [← Trop.map_abs]; exact hc' i⟩

namespace Equipped
variable (g : Equipped L X F m d)
include g

omit [NeZero n] [Points.HeightAPI k] [Points.AccessAPI k] [L.Law] in
lemma pay {ε : ℕ → ℝ} (hz : F.Written d z) (h : ∀ i, F.Cheap d (z i) (ε i)) :
    ∃ c : Cost X.base.unop, c.Valid d ∧ ∀ i, c.Covers d.mer |z i| (ε i) := by
  refine g.packed.cover_now h ?_
  filter_upwards [hz.eventually_fix] with q hq i
  rw [Trop.map_abs,hq]

lemma bills (hz : F.Written d z) (h : Runs F m r t p z) :
    ∃ (ε : ℕ → ℝ) (c : Cost X.base.unop), c.Valid d ∧ ∀ i, c.Covers d.mer |z i| (ε i) := by
  obtain ⟨_,s⟩ := h.sketch
  obtain ⟨_,he⟩ := s.cheap g.fresh g.valid
  exact ⟨_, g.pay hz he⟩

lemma null [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    (hz : F.Written d z) (h : Runs F m r 0 0 z) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∃ c : Cost X.base.unop, c.Valid d ∧ ∀ i, c.Covers d.mer |z i| (ε i) := by
  obtain ⟨_,_,ε,h⟩ := h
  obtain ⟨C,_,b⟩ := (g.shield _ _ h.nonneg h.fits).null r g.fresh g.valid h.nonneg h.fits
  refine ⟨fun i => C * ε i, by simpa using h.lim.const_mul C, g.pay hz ?_⟩
  intro i
  obtain ⟨_,a,e⟩ := h.approx i
  rw [← e]
  exact b (h.pos i) a

end Equipped

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
