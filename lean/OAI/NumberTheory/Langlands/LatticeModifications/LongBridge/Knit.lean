module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Cost

/-! Knit row fogs through another ultralimit. Raw level. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Filter
open scoped ENNReal Topology

variable {I K : Type} {J : I → Type}

/-- Setup for knitting a family of `Fog`s `g` together through ultrafilter `U`.
The knitted `Fog` observes the same films along the flattened/reindexed sample,
with redundant normalization options. `cost` in flat is `cost` in row divided by `a`. -/
structure Knit (U : UFrame I) (g : ∀ i, Fog (J i)) (V : UFrame K) where
  r : V.Reindex (U.bind (fun i => (g i).U))
  a : I → ℝ
  pos_a : ∀ i, 0 < a i
  factor : K → ℝ
  gauge : K → ℝ
  pos_factor : ∀ k, 0 < factor k
  pos_gauge : ∀ k, 0 < gauge k
  ratio : ∀ k, factor k / gauge k =
    ((g (r k).1).p (r k).2).factor / (g (r k).1).u (r k).2 / a (r k).1

namespace Knit

variable (U : UFrame I) (g : ∀ i, Fog (J i)) (V : UFrame K)

/-- Knitting without adjusting gauge or factor. -/
abbrev plain (r : V.Reindex (U.bind (fun i => (g i).U))) : Knit U g V where
  r := r
  a _ := 1
  pos_a _ := zero_lt_one
  factor k := ((g (r k).1).p (r k).2).factor
  gauge k := (g (r k).1).u (r k).2
  pos_factor _ := Film.pos _
  pos_gauge _ := Fog.pos _ _
  ratio _ := (div_one _).symm

abbrev gauged (r : V.Reindex (U.bind (fun i => (g i).U)))
    (a : I → ℝ) (pos : ∀ i, 0 < a i) : Knit U g V where
  r := r
  a := a
  pos_a := pos
  factor k := ((g (r k).1).p (r k).2).factor
  gauge k := (g (r k).1).u (r k).2 * a (r k).1
  pos_factor _ := Film.pos _
  pos_gauge _ := mul_pos (Fog.pos _ _) (pos _)
  ratio _ := (div_div ..).symm

def prodIndex (Z : UFrame K) :
    (U.prod Z).Reindex (U.bind fun _ => Z) :=
  ⟨fun k => ⟨k.1, k.2⟩, fun _ h => U.eventually_prod.mpr (U.eventually_bind.mp h)⟩

abbrev outer (g₀ : Fog K) : Knit U (fun _ => g₀) (U.prod g₀.U) :=
  plain U _ _ (prodIndex U g₀.U)

variable {U g V} (w : Knit U g V)

abbrev row (k : K) := (w.r k).1
abbrev col (k : K) := (w.r k).2

abbrev flat : Fog K where
  U := V
  p k := { (g (w.row k)).p (w.col k) with factor := w.factor k, pos := w.pos_factor k }
  u := w.gauge
  pos := w.pos_gauge

def gather : AF (Ac.pi (fun i => (g i).sky)) w.flat.sky :=
  AF.pi (fun k => (Ac.eval _ (w.row k)).seq (Ac.eval _ (w.col k)))

lemma gather_exact : w.gather.Exact :=
  by
    apply AF.pi_exact
    intro k _ _ _ _ _ h
    exact (Ac.eval_exact _ (w.col k)) ((Ac.eval_exact _ (w.row k)) h)

variable (X : Ac.pi (fun i => (g i).sky))

lemma cost (k) : w.flat.cost (w.gather X) k =
    (g (w.row k)).cost (X (w.row k)) (w.col k) / w.a (w.row k) := by
  let z := len ((g (w.row k)).C (w.col k))
    (((g (w.row k)).p (w.col k)).incl (((g (w.row k)).p (w.col k)).skim
      (X (w.row k) (w.col k))))
  change w.factor k * z / w.gauge k =
    ((g (w.r k).1).p (w.r k).2).factor * z / (g (w.r k).1).u (w.r k).2 / w.a (w.r k).1
  rw [mul_div_right_comm, w.ratio, mul_div_right_comm _ z, mul_div_right_comm _ z]

lemma tendsto_flat {T : Type*} [TopologicalSpace T] {f : ∀ i, J i → T} {t : I → T} {p : T}
    (hf : ∀ i, Tendsto (f i) (g i).U.f (𝓝 (t i)))
    (ht : Tendsto t U.f (𝓝 p)) :
    Tendsto (fun k => f (w.row k) (w.col k)) V.f (𝓝 p) := by
  apply Tendsto.comp (g := fun ij : Sigma J => f ij.1 ij.2) _ w.r.tendsto
  intro S h
  obtain ⟨B,hB,o,x⟩ := mem_nhds_iff.mp h
  exact U.eventually_bind.mpr ((ht.eventually (o.mem_nhds x)).mono fun i hi =>
    hf i (mem_of_superset (o.mem_nhds hi) hB))

lemma tendsto_raw [Serre.Available.{0}] :
    Tendsto (fun i => (g i).ν ((g i).F (X i)) / ENNReal.ofReal (w.a i)) U.f
      (𝓝 (w.flat.ν (w.flat.F (w.gather X)))) := by
  let f i := (g i).ν ((g i).F (X i)) / ENNReal.ofReal (w.a i)
  let t := limUnder U.f f
  have h : Tendsto f U.f (𝓝 t) := (U.ultra.map _).le_nhds_lim
  have h' := w.tendsto_flat (fun i => ENNReal.Tendsto.div_const
    (b := ENNReal.ofReal (w.a i)) ((g i).tendsto_cost (X i))
    (.inr (ENNReal.ofReal_pos.mpr (w.pos_a i)).ne')) h
  have e : w.flat.ν (w.flat.F (w.gather X)) = t := by
    refine tendsto_nhds_unique (w.flat.tendsto_cost _) (h'.congr fun k => ?_)
    rw [w.cost, ENNReal.ofReal_div_of_pos (w.pos_a _)]
  exact e.symm ▸ h

end Knit
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
