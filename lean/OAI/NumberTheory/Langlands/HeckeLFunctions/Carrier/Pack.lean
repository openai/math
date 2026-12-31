module

public import OAI.NumberTheory.Langlands.ColorMark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Merger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory

/-! A definite-approximation actor on one unary word. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Shadow Forms Pairing CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k} {m : Metering K}
  [Points.HeightAPI k] [Points.AccessAPI k]

public theorem pack (v : m.Valid) (mv : m.Moves) (im : m.Imprints) (x : ℕ → K.H) :
    ∃ (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] K.R),
      (∀ a, K.s.Strict (ρ a)) ∧
      (∃ J, ∀ a, ρ a ∈ K.g.model.onWord J) ∧
      ∀ j, ∃ p : ℕ → Phi R,
        Tendsto (fun l => m.remainder ρ (p l) (x j)) atTop (𝓝 0) := by
  let b := K.ord 1
  let B := K.g.stage b.c
  let e := K.eval b 1
  choose p tp using fun j => im (x j)
  choose s fs hs using fun j l => (p j l).finite_supp
  obtain ⟨f, hf, _, J, hJ⟩ :=
    (mv.merges b.c (show (1 : ℕ) ≠ 0 from one_ne_zero)).store ∅ (⋃ j, ⋃ l, s j l)
    (Set.countable_iUnion fun j => Set.countable_iUnion fun l => (fs j l).countable)
  let A := (B.word J).comap f.map
  let R := CommAlgCat.of k A
  let inc : R ⟶ K.A b := CommAlgCat.ofHom A.val
  let σ := e.comp inc.hom
  let g := f.atModel 1
  let ρ := g.comp σ
  have he : ∀ a, K.s.Strict (e a) := v.toValid.strict b _
  have hσ : ∀ a, K.s.Strict (σ a) := fun _ => he _
  have r (a) : e (f.map (inc a)) = ρ a := f.read_map _ 1
  have hρ (a) : K.s.Strict (ρ a) := r a ▸ he _
  refine ⟨R, ρ, hρ, ⟨J, fun a => ?_⟩, fun j => ?_⟩
  · rw [← r]
    exact ((B.mem_word _ _).mp a.2).supp 1
  choose q hq using fun l => hs j l inc Subtype.val_injective (by
    intro y hy
    exact ⟨⟨y, hJ y (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨l, hy⟩⟩)⟩, rfl⟩)
  have := v.regular
  have : K.meter.Carries K.meter.height := v.total
  have re : K.meter.Rational e := fun a => (he a).rat
  have through : K.meter.Through K.meter 1 g :=
    ⟨zero_le_one, map_one _, fun _ _ => map_mul _ _ _, hf.compat.rat,
      0, fun a ha => by
        rw [one_mul, show K.meter.height (g a) = K.meter.height a from hf.compat.height ha,
          sub_self, abs_zero]⟩
  refine ⟨q, ?_⟩
  have lim : Tendsto (fun l => dist ((m.marking b).put (p j l)) ((m.marking b).embed (x j)) ^ 2)
      atTop (𝓝 0) := by simpa using (tendsto_iff_dist_tendsto_zero.mp (tp j)).pow 2
  refine lim.congr (fun l => ?_)
  have qeq : K.meter.q ρ (q l) = K.q b 1 (p j l) := by
    rw [through.q (re.comp inc) (fun _ => rfl), one_mul, re.q_comp, hq]
  have veq : m.vmap ρ (q l) = m.shadow b 1 (p j l) :=
    (hf.compat.vmap σ hσ hρ (q l)).trans
      ((v.vmap_comp e he inc (q l)).trans (congrArg (m.vmap e) (hq l)))
  rw [v.inner_scheme]
  change _ = K.meter.q ρ _ + _ - _
  rw [qeq, veq]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
