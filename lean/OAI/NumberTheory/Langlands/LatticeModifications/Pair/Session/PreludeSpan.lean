module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Whisper
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending a session pairing to a bilinear form

On any Good Session (no need for full Deal), the Session.pair scalar
at every pair of quoted charges is realized by *a single bilinear
functional*. Values outside the span need not be meaningful. Its
complexification is therefore an intrinsic pairing on the complex spans.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session

open Filter Topology

lemma extension : ∃ f : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ a r, Tendsto a atTop (𝓝 r) → f a = r := by
  let S : Submodule ℝ (ℕ → ℝ) := {
    carrier := {a | ∃ r, Tendsto a atTop (𝓝 r)}
    zero_mem' := ⟨_, tendsto_const_nhds⟩
    add_mem' := by rintro a b ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.add k⟩
    smul_mem' := by rintro c a ⟨_,h⟩; exact ⟨_,h.const_mul c⟩ }
  choose z hz using fun a : S => (show ∃ _, _ from a.property)
  let g : S →ₗ[ℝ] ℝ := {
    toFun := z
    map_add' a b := tendsto_nhds_unique (hz _) ((hz a).add (hz b))
    map_smul' c a := tendsto_nhds_unique (hz _) ((hz a).const_mul c) }
  obtain ⟨f,h⟩ := g.exists_extend
  refine ⟨f,fun a r hr => ?_⟩
  exact (LinearMap.congr_fun h ⟨a,r,hr⟩).trans (tendsto_nhds_unique (hz _) hr)


variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
  {g : Session x y} {χ : b.cat → ℝ} {ψ : c.cat → ℝ}

def Claim (g : Session x y) (χ : b.cat → ℝ) : Prop :=
  ∃ K, ∃ p : Chord x, p.Valid g χ K

section
variable [QuantAPI]

lemma evaluate (h : g.Good) (e : Claim g.swap ψ) :
    ∃ f : (b.cat → ℝ) →ₗ[ℝ] ℝ, ∀ χ, Claim g χ → f χ = g.pair χ ψ := by
  obtain ⟨L,q,hq⟩ := e
  obtain ⟨f,hf⟩ := extension
  choose u hu using h.requests
  let l : (b.cat → ℝ) →ₗ[ℝ] (ℕ → ℝ) := {
    toFun a n := q.sample x L (u n) a
    map_add' a b := by ext; simp [Chord.sample]; ring
    map_smul' c a := by ext; simp [Chord.sample]; ring }
  refine ⟨f.comp l,?_⟩
  rintro χ ⟨_,_,hp⟩
  exact hf _ _ ((h.bracket_iff hp hq u hu).mp (h.bracket_pair hp hq))

end

/-- Realization of all raw results. -/
@[expose] public def Prelude (g : Session x y)
    (f : (b.cat → ℝ) →ₗ[ℝ] (c.cat → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃χ ψ r⦄, g.Result χ ψ r → f χ ψ = r


variable [QuantAPI]

public theorem Good.prelude (h : g.Good) : ∃ f, g.Prelude f := by
  suffices e : ∃ f : (b.cat → ℝ) →ₗ[ℝ] (c.cat → ℝ) →ₗ[ℝ] ℝ,
      ∀ (i : Subtype (Claim g)) (j : Subtype (Claim g.swap)), f i j = g.pair i j by
    obtain ⟨f,hf⟩ := e
    refine ⟨f, fun χ ψ r hr => Eq.trans ?_ (h.unique hr).symm⟩
    obtain ⟨_,_,_,_,hp,hq,-⟩ := hr
    exact hf ⟨_,_,_,hp⟩ ⟨_,_,_,hq⟩
  apply bilinear_table
  · intro j
    obtain ⟨l,hl⟩ := evaluate h j.property
    exact ⟨l, fun i => hl _ i.property⟩
  · intro i
    obtain ⟨l,hl⟩ := evaluate h.swap (ψ := i) (by simpa using i.property)
    exact ⟨l, fun j => (hl _ j.property).trans (h.pair_swap ..).symm⟩

public theorem Prelude.quotes (h : g.Good) {f} (a : g.Prelude f) {K L}
    (qx : Quotes g.bank x χ K) (qy : Quotes g.bank y ψ L) :
    f χ ψ = g.pair χ ψ := by
  obtain ⟨_,hp⟩ := h.chord qx
  obtain ⟨_,hq⟩ := h.swap.chord qy
  exact a (h.pair_result hp hq)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
