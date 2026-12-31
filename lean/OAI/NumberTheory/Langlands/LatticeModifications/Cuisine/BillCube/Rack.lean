module

public import OAI.NumberTheory.Langlands.Cube.Round.Clear
public import OAI.NumberTheory.Langlands.RevenueAcross
public import OAI.NumberTheory.Langlands.LatticeModifications.Assembly.Aggregated
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause

/-!
# Gap-test clearance transfers for cubes of assemblies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube Filter
open scoped Ac

variable {n : ℕ} {C : Ac} [Abel C] [Measured C] {M : Type*}
  [GeneralizedBooleanAlgebra M]

structure BillCube (Ω : M) (V : Vtx n → C) (K : ∀ s, M → Sb (V s))
    (e : ∀ s t, Edge s t → Mor (V s) (V t))
    (X : Vtx n → C) (d : ∀ s t, Edge s t → Mor (X s) (X t))
    (b : ∀ s, M → Mor (V s) (X s)) : Prop where
  pays (s) : ∃ μ, Assembly Ω (K s) μ (b s)
  natural (s t) (g : Edge s t) (a : M) : e s t g ≫ₐ b t a = b s a ≫ₐ d s t g

variable {Ω : M} {V : Vtx n → C} {K : ∀ s, M → Sb (V s)}
    {e : ∀ s t, Edge s t → Mor (V s) (V t)}
    {X : Vtx n → C} {d : ∀ s t, Edge s t → Mor (X s) (X t)}
    {b : ∀ s, M → Mor (V s) (X s)} {k : ℕ}

namespace BillCube

variable {D : Ac} [Abel D] [Measured D]
    {V' : Vtx n → D} {K' : ∀ s, M → Sb (V' s)}
    {e' : ∀ s t, Edge s t → Mor (V' s) (V' t)}
    {X' : Vtx n → D} {d' : ∀ s t, Edge s t → Mor (X' s) (X' t)}
    {b' : ∀ s, M → Mor (V' s) (X' s)}

theorem clears_iff [LengthComplete C] [LengthComplete D]
    (h : BillCube Ω V K e X d b) (h' : BillCube Ω V' K' e' X' d' b')
    {F : AF C D} (hf : F.Scales 1) (i : ∀ s, IsoA (F (V s)) (V' s))
    (kern : ∀ s a, F.atSub (i s) (K s a) = K' s a)
    (comm : ∀ s t g, F.map (e s t g) ≫ₐ (i t).hom = (i s).hom ≫ₐ e' s t g) :
    Round.Clear X d k ↔ Round.Clear X' d' k := by
  choose μ hm using h.pays
  choose ν hn using h'.pays
  choose j hj using fun s => (hm s).iso_across (hn s) hf (i s) (kern s)
  refine Round.clear_across hf.exact hf.faithful_one j (fun s t g => ?_)
  rw [← F.atMor_eq_iff]
  exact (hn s).square_across (hj s) (hj t) (h.natural s t g) (h'.natural s t g)
    (by rw [F.atMor_eq_iff]; exact comm ..)

theorem forward [LengthComplete C]
    (h : BillCube Ω V K e X d b) {F : AF C D} (hf : F.Scales 1) :
    BillCube Ω (fun s => F (V s)) (fun s a => F.sub (K s a))
      (fun s t g => F.map (e s t g)) (fun s => F (X s))
      (fun s t g => F.map (d s t g)) (fun s a => F.map (b s a)) where
  pays s := by obtain ⟨_,hh⟩ := h.pays s; exact ⟨_,Pair.scale_assembly hh hf⟩
  natural s t g a := by rw [← F.map_seq, ← F.map_seq, h.natural]

theorem compare [LengthComplete C] [LengthComplete D]
    (h : BillCube Ω V K e X d b) (h' : BillCube Ω V' K' e' X' d' b')
    {E : Ac} [Abel E] [Measured E] [LengthComplete E]
    {F : AF C E} {G : AF D E} (hf : F.Scales 1) (hg : G.Scales 1)
    (i : ∀ s, IsoA (F (V s)) (G (V' s)))
    (kern : ∀ s a, F.atSub (i s) (K s a) = G.sub (K' s a))
    (comm : ∀ s t g, F.map (e s t g) ≫ₐ (i t).hom = (i s).hom ≫ₐ G.map (e' s t g)) :
    Round.Clear X d k ↔ Round.Clear X' d' k :=
  (h.clears_iff (h'.forward hg) hf i kern comm).trans
    (Round.clear_map_iff hg.exact hg.faithful_one ..)

end BillCube

open scoped Topology
universe u v

/-- Transfer clearance from rows, through a comparison in a third category.

`R` is the sample of the row bases themselves. The row bill values
need not be bounded a priori; we build their samples during the proof.

Inputs outside the bill clauses:

* `rev`: revenue for the *destination*;
* `kern`: agreement of the destination kernels with the sample;
* `comm`: square on bases;
* `cost`: length match.

No uniformity of assembly partitions is hypothesized.
-/
theorem BillCube.clear_of_rows [LengthComplete C]
    (h : BillCube Ω V K e X d b)
    {I : Type u} {U : UFrame I} {D : I → Ac.{v}}
    [∀ i, Abel (D i)] [∀ i, Measured (D i)] [Serre.Available.{max u v}]
    [LengthComplete (U.ranked D).cat]
    (R : Vtx n → (U.ranked D).cat)
    (L : ∀ i s, M → Sb ((R s).rep i))
    (u : ∀ i s t, Edge s t → Mor ((R s).rep i) ((R t).rep i))
    (Y : ∀ i, Vtx n → D i)
    (w : ∀ i s t, Edge s t → Mor (Y i s) (Y i t))
    (a : ∀ i s, M → Mor ((R s).rep i) (Y i s))
    (rows : ∀ᶠ i in U.f,
      LengthComplete (D i) ∧ (∀ s, Resolves (L i s)) ∧
      BillCube Ω (fun s => (R s).rep i) (L i) (u i) (Y i) (w i) (a i))

    {μ : Vtx n → M → ℝ} (rev : ∀ s, Revenue (K s) (μ s))
    (cost : ∀ s, Tendsto (fun i => len _ (Y i s)) U.f (𝓝 (μ s Ω)))
    {E : Ac} [Abel E] [Measured E] [LengthComplete E]
    {F : AF (U.ranked D).cat E} {G : AF C E} (hf : F.Scales 1) (hg : G.Scales 1)
    (i : ∀ s, IsoA (F (R s)) (G (V s)))
    (kern : ∀ s m, F.atSub (i s) ((U.ranked D).sub (R s) (fun j => L j s m)) = G.sub (K s m))
    (comm : ∀ s t g, F.map ((U.ranked D).map (R s) (R t) (fun j => u j s t g)) ≫ₐ (i t).hom =
      (i s).hom ≫ₐ G.map (e s t g))
    (clear : ∀ᶠ j in U.f, Round.Clear (Y j) (w j) k) :
    Round.Clear X d k := by
  let P := U.ranked D
  have ok (s) : P.ok (fun j => Y j s) :=
    ⟨_,(cost s).eventually (ge_mem_nhds (lt_add_one _))⟩
  let A s := P.obj _ (ok s)
  have agg : BillCube Ω R (fun s m => P.sub (R s) fun j => L j s m)
      (fun s t g => P.map (R s) (R t) fun j => u j s t g) A
      (fun s t g => P.map (A s) (A t) fun j => w j s t g)
      (fun s m => P.map (R s) (A s) fun j => a j s m) := by
    constructor
    · intro s
      refine ⟨μ s, ?_⟩
      let t j := Classical.epsilon fun ν => Assembly Ω (L j s) ν (a j s)
      refine Assembly.of_aggregate (ν := t) ?_ ?_ ?_
      · exact rows.mono fun j hr =>
          ⟨Classical.epsilon_spec (hr.2.2.pays s), hr.2.1 s, hr.1⟩
      · exact tendsto_nhds_unique (U.ranked_transfers D (A s)) (cost s)
      · apply (revenue_across hf (i s) (kern s)).mpr
        exact (revenue_across hg (.refl _) (by simp)).mp (rev s)
    · intro s t g m
      rw [← P.map_seq, ← P.map_seq]
      exact P.map_congr_ae _ _ (rows.mono fun _ hr => hr.2.2.natural s t g m)
  exact (agg.compare h hf hg i kern comm).mp (Round.Clear.of_aggregate _ _ _ clear)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
