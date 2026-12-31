module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.DotRule
public import OAI.Algebra.Langlands.Resultant.Tester

/-!
# Reading row patterns on a line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}
open Algebra.Langlands.Resultant Filter

/-- A bad locus detected by successive equations in chart frames. -/
def Spark (p : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι]
    (H : Line X) (Bad : Dot X → Prop) : Prop :=
  ∃ P : (x : Dot X) → H.Frame x → Rows ι ι k → Prop,
    -- equations detect
    (∀ x e f, P x e f → (Bad x ↔ ∃ v, v ≠ 0 ∧ f v = 0)) ∧
    -- transitions
    (∀ x e f e' g, P x e f → P x e' g →
      ∃ t : ι → kˣ, e' = e.scale (∏ i, t i)⁻¹ ∧
        ∀ v i, (∀ j < i, f v j = 0) → g v i = t i * f v i) ∧
    -- locally regular readings
    (∀ q : X.Pt, ∃ (c : Chart X) (e : H.Frame c.x)
        (f : (c.A →ₐ[k] k) → Rows ι ι k),
      q ∈ c.range ∧ Regular p f ∧
        ∀ x φ (h : X.map φ c.x = x), P x (e.map φ h) (f φ.hom))

namespace Spark

variable {p : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
variable {H : Line X} {Bad : Dot X → Prop}

private theorem unique (T : Tester k ι) (x : Dot X)
    (m n : H.sheaf.obj x)
    {e e' : H.Frame x} {f g : Rows ι ι k}
    (h : T.reads f (e.coeff m))
    (h' : T.reads g (e'.coeff n))
    (t : ι → kˣ) (eqn : e' = e.scale (∏ i, t i)⁻¹)
    (s : ∀ v i, (∀ j < i, f v j = 0) → g v i = t i * f v i) : m = n := by
  apply e'.coeff_injective
  have a := T.scales (fun i => t i) h h' (fun i => Units.ne_zero _) s
  rw [a, eqn, Line.Frame.coeff_scale]
  simp

theorem section_exists (hs : Spark p ι H Bad) {T : ℕ → Tester k ι}
    (success : Success p k ι T) (dense : Sharp X) [CompactSpace X.Pt]
    (perfect : ∀ c : Chart X, PerfectRing c.A p) :
    ∃ s : Note H, ∀ x : Dot X, s.eval x = 0 ↔ Bad x := by
  obtain ⟨P, detects, transition, loc⟩ := hs
  choose c e f contains regular pattern using loc
  obtain ⟨I,cover⟩ := isCompact_univ.elim_finite_subcover
    (fun q => (c q).range) (fun q => (c q).isOpen_range)
    (fun q _ => Set.mem_iUnion.mpr ⟨q, contains q⟩)
  have inst (q) := perfect (c q)
  obtain ⟨n,hn⟩ := (eventually_all_finset I).mpr
    (fun q _ => success (f q) (regular q)) |>.exists
  let t := T n
  let R (x : Dot X) (m : H.sheaf.obj x) :=
    ∃ a g, P x a g ∧ t.reads g (a.coeff m)
  refine Exists.imp ?_ (DotRule.glue R dense ?_ ?_)
  · intro s hs x
    obtain ⟨a,g,hp,ht⟩ := hs x
    rw [detects _ _ _ hp, ← t.detects ht]
    exact (a.coeffL.map_eq_zero_iff).symm
  · rintro x m l ⟨a,g,hp,ht⟩ ⟨a',g',hp',ht'⟩
    obtain ⟨u,he,h⟩ := transition _ _ _ _ _ hp hp'
    exact unique t x m l ht ht' u he h
  · intro q
    obtain ⟨i,hi,hq⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ q))
    obtain ⟨z,hz⟩ := hn i hi
    obtain ⟨m,hm⟩ := (e i).coeffL.surjective z
    refine ⟨c i, hq, ⟨e i⟩, m, ?_⟩
    intro x φ h
    refine ⟨_, _, pattern i x φ h, ?_⟩
    change (e i).coeff m = z at hm
    rw [Line.Frame.coeff_map, hm]
    exact hz φ.hom

end Spark

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
