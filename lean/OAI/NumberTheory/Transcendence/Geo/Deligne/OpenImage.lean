module

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
import OAI.NumberTheory.Transcendence.Geo.PD.CompactPair
import OAI.NumberTheory.Transcendence.Geo.PD.An

/-!
# Open subset image

Purely topological input: the ordinary cohomology coming from a compact
manifold is unchanged by proper modification away from the open part.
-/

public section

open Function CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable [Poincare] {R : Type} [Field R] {i : ℤ} {d : ℕ}


section Topological

variable {U X Y D E : Type}
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E]
    [Plots U] [Plots X] [Plots Y]

lemma CompactPair.range_pullH_le
    {j : C(U, X)} {k : C(U, Y)} {b : C(D, X)} {c : C(E, Y)}
    (p : CompactPair b j d) (q : CompactPair c k d)
    (dx : PureDim X d) (dy : PureDim Y d)
    (hj : ∀ x, HolIsoAt j x) (hk : ∀ y, HolIsoAt k y)
    (f : C(X, Y)) (fk : f.comp j = k)
    (r : C(D,E)) (e : f.comp b = c.comp r)
    (fy : MVFinite Y) (fe : MVFinite E) :
    LinearMap.range (pullH R j i) ≤ LinearMap.range (pullH R k i) := by
  rintro _ ⟨x,rfl⟩
  let n : ℤ := 2*d-i
  have h : i+n=2*d := by unfold n; omega
  have := q.compact
  obtain ⟨y,hy⟩ := (isInverse_compact R q.regular dy fy h).bijective_left.surjective
    (compactTrace R X d ∘ₗ cupH h x ∘ₗ pullH R f n)
  refine ⟨y, (q.isInverse R fy fe h).bijective_left.injective ?_⟩
  ext v
  rw [q.dualPair_pullH dy hk, ← p.dualPair_relPullH h q f r e (.id U) fk bijective_id (fun _ => .id)
      _ v, pullH_id, LinearMap.id_apply]
  rw [p.dualPair_pullH dx hj, πH_relPullH]
  exact DFunLike.congr_fun hy _

end Topological

variable [AnRegular]
    {S : Scheme.{0}} (s : S.pt ℂ) {X Y U : SFT S}
    [Smooth X.π] [Smooth Y.π] [IsProper X.π] [IsProper Y.π]

lemma range_pullH_an_le_of_modification (j : U ⟶ X) (k : U ⟶ Y)
    [IsOpenImmersion j.hom] [IsOpenImmersion k.hom]
    (dx : ∀ x, X.π.rdim x = d) (dy : ∀ y, Y.π.rdim y = d)
    (f : X ⟶ Y) (fk : j ≫ f = k)
    (finv : f.hom ⁻¹' Set.range k.hom ⊆ Set.range j.hom) :
    LinearMap.range (pullH R (j.an s) i) ≤ LinearMap.range (pullH R (k.an s) i) := by
  have : Smooth U.π := by rw [← j.over]; infer_instance
  have du (x) : U.π.rdim x = d := by
    rw [← j.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, dx]
  obtain ⟨D,b,p⟩ : ∃ D, ∃ b : D ⟶ X, SFT.PDPair b j d :=
    ⟨_, _, j.truePair_vanishingIdeal, inferInstance, inferInstance, du⟩
  obtain ⟨E,c,q⟩ : ∃ E, ∃ c : E ⟶ Y, SFT.PDPair c k d :=
    ⟨_, _, k.truePair_vanishingIdeal, inferInstance, inferInstance, du⟩
  have im : (f.an s) ⁻¹' Set.range (k.an s) ⊆ Set.range (j.an s) := by
    rw [k.range_an, j.range_an]
    intro x hx
    apply finv
    rw [Set.mem_preimage, SFT.mem_anSet,
      show (f.an s x).val = f.hom.pt x.val from rfl, Scheme.pt.support_pt] at hx
    exact hx
  rw [q.toTruePair.range_an, p.toTruePair.range_an, Set.preimage_compl,
    Set.compl_subset_compl] at im
  choose r hr using show ∀ x, ∃ y, c.an s y = f.an s (b.an s x) from
    fun x => im (Set.mem_range_self x)
  have cr : Continuous r := by
    rw [(q.toTruePair.closed_an s).isEmbedding.continuous_iff,
      show c.an s ∘ r = f.an s ∘ b.an s from funext hr]
    exact (f.an s).continuous.comp (b.an s).continuous
  refine (p.compactPair s).range_pullH_le (q.compactPair s)
    (fun x => dx _ ▸ X.π.hasDim_an x) (fun y => dy _ ▸ Y.π.hasDim_an y)
    (j.hom.holIsoAt_an j.over) (k.hom.holIsoAt_an k.over)
    (f.an s) ?_ ⟨r,cr⟩ (ContinuousMap.ext fun x => (hr x).symm)
    (Y.mvFinite s) (E.mvFinite s)
  rw [← fk, SFT.comp_an]

end OAI.NumberTheory.Transcendence.Betti
