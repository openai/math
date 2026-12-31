module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Burn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reset
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Covariance from restriction tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

variable {R S H : Arith} {G : Type} [Group G] [TopologicalSpace G]
  [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

variable {X Y : S.Bundle}

/-- Test with slice quotient maps. A single direction of factorization,
both on a cell and on its complement, detects a projector. -/
lemma test_filter (F : AF S.G S.G) {x : Slices G X} {y : Slices G Y}
    (p : x.Valid) (q : y.Valid)
    {i : Mor (F X.gen) Y.gen} {e d : Set G} (t : Thin e) (u : Thin d)
    (j : ∃ z, i ≫ₐ y.g d = F.map (x.g e) ≫ₐ z)
    (k : ∃ z, i ≫ₐ y.g dᶜ = F.map (x.g eᶜ) ≫ₐ z) :
    Patch i i (F.map (x.filter e)) (y.filter d) := by
  obtain ⟨_,j⟩ := j
  obtain ⟨_,k⟩ := k
  apply q.ext u
  · rw [Mor.seq_assoc,Mor.seq_assoc,q.filter_g u,j,← Mor.seq_assoc,← F.map_seq,p.filter_g t]
  · rw [Mor.seq_assoc,Mor.seq_assoc,q.off u,k,← Mor.seq_assoc,← F.map_seq,p.off t]
    simp
/-- Two natural arrow families compared along subquotients. -/
lemma wire_ext {I : Type} {W : I → R.Bundle} (r : Reach W)
    {C : Ac} [Abel C] {U V : R.Bundle → C}
    (a : ∀ {X Y : R.Bundle}, Mor X.obj Y.obj → Mor (U X) (U Y))
    (b : ∀ {X Y : R.Bundle}, Mor X.obj Y.obj → Mor (V X) (V Y))
    (s : ∀ {X Y Z : R.Bundle} {i : Mor X.obj Y.obj} {j : Mor Y.obj Z.obj},
      ShortExactA i j → (b i).Monic ∧ (a j).Epic)
    (g h : ∀ X, Mor (U X) (V X))
    (ng : ∀ X Y f, Patch (a f) (b f) (g X) (g Y))
    (nh : ∀ X Y f, Patch (a f) (b f) (h X) (h Y))
    (w : ∀ i, g (W i) = h (W i)) : ∀ X, g X = h X := by
  refine r _ w fun X Y Z i j k z => ?_
  obtain ⟨u,v⟩ := s k
  exact ⟨u.cancel.mp (by rw [ng,nh,z]),v.cancel.mp (by rw [← ng,← nh,z])⟩
variable {C : Ac} [Tensor C] {F : TFun C H.B} {D : TFun C S.B}
    {j : R.AddMap H} {m : BasedMap F D} {n : BasedTMap D D}
    (r : Reset m n) {d : Drum G (via j m.toAddMap)}

abbrev Flashed (r : Reset m n) (d : Drum G (via j m.toAddMap)) (e f : Set G) X :=
  r.Sends (j.bundle X) ((d.roll X).filter e) ((d.roll X).filter f)

lemma flash_all (h : d.Even) (v : d.Valid) {I : Type} {W : I → R.Bundle} (k : Reach W)
    {e f : Set G} (t : Thin e) (u : Thin f)
    (w : ∀ i, Flashed r d e f (W i)) : ∀ X, Flashed r d e f X := by
  let a := via j m.toAddMap
  let b {X Y : R.Bundle} (g : Mor X.obj Y.obj) :=
    (a.bundle X).map (a.bundle Y) (a.map g)
  let l X := (keyAt r (j.bundle X)).hom
  have key (X Y : R.Bundle) (g : Mor X.obj Y.obj) :
      Patch (n.g.map (b g)) (b g) (l X) (l Y) := by
    have eq : b g = m.g.map ((j.bundle X).map (j.bundle Y) (j.c.map g)) :=
      m.bundle_map ..
    rw [eq]
    exact (r.key.natural _).symm
  refine wire_ext k (fun g => n.g.map (b g)) b ?_ _ _
    (fun X Y g => ((h.slide v g t).map n.g).seq (key X Y g))
    (fun X Y g => (key X Y g).seq (h.slide v g u)) w
  intro X Y Z i o s
  exact ⟨(Bundle.monic_map_iff ..).mpr (a.exactC s).monic,
    n.exactG.map_epic (Bundle.epic_map _ _ (a.exactC s).epic)⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
