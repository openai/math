module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Tune
public import OAI.Algebra.Langlands.Resultant.Tester

/-!
# Perfect-regular rows of notes on a tuned chart
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {p n d : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

local notation "Te" => WittVector.teichmuller p
local notation "V" => Lat.Vec p n

namespace Ribbon

variable {w : Stave s d} {x : X A} {y : X B}
  {ι : Type} [Fintype ι]

open Algebra.Langlands.Resultant

variable (A) in
def air (v : ι → Witness.Vec p n k) (z : ι → A) : V A :=
  aspen (Witness.mix (Witness.map (algebraMap k A) ∘ v) z)

variable (v : ι → Witness.Vec p n k)

local notation "K" => CommAlgCat.of k k

lemma air_k (z : ι → k) : air K v z = aspen (Witness.mix v z) := by
  change aspen (Witness.mix (Witness.map (RingHom.id k) ∘ v) z) = _
  simp [Function.comp_def]

section
omit [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

lemma air_scale (z : ι → A) (c : A) :
    air A v (c • z) = Te c • air A v z := by
  simp only [air,mix_scale,map_smul]

lemma air_map (φ : A ⟶ B) (z : ι → A) :
    air B v (φ.hom ∘ z) = Lat.mapVec φ.hom.toRingHom (air A v z) := by
  have h : Witness.map (algebraMap k B) ∘ v =
      Witness.map φ.hom.toRingHom ∘ (Witness.map (algebraMap k A) ∘ v) := by
    have e : φ.hom.toRingHom.comp (algebraMap k A) = _ := φ.hom.comp_algebraMap
    rw [← e]
    funext i; exact vmap_comp ..
  unfold air
  rw [h, ← aspen_map, ← mix_map]
  rfl

lemma Starts.slot (hw : w.Starts) (x : X A) (z : ι → A) :
    air A v z ∈ w.slot x 0 := by
  unfold Ribbon.slot
  rw [hw]
  exact bole_std _

end

/-- Over the chart, get rows regular and adapted to the tuned frames. -/
lemma score (hw : w.Starts) (t : Tune w x) :
    ∃ f : (A →ₐ[k] k) → Rows ι (Fin d) k, Regular p f ∧
      ∀ y (φ : A ⟶ K) (e : X.map φ x = y) (z : ι → k),
        (t.map φ e).Plays (air K v z) (f φ.hom z) := by
  choose f plays using fun (φ : A →ₐ[k] k) (z : ι → k) =>
    (t.map (CommAlgCat.ofHom φ : A ⟶ K) rfl).exists_plays _ (hw.slot v _ z)
  have spec (y) (φ : A ⟶ K) (e : X.map φ x = y) (z : ι → k) :
      (t.map φ e).Plays (air K v z) (f φ.hom z) := by
    subst y; exact plays _ _
  refine ⟨f, ⟨?_, ?_⟩, spec⟩
  · intro φ c z
    refine (plays φ (c • z)).unique ?_
    rw [air_scale]
    exact (plays φ z).scale c
  · intro C _ _ _ φ z
    let D := CommAlgCat.of k C
    let g : A ⟶ D := CommAlgCat.ofHom φ
    obtain ⟨r,hr⟩ := (t.map g rfl).exists_plays _ (hw.slot v _ z)
    refine ⟨r, fun ψ => ?_⟩
    let j : D ⟶ K := CommAlgCat.ofHom ψ
    have h := hr.map j rfl
    rw [← air_map, Tune.map_map] at h
    exact h.unique (spec ..)

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
