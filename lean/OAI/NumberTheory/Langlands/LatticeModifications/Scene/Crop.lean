module

import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
public import OAI.NumberTheory.Langlands.LatticeModifications.At
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Subquivers, cropping, and the span criterion -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open DG CategoryTheory
variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode)
variable {G H : Graph} (f : G.Map A.seed)

@[instance_reducible] def pre : Scene L where
  house := A.house
  seed := G
  eval := A.eval.pre f

def crop : ((A.pre f).sec m).C ⟶ (A.sec m).C :=
  (A.pre f).go m (A.sec m).P.price ((A.gen m).pre f)

/-- The subquiver presents all sections at mode m. -/
def Dense : Prop := IsIso (A.crop m f)

/-- Finite lists of seeds simultaneously squeeze around zero. -/
def Tiny : Prop :=
  ∀ (J : Type) [Finite J] (v : J → A.seed.Obj) {e : ℝ}, 0 < e →
    ∃ z ∈ L.tube, ∀ j, ((A.sec m).P.price z).Ioc (-e) e ((A.gen m).obj (v j))

variable {A}

theorem Ready.pre (h : A.Ready) : (A.pre f).Ready := h

variable [SealLaw]

theorem Ready.crop (h : A.Ready) :
    (A.pre f).At m (A.sec m).P.price ((A.gen m).pre f) 1 (A.crop m f) := by
  apply (h.pre f).transfer (fun _ hz => h.complete m hz)
  exact ⟨_,inferInstance,A.house.P.price,𝟙 A.house.C,A.see m,1,fun _ hz =>
    m.complete (h hz),
    ⟨(A.eval.pre f).postIso (DMap.hId _) ≪≫
      (Graph.Rep.isoPre (h.see m).gen.some f).symm⟩,
    fun z _ => by rw [mul_one]; exact .refl _,
    (h.see m).shows⟩

variable {m}
variable {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}

omit [SealLaw] in
theorem Tiny.faithful (t : A.Tiny m) {r} {F : (A.sec m).C ⟶ D}
    (h : A.Runs m p r F) (i j) :
    Function.Injective (F.h.map (X := (A.gen m).obj i) (Y := (A.gen m).obj j)) := by
  intro a b e
  rw [← sub_eq_zero]
  obtain ⟨z,hz,q⟩ := t Bool (fun | true => i | false => j) (show (0:ℝ) < 1/2 by norm_num)
  apply (h hz).display'.short_zero (q true).1
  · convert (q false).2 using 2; norm_num
  · rw [Functor.map_sub, e, sub_self]

omit [SealLaw] in
theorem Tiny.pull {B : Scene L} {n} (t : B.Tiny n)
    {F : (A.sec m).C ⟶ (B.sec n).C}
    {e : A.seed.Map B.seed} {r}
    (h : A.At m (B.sec n).P.price ((B.gen n).pre e) r F) :
    A.Tiny m := by
  intro J _ v _ ε
  obtain ⟨z,hz,q⟩ := t J (e.obj ∘ v) ε
  refine ⟨z, hz, fun j => ?_⟩
  let i := (Graph.Rep.isoAt h.gen.some (v j)).symm
  let P := (B.sec n).P.price z
  exact ⟨(h.shows hz).high_iff.mp (P.high_iso (q j).1 i),
    (h.shows hz).low_iff.mp (P.low_iso (q j).2 i)⟩


theorem Tiny.pre (t : A.Tiny m) (h : A.Ready) : (A.pre f).Tiny m :=
  t.pull (h.crop m f)

/-- Every index has a representative with transport of edges given by
formal operations in the small graph; then the small graph suffices.
Note the criterion is calculated just in the large seal, hence may use
any detecting pencil there. -/
theorem dense (h : A.Ready) (t : A.Tiny m) (r : (A.gen m).Resolves f) :
    A.Dense m f := by
  have k := h.crop m f
  have := (k.shows (tube_nonempty L).choose_spec).reflectsIsomorphisms
  obtain ⟨Z,⟨c⟩,⟨d⟩⟩ := r.complete _ _ k.gen.some ((t.pre f h).faithful k.shows)
  exact (h.pre f).iso_of_split h f k _ c d

theorem Ready.crop_id (h : A.Ready) (m) :
    A.crop m (.id _) = 𝟙 (A.sec m).C :=
  h.unique (fun _ hz => h.complete m hz) (h.crop m (.id _)) (.refl ..)

theorem Ready.crop_comp (h : A.Ready) (m) (e : H.Map G) :
    A.crop m (e.comp f) = (A.pre f).crop m e ≫ A.crop m f := by
  apply (h.pre (e.comp f)).unique (fun _ hz => h.complete m hz) (h.crop m _)
  exact (((h.pre f).crop m e).post (h.crop m f).shows).of_iso
    (Graph.Rep.isoPre (h.crop m f).gen.some e)

theorem dense_id (h : A.Ready) (m) : A.Dense m (.id _) := by
  unfold Dense
  rw [h.crop_id m]
  exact inferInstanceAs (IsIso (𝟙 (A.sec m).C))

variable {f}

theorem Dense.comp {e : H.Map G} (d : A.Dense m f) (d' : (A.pre f).Dense m e)
    (h : A.Ready) : A.Dense m (e.comp f) := by
  unfold Dense at *
  rw [h.crop_comp]
  exact inferInstanceAs (IsIso ((A.pre f).crop m e ≫ A.crop m f))

section
variable (A) (f) (m) (p)

/-- Gate property requested only on the small seed. -/
def Part (g : G.Rep D.Obj) (r : ℝ) (F : (A.sec m).C ⟶ D) : Prop :=
  A.Runs m p r F ∧ Nonempty (((A.gen m).pre f).post F.h ≅ g)

/-- Outgoing gate determined on a small seed. -/
def part (g : G.Rep D.Obj) : (A.sec m).C ⟶ D :=
  Classical.epsilon (fun F => ∃ r, A.Part m f p g r F)
end


variable {g : G.Rep D.Obj} {r s : ℝ} {F F' : (A.sec m).C ⟶ D}

theorem Part.crop (a : A.Part m f p g r F) (h : A.Ready) :
    (A.pre f).At m p g r (A.crop m f ≫ F) := by
  simpa using ((h.crop m f).post a.1).of_iso a.2.some

omit [SealLaw] in
theorem Dense.iso (d : A.Dense m f) : IsIso (A.crop m f) := d

namespace Dense
variable (d : A.Dense m f) (h : A.Ready)
include d h

theorem of_crop (a : (A.pre f).At m p g r (A.crop m f ≫ F)) :
    A.Part m f p g r F := by
  constructor
  · intro z hz
    have := d.iso
    have := ((h.crop m f).shows hz).inv.trans (a.shows hz)
    simpa using this
  · exact ⟨(Graph.Rep.isoPost (h.crop m f).gen.some F.h).symm ≪≫
      (((A.pre f).gen m).postIso (DMap.hComp _ _).symm) ≪≫ a.gen.some⟩

variable (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
include hp

theorem unique (a : A.Part m f p g r F) (b : A.Part m f p g s F') : F = F' := by
  have := d.iso
  exact (cancel_epi (A.crop m f)).mp ((h.pre f).unique hp (a.crop h) (b.crop h))

theorem part_eq (a : A.Part m f p g r F) : A.part m f p g = F := by
  obtain ⟨t,b⟩ := Classical.epsilon_spec (p := fun F => ∃ r, A.Part m f p g r F) ⟨F, r, a⟩
  exact d.unique h hp b a

theorem part {K} (a : (A.pre f).At m p g r K) :
    A.Part m f p g r (A.part m f p g) := by
  have := d.iso
  have b : A.Part m f p g r (inv (A.crop m f) ≫ K) := by
    apply d.of_crop h
    simpa
  rwa [d.part_eq h hp b]

theorem transfer (a : (A.pre f).Match m p g r) : A.Part m f p g r (A.part m f p g) :=
  d.part h hp ((h.pre f).transfer hp a)

end Dense
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
