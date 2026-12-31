module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Sealing via a display instead

Used in particular to present the paid venue even on a single offered probe
via a light reading that offer. Even arrows on that graph can be added,
provided they are available in the paid venue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab Probe

section
variable {C D : Type} [Category C] [Category D] {G : Graph}
    {f : C ⥤ D} {g : D ⥤ C}

/-- Split pair. Left cancellation on generators. Get an inverse there. -/
private lemma splitRep (u : f ⋙ g ≅ 𝟭 C)
    (x : G.Rep D)
    (faith : ∀ i j, Function.Injective (g.map (X := x.obj i) (Y := x.obj j)))
    (onto : ∀ i, ∃ y, Nonempty (f.obj y ≅ x.obj i)) :
    Nonempty (x.post (g ⋙ f) ≅ x) := by
  -- On objects in the image we can lift the split iso.
  have can (y : C) : g.map (f.map (u.hom.app y)) = u.hom.app (g.obj (f.obj y)) := by
    erw [← cancel_mono (u.hom.app y)]
    exact u.hom.naturality _
  have liftObj (i) : ∃ e : f.obj (g.obj (x.obj i)) ≅ x.obj i,
      g.map e.hom = u.hom.app (g.obj (x.obj i)) := by
    obtain ⟨y,⟨a⟩⟩ := onto i
    refine ⟨f.mapIso (g.mapIso a.symm ≪≫ u.app y) ≪≫ a,?_⟩
    have n := u.hom.naturality (g.map a.inv)
    change g.map (f.map (g.map a.inv ≫ u.hom.app y) ≫ a.hom) = _
    erw [g.map_comp,f.map_comp,g.map_comp,can,n,Category.assoc,← g.map_comp,
      Iso.inv_hom_id,g.map_id,Category.comp_id]
  choose e he using liftObj
  refine ⟨Graph.Rep.isoMk e fun {i j} h => ?_⟩
  change f.map (g.map (x.map h)) ≫ (e j).hom = _
  apply (cancel_epi (e i).inv).mp
  apply faith
  erw [g.map_comp,g.map_comp,g.map_comp,g.map_comp,he,he]
  exact congrArg (_ ≫ ·) (u.hom.naturality _)
end

variable {ι : Type} {L : Lab ι} {A B : Scene L} {c : Seal.Mode} {G : Graph}
variable {e : G.Map A.seed}

theorem crop_see [SealLaw] (a : A.Ready) (c : Seal.Mode) (e : G.Map A.seed) :
    A.crop c e ≫ A.see c = (A.pre e).see c :=
  (a.pre e).unique (fun _ hz => c.complete (a hz))
    (((a.crop c e).post (a.see c).shows).of_iso (Graph.Rep.isoPre (a.see c).gen.some e))
    ((a.pre e).see c)

private theorem is_iso [SealLaw] (a : A.Ready) (b : B.Ready)
    (d : A.Dense c e) (t : A.Tiny c)
    (k : G.Map B.seed) (surj : Function.Surjective k.obj)
    {g : (B.sec c).C ⟶ (A.sec c).C}
    (h : B.Part c k (A.sec c).P.price ((A.gen c).pre e) 1 g) :
    IsIso g := by
  obtain ⟨showing,⟨compat⟩⟩ := h
  -- B is tiny too
  have tiny : B.Tiny c := by
    intro J _ v _ ε
    choose u hu using fun j => surj (v j)
    obtain ⟨z,hz,q⟩ := t J (e.obj ∘ u) ε
    refine ⟨z,hz,fun j => ?_⟩
    rw [← hu j]
    let i := (Graph.Rep.isoAt compat (u j)).symm
    let P := (A.sec c).P.price z
    exact ⟨(showing hz).high_iff.mp (P.high_iso (q j).1 i),
      (showing hz).low_iff.mp (P.low_iso (q j).2 i)⟩
  -- Get right inverse by lifting
  have right : ∃ f, A.Part c e (B.sec c).P.price ((B.gen c).pre k) 1 f ∧ f ≫ g = 𝟙 _ := by
    obtain ⟨x,y⟩ := (a.pre e).lift (fun _ hz => b.complete c hz)
      (fun _ hz => a.complete c hz) showing
      (by rw [one_mul]; exact (a.crop c e).of_iso compat.symm)
      (r := 1) (F := A.crop c e) (g := (B.gen c).pre k)
    have := d.iso
    refine ⟨inv (A.crop c e) ≫ (A.pre e).go c (B.sec c).P.price ((B.gen c).pre k), d.of_crop a ?_,?_⟩
    · rw [IsIso.hom_inv_id_assoc]
      exact x
    · rw [Category.assoc, y, IsIso.inv_hom_id]
  obtain ⟨f,⟨showF,⟨i⟩⟩,split⟩ := right
  -- Faithful on seed homs; use the splitting to get the other triangle
  have onto (j : B.seed.Obj) : ∃ y, Nonempty (f.h.obj y ≅ (B.gen c).obj j) := by
    obtain ⟨l,rfl⟩ := surj j
    exact ⟨_, ⟨Graph.Rep.isoAt i l⟩⟩
  let u : f.h ⋙ g.h ≅ 𝟭 _ := (f.hComp g).symm ≪≫ eqToIso (by rw [split]) ≪≫ DMap.hId _
  obtain ⟨j⟩ := splitRep u (B.gen c) (tiny.faithful showing) onto
  refine ⟨⟨f, ?_, split⟩⟩
  exact b.unique (fun _ hz => b.complete c hz)
    ⟨⟨(B.gen c).postIso (g.hComp f) ≪≫ j⟩,fun _ hz => (showing hz).trans (showF hz)⟩
    (.refl ..)

/--
Reseal via any display, including extra arrows.
Isomorphism of prices and identification of presentations as at `Scene.At`.
-/
theorem reseal [SealLaw] (a : A.Ready) (d : A.Dense c e) (t : A.Tiny c)
    (b : B.Ready) (k : G.Map B.seed) (surj : Function.Surjective k.obj)
    (x : B.seed.Rep (A.sec c).C.Obj)
    (extendsGen : Nonempty (x.pre k ≅ (A.gen c).pre e))
    {f : (A.sec c).C ⟶ B.house.C} (display : A.Runs c B.house.P.price 1 f)
    (compat : Nonempty (x.post f.h ≅ B.eval)) :
    ∃ g, B.At c (A.sec c).P.price x 1 g ∧ g ≫ f = B.see c ∧ IsIso g := by
  obtain ⟨g,eq⟩ := b.lift (fun _ hz => a.complete c hz) (fun _ hz => c.complete (b hz))
    display (by rw [one_mul]; exact (b.see c).of_iso compat.some.symm)
    (r := 1) (g := x) (F := B.see c)
  exact ⟨_,g,eq,is_iso a b d t k surj
    ⟨g.shows,⟨Graph.Rep.isoPre g.gen.some k ≪≫ extendsGen.some⟩⟩⟩

/-! ## Applying to a probe

Take any Light showing prices at rate one (as obtained at a chosen pencil).
Use the display on all parameters in the tube at once by choosing probe
price representatives; sealing can take any such representatives.
-/

variable {σ : Type} [Fintype σ] [PricingAPI] {d : σ → ℕ}
  {M : Metal} {s : Stencil σ ι}

def Selects (s : Stencil σ ι) (L : Lab ι) (t : (ι → ℂ) → σ → ℂ) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → t z ∈ (orthant σ).tube ∧ s.route (t z) = z

omit [PricingAPI] in
theorem selects (h : s.Covers L) : ∃ t, Selects s L t := by
  classical
  refine ⟨fun z => if hz : z ∈ L.tube then (h hz).choose else 0, fun z hz => ?_⟩
  simp only [dite_eq_left hz]
  exact (h hz).choose_spec

/-- Dummy Euler polynomials on probe; only seal prices are sought here. -/
abbrev screen (m : M.Good) (t : (ι → ℂ) → σ → ℂ)
    (x : G.Rep (M.probe d).Obj) : Scene L where
  seed := G
  house := {C := M.probe d, P := {price := M.tariff m d ∘ t, χ := 0}}
  eval := x

theorem viaLight [SealLaw] (a : A.Ready) (dense : A.Dense c e) (tiny : A.Tiny c)
    {j : Light (A.sec c).C M d} (sh : Light.Shines j L s (A.sec c).P.price 1) (m : M.Good)
    {t} (h : Selects s L t)
    {H : Graph} (k : G.Map H) (surj : Function.Surjective k.obj)
    (x : H.Rep (A.sec c).C.Obj) (i : Nonempty (x.pre k ≅ (A.gen c).pre e))
    (y : H.Rep (M.probe d).Obj) (eq : Nonempty (x.post j.h ≅ y)) :
    let B := screen (L := L) m t y
    B.Ready ∧ ∃ g, B.At c (A.sec c).P.price x 1 g ∧ g ≫ j = B.see c ∧ IsIso g := by
  intro B
  have b : B.Ready := fun z _ => Probe.complete d ⟨M.price,m.complete⟩ (t z)
  refine ⟨b,reseal a dense tiny b k surj x i ?_ eq⟩
  intro z hz
  obtain ⟨u,v⟩ := h hz
  have := (sh u (by rw [v]; exact hz)).shows m
  rw [v] at this
  exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
