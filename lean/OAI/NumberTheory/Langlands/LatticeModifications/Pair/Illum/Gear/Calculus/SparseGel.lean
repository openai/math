module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.GelCalculus
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare

/-!
# Enhanced comparison square

Enhanced version of `Scene.Ready.sparseSquare_of_glows`. We repeat its short
argument exactly (and that of its helper `isoH₂`), keeping the enhanced
witness delivered by `Scene.Ready.iso`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus

open DG _root_.CategoryTheory Probe

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}

private theorem isoGel₂ [SealLaw] (h : A.Ready) {C D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat} (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {r s : ℝ} {F : (A.sec m).C ⟶ C} {K : C ⟶ D} {G : (A.sec m).C ⟶ D}
    (a : A.Runs m p r (F ≫ K)) (b : A.Runs m p s G)
    (i : (A.gen m).post (F.h ⋙ K.h) ≅ (A.gen m).post G.h) :
    ∃ j : F.h ⋙ K.h ≅ G.h, ((ofMap F).seq (ofMap K)).Gel (ofMap G) j ∧
      ∀ v, j.hom.app ((A.gen m).obj v) = i.hom.app v := by
  let d := F.hComp K
  obtain ⟨j,t⟩ := h.iso hp a b ((A.gen m).postIso d ≪≫ i)
  have p : (ofMap (F ≫ K)).Gel (ofMap G) (isoH j) :=
    ⟨j, (Iso.refl_trans _).trans (Iso.trans_refl _)⟩
  refine ⟨_, trans (symm (hComp F K)) p, fun v => ?_⟩
  change (d.app _).inv ≫ atV j.hom _ = _
  erw [Iso.inv_comp_eq,t]
  rfl

variable {σ : Type} {d : σ → ℕ} {M : Metal}
variable {D : DGCat.{0}} {F : (A.sec m).C ⟶ D}
  {J : Light (A.sec m).C M d} {K : Light D M d}
  {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}

variable [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw] {r s : ℝ}

-- Composite diagram-components unify faster
set_option backward.isDefEq.lazyProjDelta false

theorem sparseSquare_of_glows (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    ∃ p : LampSquare w x y, ((ofMap F).seq (ofMap K)).Gel (ofMap J) p.iso := by
  classical
  choose! t ht using cost
  let p := fun z => M.tariff v d (t z)
  have hp (z) : m.Complete (p z) :=
    m.complete (Probe.complete d ⟨M.price,v.complete⟩ (t z))
  let b := ((A.gen m).pre f).post (F.h ⋙ K.h)

  let a : b ≅ g.post K.h := Graph.Rep.isoPost w K.h
  obtain ⟨e,he⟩ := (PrismLaw.clean d v).agree pos (y.ofIso (Graph.Rep.isoPost a _)) x
  obtain ⟨i,hi⟩ := cover.post_extend_iso e
  obtain ⟨k,gel,hk⟩ := isoGel₂ h (fun z _ => hp z)
    (fun z hz => (ht z hz).2.shows v) (fun z hz => (ht z hz).1.shows v) i
  refine ⟨⟨k,fun j t u => ?_⟩,gel⟩
  change (M.atLine t).map (k.hom.app ((A.gen m).obj (f.obj j))) ≫ _ = _
  rw [hk,hi]
  exact he j t u

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus
