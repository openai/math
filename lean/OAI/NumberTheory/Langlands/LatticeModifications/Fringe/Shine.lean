module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Aim
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
import OAI.NumberTheory.Langlands.AG.ProjSpace.Frame
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Projective map classifying the lit classes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k : Type} [Field k] {X : Space k}
open TopologicalSpace

/-- Dots detect open covers. -/
def Bright (X : Space k) : Prop :=
  ∀ S : Set X.Pt, IsOpen S → (∀ x, spot x ∈ S) → ∀ p, p ∈ S

/-- Classes rigid on ratios with nonvanishing denominator. -/
def Rigid (H : Line X) (E : Dot X → Dot X → Prop) : Prop :=
  ∀ x y, E x y → ∀ (s : Note H),
    val s x ≠ 0 → (∀ z, E x z → val s z ≠ 0) →
      ∃ u : k, u ≠ 0 ∧ ∀ t : Note H, val t y = u * val t x

open ProjSpace

variable {J : Type}

abbrev shineSpace (k J : Type) [Field k] := ProjSpace (pt k) J

private theorem same (x y : Dot (shineSpace k J))
    (a : (O1 (pt k) J).Frame x) (b : (O1 (pt k) J).Frame y) :
    x = y ↔ ∃ u : k, u ≠ 0 ∧ ∀ j, coords b j = u * coords a j := by
  constructor
  · rintro rfl
    refine ⟨↑(a.ratio b)⁻¹, Units.ne_zero _, fun j => ?_⟩
    rw [← coords_scale, a.scale_ratio]
  · rintro ⟨u,hu,h⟩
    let c := Units.mk0 u hu
    refine point_ext_coords (e := a.scale c⁻¹) (e' := b) rfl ?_
    funext j
    rw [h, coords_scale, inv_inv]
    rfl

variable {H : Line X} {E : Dot X → Dot X → Prop}

private theorem aligned (f : J → Note H) (hg : Generates f) (x : Dot X) :
    ∃ a : (O1 (pt k) J).Frame ((lift (toPt X) H f hg).app x),
      ∀ j, coords a j = val (f j) x := by
  let g := lift (toPt X) H f hg
  let L := (O1 (pt k) J).pull g
  let i : L.sheaf ≅ H.sheaf := liftIso (toPt X) H f hg
  let a : L.Frame x := (pivot H x).transport i.symm
  refine ⟨⟨a.coeffL⟩, ?_⟩
  intro j
  have eqn : ((coord (pt k) j).pull g).map i.hom = f j := liftIso_hom_coord ..
  erw [← eqn, val, Sec.eval_map]
  rfl

/-- Realize precisely the equivalence classes on k-points. -/
theorem Lit.shine [NoetherianSpace (X ×ₛ X).Pt] (h : Lit H E) (r : Rigid H E)
    (b : Bright X) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : X ⟶ shineSpace k J),
      (∀ x y : Dot X, g.app x = g.app y ↔ E x y) ∧
      Nonempty (((O1 _ _).pull g).sheaf ≅ H.sheaf) := by
  obtain ⟨I,_,s,hs⟩ := h.flash
  let f : Option I → Note H := (·.elim 0 s)
  have hg : Generates f := by
    apply (Line.generates_iff f).mpr
    have h₁ (i) : IsOpen (f i).nonvanishing :=
      (f i).isOpen_nonvanishing (Line.isLine _ |>.isBundle)
    intro p
    refine Set.mem_iUnion.mp (b _ (isOpen_iUnion h₁) ?_ p)
    intro x
    obtain ⟨i,hx,_⟩ := hs.cover x
    exact Set.mem_iUnion.mpr ⟨some i, (spot_mem ..).mpr hx⟩
  refine ⟨_, inferInstance, inferInstance, lift (toPt X) H f hg,
    ?_, ⟨liftIso (toPt X) H f hg⟩⟩
  intro x y
  obtain ⟨a,ha⟩ := aligned f hg x
  obtain ⟨b,hb⟩ := aligned f hg y
  rw [same _ _ a b]
  simp only [ha, hb]
  constructor
  · rintro ⟨u, hu, hf⟩
    exact hs.split u hu (fun i => hf (some i))
  · intro hxy
    obtain ⟨i,hx,hz⟩ := hs.cover x
    obtain ⟨u,hu,h⟩ := r x y hxy (s i) hx hz
    exact ⟨u,hu,fun _ => h _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
