module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.SpoolPush
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cabotage
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Pushforward along a map of sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

namespace Crossing

variable {G S T U : Type} [Group G] [TopologicalSpace G]
  {σ : Sheeting G S} {τ : Sheeting G T} {r : T → S}

variable (c : Cabotage τ σ r U) (L : TransLaw D G)

abbrev π (c : Cabotage τ σ r U) (L : TransLaw D G) :
    DisplayMap (Slice (L.push τ)) (Slice (L.push σ)) :=
  drape (.id D) (c.map.sheet L)

abbrev port (A : (Slice (L.push σ)).Test) (u : U) : (Slice (L.push τ)).Test :=
  (Sheet.slices (L.push τ)).test ((base (L.push σ)).obj A)
    ⟨fun x => c.obj (color A x) u, (lc_color A).comp fun s => c.obj s u⟩

abbrev land (A : (Slice (L.push σ)).Test) (u : U) :
    (π c L).obj (port c L A u) ⟶ A :=
  (Sheet.slices (L.push σ)).arr (𝟙 _) ((Sheet.slices_matches (L.push σ) ..).mpr fun x => by
    change r (c.obj (color A x) u) = (L.push σ).trans (𝟙 ((base (L.push σ)).obj A)) x
      (color A (locMap (𝟙 ((base (L.push σ)).obj A)) x))
    simp [c.proj])

variable {A : (Slice (L.push σ)).Test} {B C : (Slice (L.push τ)).Test}

abbrev tint (f : (π c L).obj B ⟶ A) : B.base.space → T :=
  dye B ((base (L.push σ)).map f)

theorem tint_map (f : (π c L).obj B ⟶ A) (g : C ⟶ B) (x) :
    tint c L ((π c L).map g ≫ f) x = tint c L f (locMap g x) := by
  rw [tint, DisplayMap.map_comp]
  exact dye_map g ((base (L.push σ)).map f) x

theorem tint_proj (f : (π c L).obj B ⟶ A) (x) :
    r (tint c L f x) = color A (locMap f x) := by
  let g := L.trans ((base (L.push σ)).map f) x
  apply EquivLike.injective (σ g)
  rw [← c.map]
  change r (τ g ((τ g)⁻¹ (color B x))) = _
  rw [Shuffle.apply_inv_apply]
  exact color_map f x

theorem reaches (f : (π c L).obj B ⟶ A) (u)
    (h : ∀ x, c.index (tint c L f x) = u) :
    ∃ i : B ⟶ port c L A u, f = (π c L).map i ≫ land c L A u := by
  let e := (base (L.push σ)).map f
  let i : B ⟶ port c L A u :=
    (Sheet.slices (L.push τ)).arr e ((Sheet.slices_matches ..).mpr fun x => by
      change color B x = (L.push τ).trans e x (c.obj (color A (locMap f x)) u)
      rw [← h x, ← tint_proj c L f x, c.obj_index]
      exact (Shuffle.apply_inv_apply _ _).symm)
  refine ⟨i, (Sheet.slices (L.push σ)).hom_ext ?_⟩
  rw [DisplayMap.map_comp]
  exact (Category.comp_id e).symm

theorem local_reach [IsSite D] (f : (π c L).obj B ⟶ A) :
    Locally B (fun C g => ∃ (u : U) (i : C ⟶ port c L A u),
      (π c L).map g ≫ f = (π c L).map i ≫ land c L A u) := by
  have lc : IsLocallyConstant (tint c L f) := lc_dye B _
  exact (locally_const (lc.comp c.index)).mono fun _ g ⟨u, h⟩ =>
    ⟨u, reaches c L _ u (fun x => by rw [tint_map]; exact h x)⟩

variable [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]

variable (V : SheetRep τ ι)

open scoped Matrix

theorem block' (g : G) (t) (v) (i) :
    ((V.mat g t).val *ᵥ (fun a => v (c.index t, a))) i =
      (((c.push V).mat g (r t)).val *ᵥ v) (c.index (τ g t), i) := by
  have h := block (c.cargo V g (r t)) (c.index t) _ rfl v i
  let t' := c.obj (r t) (c.index t)
  change ((V.mat g t').val *ᵥ _) _ =
    (((c.push V).mat g (r t)).val *ᵥ v) (c.index (τ g t'), i) at h
  simpa only [t', c.obj_index] using h

def unload : Drop (π c L) (weave ((c.push V).bundle L)) (weave (V.bundle L)) where
  app B := slot (X := B) ((lc_color B).comp c.index)
  add _ _ _ := rfl
  smul _ _ _ := rfl
  natural := by
    intro C B f v
    let w : Vector B (U × ι) := v
    refine Vector.ext fun x => funext fun i => ?_
    let g := L.trans ((base (L.push τ)).map f) x
    have e := block' c V g (color B (locMap f x)) (w.down (locMap f x)) i
    have y : τ g (color B (locMap f x)) = color C x := (color_map f x).symm
    rw [y] at e
    exact e

omit [Fintype U] [DecidableEq U] in
private theorem shore (W : SheetBundle (L.push σ) ι)
    (u) (v : Vector A ι) :
    (weave W).res (land c L A u) v = v :=
  Vector.ext fun x => by
    let f := 𝟙 ((base (L.push σ)).obj A)
    change (W.mat f x (color A (locMap f x))).val *ᵥ v.down (locMap f x) = v.down x
    unfold f
    rw [W.mat_id, Units.val_one, Matrix.one_mulVec, locMap_id]; rfl

theorem unload_push [IsSite D] : (unload c L V).Pushes := by
  intro A
  refine Drop.via_ports (unload c L V) (weave_rank (V.bundle L)).1
    (port c L A) (land c L A) (fun _ f => local_reach c L f) ?_
  let func (v : Vector A (U × ι)) (u) : Vector A ι :=
    (unload c L V).app (port c L A u)
      ((weave ((c.push V).bundle L)).res (land c L A u) v)
  have e : func = slots := by
    funext v u
    unfold func
    rw [shore]
    refine Vector.ext fun x => ?_
    change (fun i => v.down x (c.index (c.obj (color A x) u), i)) =
      (fun i => v.down x (u, i))
    rw [c.index_obj]
  change Function.Bijective func
  rw [e]; exact slots.bijective

theorem unload_map {j : Type} [Fintype j] [DecidableEq j]
    (W : SheetRep τ j) {m} (h : V.Intertwines W m) :
    (unload c L V).Carries (unload c L W)
      (weaveMap ((c.push_morphism V W h).hom L)) (weaveMap (h.hom L)) := by
  intro B v
  let w : Vector B (U × ι) := v
  refine Vector.ext fun x => funext fun i => ?_
  let t := color B x
  let n u := m (c.obj (r t) u)
  have e : ((route id n) *ᵥ (w.down x)) (c.index t, i) =
      (m (c.obj (r t) (c.index t)) *ᵥ (fun a => w.down x (c.index t, a))) i :=
    route_eval id n (w.down x) (c.index t) i
  rw [c.obj_index] at e
  exact e.symm

end Crossing
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
