module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Fiber

/-!
# Pushforward between intermediate field covers

We work in associated frames, which suffice by Classification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k}
variable {G H J : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group J] [TopologicalSpace J]
variable {S T U : Type} {σ : Sheeting G S} {τ : Sheeting G T}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]


/-- Fixed labeling of fibers of a map of sheet sets. -/
structure Cabotage (τ : Sheeting G T) (σ : Sheeting G S) (r : T → S) (U : Type) where
  map : SheetEquivariance τ σ r
  obj (s : S) (u : U) : T
  index (t : T) : U
  proj (s u) : r (obj s u) = s
  index_obj (s u) : index (obj s u) = u
  obj_index (t) : obj (r t) (index t) = t

namespace Cabotage
variable {r : T → S}


/-- Such a labeling exists for transitive σ; use `SheetTransitive.cross`. -/
def build (e : SheetEquivariance τ σ r) {s} (c : CrossSection σ s) :
    Cabotage τ σ r {t // r t = s} where
  map := e
  obj b t := τ (c.rep b) t.val
  index t := ⟨τ (c.rep (r t))⁻¹ t, by
    rw [e, map_inv]
    simpa only [c.send] using (σ (c.rep (r t))).inv_apply_apply s⟩
  proj b t := by rw [e, t.property, c.send]
  index_obj b t := Subtype.ext (by
    simp only
    rw [e, t.property, c.send, map_inv, Shuffle.inv_apply_apply])
  obj_index t := by simp

variable (c : Cabotage τ σ r U)

private theorem obj_shift' (g s u) :
    c.obj (σ g s) (c.index (τ g (c.obj s u))) = τ g (c.obj s u) := by
  simpa [c.map g _, c.proj] using c.obj_index (τ g (c.obj s u))

def shift (g : G) (s : S) : Shuffle U := .ofPerm {
  toFun u := c.index (τ g (c.obj s u))
  invFun u := c.index (τ g⁻¹ (c.obj (σ g s) u))
  left_inv u := by simp only; rw [obj_shift', map_inv, Shuffle.inv_apply_apply, index_obj]
  right_inv u := by
    have h := c.obj_shift' g⁻¹ (σ g s) u
    rw [map_inv σ, Shuffle.inv_apply_apply] at h
    simp only
    rw [h,map_inv,Shuffle.apply_inv_apply,index_obj]
}

theorem obj_shift (g s u) :
    c.obj (σ g s) (c.shift g s u) = τ g (c.obj s u) := c.obj_shift' ..


theorem shift_one (s) : c.shift 1 s = 1 :=
  Shuffle.ext fun u => by simp [shift,index_obj]

theorem shift_mul (g h s) :
    c.shift (g*h) s = c.shift g (σ h s) * c.shift h s :=
  Shuffle.ext fun u => by
    change c.index (τ (g*h) (c.obj s u)) = c.index (τ g (c.obj (σ h s) (c.shift h s u)))
    rw [map_mul,Shuffle.mul_apply,obj_shift]

theorem shift_continuous (s) : Continuous (fun g => c.shift g s) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  refine (continuousAt_const (y := c.shift g s)).congr ?_
  exact ((locallyDiscrete τ.continuous).eventually_eq g).mono fun h e =>
    Shuffle.ext fun u => congrArg (fun p : Shuffle T => c.index (p (c.obj s u))) e.symm


variable (V : SheetRep τ ι)

def cargo (g : G) (s : S) : Cabin U ι :=
  .mk (c.shift g s) (fun u => V.mat g (c.obj s u))

theorem cargo_one (s) : c.cargo V 1 s = 1 :=
  Cabin.ext (c.shift_one s) (funext fun _ => V.mat_one _)

theorem cargo_mul (g h s) :
    c.cargo V (g*h) s = c.cargo V g (σ h s) * c.cargo V h s := by
  refine Cabin.ext (c.shift_mul ..) (funext fun u => ?_)
  simp [cargo, obj_shift]

theorem cargo_continuous (s) : Continuous (fun g => c.cargo V g s) :=
  Cabin.continuous_mk (c.shift_continuous _) (continuous_pi fun _ =>
    (continuous_apply _).comp V.mat.continuous)


section
variable [Fintype U] [DecidableEq U]

/-- Pushforward on the associated sheet rep coordinates. -/
def push : SheetRep σ (U × ι) where
  mat := ⟨fun g s => Cabin.flat (c.cargo V g s),continuous_pi fun s =>
    Cabin.flat.continuous.comp (c.cargo_continuous V s)⟩
  mat_one _ := by simp [cargo_one]
  mat_mul _ _ _ := by simp [cargo_mul]

/-- Thus pushforward of bundles exists, exactly summing over sheets. -/
theorem push_mat (L : TransLaw D G) {X Y : D.Test} (f : X ⟶ Y) (x s a b u v) :
    (((c.push V).bundle L).mat f x s).val (v,b) (u,a) =
      if c.shift (L.trans f x) s u = v then
        ((V.bundle L).mat f x (c.obj s u)).val b a else 0 :=
  Cabin.total_apply ..

/-- On arrows. -/
theorem push_morphism (W : SheetRep τ j) {m} (h : V.Intertwines W m) :
    (c.push V).Intertwines (c.push W)
      (fun s => route id (fun u => m (c.obj s u))) :=
  fun g s => Cabin.natural (c.cargo V g s) (c.cargo W g s) rfl _ _ fun u => by
    simp only [cargo,Cabin.mk_perm,Cabin.mk_mat,obj_shift]; exact h ..

end


variable {s : S} {i : H →ₜ* G} (p : IsSheetStab σ s i)

/-- Action on the fiber set. -/
def basket : Sheeting H U where
  toFun h := c.shift (i h) s
  map_one' := by simp [shift_one]
  map_mul' _ _ := by simp [shift_mul,p.fixes]
  continuous_toFun := (c.shift_continuous _).comp i.continuous


theorem basket_obj :
    SheetEquivariance (c.basket p) (τ.comp i) (c.obj s) :=
  fun h u => by simpa only [p.fixes] using! c.obj_shift (i h) s u

theorem basket_transitive (t : SheetTransitive τ) :
    -- Need fiber nonempty (e.g. chosen larger field basepoint).
    Nonempty U → SheetTransitive (c.basket p) := by
  refine fun hu => ⟨hu, fun a b => ?_⟩
  obtain ⟨g,hg⟩ := t.2 (c.obj s a) (c.obj s b)
  have ht := congrArg r hg
  rw [c.map,c.proj,c.proj] at ht
  obtain ⟨h,rfl⟩ := p.mem ht
  exact ⟨h,(congrArg c.index hg).trans (c.index_obj ..)⟩

/-- The representation carried by these fibers, before summation. -/
def basketRep := (V.pull i).reindex (c.basket_obj p)


variable {u : U} {k' : J →ₜ* G} (q : IsSheetStab τ (c.obj s u) k')

include p q


theorem basket_factor :
    ∃ a : J →ₜ* H, k' = i.comp a := by
  obtain ⟨a,h⟩ := p.exists_factor k' (fun t => by
    simpa [c.map (k' t) _,c.proj] using congrArg r (q.fixes t))
  exact ⟨a, DFunLike.ext _ _ (fun x => (h x).symm)⟩


variable {a : J →ₜ* H}

/-- The basket is a coset action under H with stabilizer the
same J as for the original finer sheet. -/
theorem basket_stab (ha : k' = i.comp a) : IsSheetStab (c.basket p) u a where
  isEmbedding := Topology.IsEmbedding.of_comp a.continuous i.continuous (by subst k'; exact q.isEmbedding)
  fixes x := by
    subst k'
    exact (congrArg c.index (q.fixes x)).trans (c.index_obj ..)
  mem {g} hg := by
    have h : τ (i g) (c.obj s u) = c.obj s u :=
      (c.basket_obj p g u).symm.trans (congrArg _ hg)
    obtain ⟨y,hy⟩ := q.mem h
    subst k'
    exact ⟨y,p.isEmbedding.injective hy⟩


theorem fiber_basket (ha : k' = i.comp a) :
    (c.basketRep V p).fiber (c.basket_stab p q ha) = V.fiber q := by subst k'; rfl

omit q in
/-- Fiber representation of pushforward is thus induction: total
the representation on the basket with given finer fiber.
On arrows `push_morphism` at s is flattening the basket morphism;
its diagonal-block recipe is literally the same. -/
theorem fiber_push [Fintype U] [DecidableEq U] :
    (c.push V).fiber p = (c.basketRep V p).flat := rfl

end Cabotage

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
