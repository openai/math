module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Drape
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Recognizing pushforward
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

variable {E : Display k} {A B : E.Test} {S : Type}

variable {π : DisplayMap E D} {H H' : Vest E}

/-- Candidate counit of pushforward. -/
structure Drop (π : DisplayMap E D) (M : Vest D) (H : Vest E) where
  app (A : E.Test) : M.obj (π.obj A) → H.obj A
  add (A : E.Test) (v w) : app A (v+w) = app A v + app A w
  smul (A : E.Test) (c : Scalar (π.obj A)) (v) :
    app A (c • v) = (show Scalar A from c) • app A v
  natural {A B : E.Test} (g : A ⟶ B) v :
    H.res g (app _ v) = app _ (M.res (π.map g) v)

namespace Drop

variable (d : Drop π M H)

/-- Families of sections below X. -/
abbrev Families (π : DisplayMap E D) (H : Vest E) (X : D.Test) :=
  Op π (star E) H.pre X

def send (X : D.Test) (v : M.obj X) : Families π H X where
  run f _ := d.app _ (M.res f v)
  natural := by
    intro A B g f _
    rw [M.res_comp]; exact d.natural g _

/-- This describes pushforward. -/
def Pushes : Prop :=
  ∀ X, Function.Bijective (d.send X)

/-- Commuting square. -/
def Carries (d' : Drop π N H') (a : M.Hom N) (b : H.Hom H') : Prop :=
  ∀ A v, b.app A (d.app A v) = d'.app A (a.app _ v)

theorem via_ports (sh : H.pre.Sheafy) (p : S → E.Test) (e : ∀ s, π.obj (p s) ⟶ X)
    (reach : ∀ A (f : π.obj A ⟶ X), Locally A (fun B g =>
      ∃ (s : S) (i : B ⟶ p s), π.map g ≫ f = π.map i ≫ e s))
    (bij : Function.Bijective fun v s => d.app (p s) (M.res (e s) v)) :
    Function.Bijective (d.send X) := by
  constructor
  · intro v w h
    exact bij.1 (funext fun s => congrArg (fun a => a.run (e s) ()) h)
  intro b
  obtain ⟨v, hv⟩ := bij.2 (fun s => b.run (e s) ())
  refine ⟨v, Op.ext ?_⟩
  funext A f _
  refine sh.ext ((reach A f).mono ?_)
  rintro B g ⟨s, i, h⟩
  rw [Op.natural, Op.natural, h]
  change (d.send X v).run _ () = b.run _ ()
  have h' : (d.send X v).run (e s) () = b.run (e s) () := congrFun hv s
  exact ((d.send X v).natural i (e s) ()).symm.trans
    ((congrArg _ h').trans (b.natural i (e s) ()))

end Drop

def slot {i : X.base.space → S} (lc : IsLocallyConstant i) (v : Vector X (S × ι)) :
    Vector X ι :=
  ⟨⟨fun x a => v.down x (i x, a), continuous_pi fun a =>
    continuous_read v.down.continuous (lc.comp fun s => (s, a))⟩⟩

def slots : Vector X (S × ι) ≃ (S → Vector X ι) where
  toFun v s := slot (.const s) v
  invFun w := ⟨⟨fun x a => (w a.1).down x a.2, continuous_pi fun a =>
    (Vector.coeff (w a.1) a.2).continuous⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  {j : Type} [Fintype j] [DecidableEq j] {P : Sheet D S}

open scoped Matrix

theorem block (c : Cabin S ι) (s t) (e : c.perm s = t) (v) (i) :
    ((c.mat s).val *ᵥ (fun a => v (s, a))) i =
      ((Cabin.flat c).val *ᵥ v) (t, i) := by
  subst t
  have h := route_eval (fun r => c.perm⁻¹ r)
    (fun r => (c.mat (c.perm⁻¹ r)).val) v (c.perm s) i
  rw [Shuffle.inv_apply_apply] at h
  exact h.symm

/-- Pushforward to the base. -/
def flatDrop (V : SheetBundle P ι) : Drop (base P) (hem V.flat) (weave V) where
  app A := slot (X := A) (lc_color A)
  add _ _ _ := rfl
  smul _ _ _ := rfl
  natural := by
    intro A B g v
    let w : Vector B (S × ι) := v
    exact Vector.ext fun x => funext fun i =>
      block (V.cabin.trans ((base P).map g) x)
        (color B (locMap g x)) (color A x) (color_map g x).symm
        (w.down (locMap g x)) i

theorem flat_push [IsSite D] (V : SheetBundle P ι) :
    (flatDrop V).Pushes := by
  intro X
  refine Drop.via_ports (flatDrop V) (weave_rank V).1
    (plain P X) (fun _ => 𝟙 X) ?_ ?_
  · intro A f
    refine (locally_const (lc_dye A f)).mono ?_
    rintro B g ⟨s, h⟩
    exact ⟨s, deliver B ((base P).map g ≫ f) (fun x => by rw [dye_map, h]),
      (Category.comp_id _).symm⟩
  · simp only [Vest.res_id]; exact slots.bijective

theorem flat_map (V : SheetBundle P ι) (W : SheetBundle P j) (a : V.Hom W) :
    (flatDrop V).Carries (flatDrop W)
      (stitch ((single _ _).symm a.flat)) (weaveMap a) := by
  intro A v
  let w : Vector A (S × ι) := v
  exact Vector.ext fun x => funext fun i =>
    (route_eval id (a.val ((base P).obj A) x) (w.down x) (color A x) i).symm

variable {T : Type} [Fintype T] [DecidableEq T] {Q : Sheet D T}

/-- The replication map is compatible with restriction of counits. -/
theorem flat_copy (V : SheetBundle P ι) (r : SheetMap Q P) (A : (Slice Q).Test) (v) :
    (flatDrop (V.reindex r)).app A
      ((stitch ((single _ _).symm (V.replicate r))).app _ v) =
    (flatDrop V).app ((drape (.id D) (P := P) r).obj A) v := by
  let w : Vector A (S × ι) := v
  refine Vector.ext fun x => funext fun i => ?_
  let t := color A x
  let f := r.val ((base Q).obj A) x
  let m (_ : T) := (1 : Matrix ι ι ℂ)
  have h : (route f m *ᵥ w.down x) (t, i) =
      ((1 : Matrix ι ι ℂ) *ᵥ fun a => w.down x (f t, a)) i := route_eval f m (w.down x) t i
  rw [Matrix.one_mulVec] at h
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
