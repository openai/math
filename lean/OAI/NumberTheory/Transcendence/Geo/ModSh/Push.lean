module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.IsPush
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Restrict

/-!
# Direct images of rings and modules

The direct image functor lifts to rings and modules. Rather than
working with a chosen model of direct image, it's often helpful to use
`ModSh.Map.IsPush` or `RingSh.Map.IsPush`, i.e. that the underlying sheaf
map exhibits the direct image. These have the expected universal property;
in particular, this gives the adjunction between pullback and pushforward
of modules along a morphism of ringed sites (pullback treated separately).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {f : Geom X Y} {g : Geom Y Z}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

namespace RingSh.Map

def IsPush (φ : Map f S R) : Prop :=
  f.IsPush φ.toSheets

variable {φ : Map f S R}

lemma IsPush.toSheets (h : φ.IsPush) : f.IsPush φ.toSheets := h

lemma IsPush.comp_iff (h : φ.IsPush) (ψ : Map g T S) :
    (φ.comp ψ).IsPush ↔ ψ.IsPush :=
  h.toSheets.comp_iff ψ.toSheets _ (fun _ _ ↦ rfl)

lemma IsPush.ext (h : φ.IsPush) {ψ ψ' : Map g T S}
    (he : ∀ p x, φ p (ψ (f p) x) = φ p (ψ' (f p) x)) : ψ = ψ' := by
  have : ψ.toSheets = ψ'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun v : (g.pullSheets T.sheets).Hom S.sheets ↦ v p x) this

variable {S' : RingSh Y}

lemma IsPush.ext_hom (h : φ.IsPush) {ψ ψ' : S'.Hom S}
    (he : ∀ p x, φ p (ψ (f p) x) = φ p (ψ' (f p) x)) : ψ = ψ' := by
  have : ψ.toSheets = ψ'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun v : S'.sheets.Hom S.sheets ↦ v p x) this

def IsPush.lift (h : φ.IsPush) (χ : Map f S' R) : S'.Hom S :=
  let u := h.toSheets.lift χ.toSheets
  have hu : ∀ p x, φ p (u (f p) x) = χ p x := h.toSheets.lift_apply _
  { stalk q :=
      { toFun := u q
        map_zero' := h.toSheets.ext₀ (u.map.global S'.sheets.global_zero)
          S.sheets.global_zero (fun p ↦ by
            change φ p (u (f p) 0) = φ p 0
            rw [hu, map_zero, map_zero]) q
        map_one' := h.toSheets.ext₀ (u.map.global S'.sheets.global_one)
          S.sheets.global_one (fun p ↦ by
            change φ p (u (f p) 1) = φ p 1
            rw [hu, map_one, map_one]) q
        map_add' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x + y)) (w := fun q x y ↦ u q x + u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.add hy))
          (fun _ _ _ hx hy ↦ (u.map hx).add (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x + y)) = φ p (u (f p) x + u (f p) y)
            rw [hu, map_add, map_add, hu, hu]) q
        map_mul' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x * y)) (w := fun q x y ↦ u q x * u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.mul hy))
          (fun _ _ _ hx hy ↦ (u.map hx).mul (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x * y)) = φ p (u (f p) x * u (f p) y)
            rw [hu, map_mul, map_mul, hu, hu]) q }
    good := u.map }

lemma IsPush.lift_apply (h : φ.IsPush) (χ : Map f S' R) (p : X.pt) (x : S' (f p)) :
    φ p (h.lift χ (f p) x) = χ p x :=
  h.toSheets.lift_apply _ _ _

lemma IsPush.lift_bijective (h : φ.IsPush) {χ : Map f S' R} (h' : χ.IsPush) :
    ∀ q, Bijective (h.lift χ q) :=
  h.toSheets.lift_bijective h'.toSheets

def peel (χ : Map (g.comp f) T R) : Map f (g.pullRing T) R where
  stalk := χ
  good := by
    change (f.pullSheets (g.pullSheets T.sheets)).Map _ _
    rw [← g.pull_comp]
    exact χ.good

/-- Lift a morphism over an arbitrary geometric map. -/
def IsPush.liftMap (h : φ.IsPush) (χ : Map (g.comp f) T R) : Map g T S :=
  ofHom (h.lift (peel χ))

lemma IsPush.liftMap_apply (h : φ.IsPush) (χ : Map (g.comp f) T R)
    (p : X.pt) (x : T (g (f p))) :
    φ p (h.liftMap χ (f p) x) = χ p x :=
  h.lift_apply (peel χ) p x

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

/-- `u` exhibits `N` as the direct image of `M`. -/
def IsPush (u : Map φ N M) : Prop :=
  f.IsPush u.toSheets

variable {u : Map φ N M}

lemma IsPush.toSheets (h : u.IsPush) : f.IsPush u.toSheets := h

lemma IsPush.comp_iff (h : u.IsPush) (v : Map ψ P N) :
    (u.comp v).IsPush ↔ v.IsPush :=
  h.toSheets.comp_iff v.toSheets _ (fun _ _ ↦ rfl)

lemma IsPush.comp (h : u.IsPush) {v : Map ψ P N} (h' : v.IsPush) :
    (u.comp v).IsPush :=
  (h.comp_iff v).mpr h'

lemma IsPush.ext (h : u.IsPush) {v v' : Map ψ P N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun z : (g.pullSheets P.sheets).Hom N.sheets ↦ z p x) this

lemma IsPush.ext_hom (h : u.IsPush) {N' : ModSh S} {v v' : N'.Hom N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun z : N'.sheets.Hom N.sheets ↦ z p x) this

section

variable {S' : RingSh Y} {χ : RingSh.Map f S' R} {N' : ModSh S'}
  (h : u.IsPush) (v : Map χ N' M)

lemma IsPush.lift_add (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ x y, w q (x + y) = w q x + w q y := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := N'.sheets) (e := N'.sheets)
    (v := fun q x y ↦ w q (x + y)) (w := fun q x y ↦ w q x + w q y)
    (fun _ _ _ hx hy ↦ w.map (hx.add hy))
    (fun _ _ _ hx hy ↦ (w.map hx).add (w.map hy)) (fun p x y ↦ by
      change u p (w (f p) (x + y)) = u p (w (f p) x + w (f p) y)
      rw [hw, map_add, map_add, hw, hw]) q

lemma IsPush.lift_smul (τ : S'.Hom S) (he : ∀ p r, χ p r = φ p (τ (f p) r))
    (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ r x, w q (r • x) = τ q r • w q x := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := S'.sheets) (e := N'.sheets)
    (v := fun q r x ↦ w q (r • x)) (w := fun q r x ↦ τ q r • w q x)
    (fun _ _ _ hr hx ↦ w.map (hr.smul hx))
    (fun _ _ _ hr hx ↦ N.good_smul (τ.good hr) (w.map hx)) (fun p r x ↦ by
      change u p (w (f p) (r • x)) = u p (τ (f p) r • w (f p) x)
      rw [hw, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hw, he]) q

end

def peel {χ : RingSh.Map (g.comp f) T R} (w : Map χ P M) :
    Map χ.peel (g.pullMod P) M where
  stalk := w
  good := by
    change (f.pullSheets (g.pullSheets P.sheets)).Map _ _
    rw [← g.pull_comp]
    exact w.good

/-- Lift a morphism through a model of the pushforward, over an arbitrary
additional ringed site morphism `ψ`. -/
def IsPush.liftMap (h : u.IsPush) (w : Map (φ.comp ψ) P M) :
    Map ψ P N where
  stalk q := {
    toFun := h.toSheets.lift w.peel.toSheets q
    map_add' := h.lift_add w.peel q
    map_smul' := h.lift_smul w.peel ψ.toHom (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.peel.toSheets).map

lemma IsPush.liftMap_apply (h : u.IsPush) (w : Map (φ.comp ψ) P M)
    (p : X.pt) (x : P (g (f p))) :
    u p (h.liftMap w (f p) x) = w p x :=
  h.toSheets.lift_apply w.peel.toSheets p x

variable {N' : ModSh S}

/-- Universal property. -/
def IsPush.lift (h : u.IsPush) (w : Map φ N' M) : N'.Hom N where
  stalk q := {
    toFun := h.toSheets.lift w.toSheets q
    map_add' := h.lift_add w q
    map_smul' := h.lift_smul w (RingSh.Hom.id S) (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.toSheets).map

lemma IsPush.lift_apply (h : u.IsPush) (w : Map φ N' M) (p : X.pt) (x : N' (f p)) :
    u p (h.lift w (f p) x) = w p x :=
  h.toSheets.lift_apply _ _ _

def IsPush.homEquiv (h : u.IsPush) (N' : ModSh S) : N'.Hom N ≃ Map φ N' M where
  toFun := u.precomp
  invFun := h.lift
  left_inv v := h.ext_hom (h.lift_apply (u.precomp v))
  right_inv w := by ext; exact h.lift_apply ..

lemma IsPush.precomp_iff (h : u.IsPush) (v : N'.Hom N) :
    (u.precomp v).IsPush ↔ ∀ q, Bijective (v q) :=
  h.toSheets.precomp_iff v.toSheets

lemma IsPush.lift_bijective (h : u.IsPush) {w : Map φ N' M} (hw : w.IsPush) :
    ∀ q, Bijective (h.lift w q) :=
  h.toSheets.lift_bijective hw.toSheets

lemma isPush_castBase (u : Map φ N M) {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) :
    (u.castBase φ' e h).IsPush ↔ u.IsPush := by
  subst f'; obtain rfl := RingSh.Map.ext_raw h; rfl

lemma isPush_ofId_iff (v : N'.Hom N) :
    (ofId v).IsPush ↔ ∀ q, Bijective (v q) :=
  Geom.isPush_id_iff _

lemma IsPush.bijective_over (h : u.IsPush)
    {D : Y.pt → Type*} {d : Sheets D} {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (u.over k) :=
  h.toSheets.bijective_over k hk

lemma IsPush.bijective_sections (h : u.IsPush) : Bijective u.sections := by
  apply h.bijective_over
  exact fun _ ↦ bijective_id

end ModSh.Map

/-! ## Construction -/

namespace Geom

variable (f)
  {V : Y.Obj} {q : Y.pt}

namespace PushStructure

lemma mul (R : RingSh X) :
    R.sheets.Map₂ R.sheets R.sheets (fun _ ↦ (· * ·)) :=
  fun _ _ _ ↦ R.good_mul

local instance : Mul (f.Push R.sheets q) :=
  ⟨f.pushOp₂ (mul R) q⟩

local instance : One (f.Push R.sheets q) :=
  ⟨f.pushGlobal R.sheets.global_one q ()⟩

lemma pushGerm_mul (x : Y.ptOver V q) (s t : R.Over (f.over V)) :
    f.pushGerm x (s * t) = f.pushGerm x s * f.pushGerm x t :=
  (f.pushOp₂_germ (mul R) x s t).symm

lemma pushGerm_one (R : RingSh X) (x : Y.ptOver V q) :
    f.pushGerm (a := R.sheets) x 1 = 1 :=
  (f.pushGlobal_app R.sheets.global_one x).symm

local instance pushCommRing : CommRing (f.Push R.sheets q) where
  __ := (inferInstance : AddCommGroup (f.Push R.sheets q))

  mul_assoc a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨_, _, _, _, rfl, rfl⟩ := f.pushGerm_surj₂ a b
    rw [← pushGerm_mul, ← pushGerm_mul, mul_comm]
  one_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, one_mul]
  mul_one a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, mul_one]
  zero_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, zero_mul]
  mul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, mul_zero]
  left_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, mul_add]
  right_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, add_mul]

lemma smul (M : ModSh R) :
    R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
  fun _ _ _ ↦ M.good_smul

local instance : SMul (f.Push R.sheets q) (f.Push M.sheets q) :=
  ⟨f.pushOp₂ (smul M) q⟩

lemma pushGerm_smul (x : Y.ptOver V q) (s : R.Over (f.over V))
    (t : M.Over (f.over V)) :
    f.pushGerm x (s • t) = f.pushGerm x s • f.pushGerm x t :=
  (f.pushOp₂_germ (smul M) x s t).symm

local instance pushModule : Module (f.Push R.sheets q) (f.Push M.sheets q) where
  mul_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_mul, mul_smul]
  one_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_smul, one_smul]
  smul_add a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, smul_add]
  add_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, add_smul]
  smul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, smul_zero]
  zero_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, zero_smul, pushGerm_zero]

end PushStructure

open PushStructure

/-- Direct image as ring. -/
def pushRing (R : RingSh X) : RingSh Y where
  stalk := f.Push R.sheets
  instCommRing _ := pushCommRing f
  sheets := f.pushSheets R.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := (f.pushGlobal R.sheets.global_one).isGlobal _
  good_mul := fun h ↦ f.map_pushOp₂ (mul R) h

/-- Direct image as module over `f.pushRing R`. -/
def pushMod (M : ModSh R) : ModSh (f.pushRing R) where
  stalk := f.Push M.sheets
  instModule _ := pushModule f
  sheets := f.pushSheets M.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h ↦ f.map_pushOp₂ (smul M) h

def counitRing (R : RingSh X) : RingSh.Map f (f.pushRing R) R where
  stalk p := {
    toFun := f.counit R.sheets p
    map_zero' := f.counit_zero p
    map_add' := f.counit_add
    map_one' := by
      obtain ⟨V, ⟨x⟩⟩ := Y.inhabited (f p)
      exact congrArg (f.counit R.sheets p) (pushGerm_one f R x).symm
    map_mul' := f.counit_pushOp₂ (mul R) }
  good := (f.counit _).map

lemma isPush_counitRing (R : RingSh X) : (f.counitRing R).IsPush :=
  f.isPush_counit _

def counitMod (M : ModSh R) : ModSh.Map (f.counitRing R) (f.pushMod M) M where
  stalk p := {
    toFun := f.counit M.sheets p
    map_add' := f.counit_add
    map_smul' := f.counit_pushOp₂ (smul M) }
  good := (f.counit _).map

lemma isPush_counitMod (M : ModSh R) : (f.counitMod M).IsPush :=
  f.isPush_counit _

def pushGermRing (R : RingSh X) (x : Y.ptOver V q) :
    R.Over (f.over V) →+* f.pushRing R q where
  toFun := f.pushGerm x
  map_zero' := f.pushGerm_zero x
  map_add' := f.pushGerm_add x
  map_one' := pushGerm_one f R x
  map_mul' := pushGerm_mul f x

def pushGermMod (M : ModSh R) (x : Y.ptOver V q) :
    M.Over (f.over V) →ₛₗ[f.pushGermRing R x] f.pushMod M q where
  toFun := f.pushGerm x
  map_add' := f.pushGerm_add x
  map_smul' := pushGerm_smul f x

lemma counitRing_germ {p : X.pt} (x : Y.ptOver V (f p)) (s : R.Over (f.over V)) :
    f.counitRing R p (f.pushGermRing R x s) = s p x := rfl

lemma counitMod_germ {p : X.pt} (x : Y.ptOver V (f p)) (s : M.Over (f.over V)) :
    f.counitMod M p (f.pushGermMod M x s) = s p x := rfl

end Geom

namespace RingSh.Map

variable (φ)

/-- Adjunct ring map. -/
def transpose : S.Hom (f.pushRing R) :=
  (f.isPush_counitRing R).lift φ

lemma counitRing_transpose (p : X.pt) (x : S (f p)) :
    f.counitRing R p (φ.transpose (f p) x) = φ p x :=
  (f.isPush_counitRing R).lift_apply φ p x

/-- Direct image of a module. -/
def pushMod (M : ModSh R) : ModSh S :=
  φ.transpose.restrictMod (f.pushMod M)

def counitMod (M : ModSh R) : ModSh.Map φ (φ.pushMod M) M where
  stalk p := {
    toFun := f.counitMod M p
    map_add' := map_add (f.counitMod M p)
    map_smul' := fun r z ↦ by
      let z' : f.pushMod M (f p) := z
      change f.counitMod M p (φ.transpose (f p) r • z') = φ p r • f.counitMod M p z'
      rw [LinearMap.map_smulₛₗ, counitRing_transpose] }
  good := (f.counitMod M).good

lemma isPush_counitMod (M : ModSh R) : (φ.counitMod M).IsPush :=
  f.isPush_counit _

def pushHom {M' : ModSh R} (v : M.Hom M') :
    (φ.pushMod M).Hom (φ.pushMod M') :=
  (φ.isPush_counitMod M').lift ((φ.counitMod M).postcomp v)

lemma counitMod_pushHom {M' : ModSh R} (v : M.Hom M') (p : X.pt)
    (z : φ.pushMod M (f p)) :
    φ.counitMod M' p (φ.pushHom v (f p) z) = v p (φ.counitMod M p z) :=
  (φ.isPush_counitMod M').lift_apply _ _ _

lemma pushHom_id (M : ModSh R) : φ.pushHom (ModSh.Hom.id M) = ModSh.Hom.id _ :=
  (φ.isPush_counitMod M).ext_hom (φ.counitMod_pushHom _)

lemma pushHom_comp {M' : ModSh R} {M'' : ModSh R}
    (v : M'.Hom M'') (w : M.Hom M') :
    φ.pushHom (v.comp w) = (φ.pushHom v).comp (φ.pushHom w) :=
  (φ.isPush_counitMod M'').ext_hom (by simp [counitMod_pushHom])

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

/-- Adjunct module map. -/
def transpose : N.Hom (φ.pushMod M) :=
  (φ.isPush_counitMod M).lift u

lemma counitMod_transpose (p : X.pt) (x : N (f p)) :
    φ.counitMod M p (u.transpose (f p) x) = u p x :=
  (φ.isPush_counitMod M).lift_apply u p x

lemma isPush_iff_bijective_transpose :
    u.IsPush ↔ ∀ q, Bijective (u.transpose q) := by
  have he : (φ.counitMod M).precomp u.transpose = u := by
    ext; exact u.counitMod_transpose ..
  rw [← (φ.isPush_counitMod M).precomp_iff, he]

/-- Conversely, a morphism with the universal property exhibits the
direct image. Only need the test objects `N` and `φ.pushMod M`. -/
lemma isPush_of_precomp
    (hi : Injective (fun v : N.Hom N ↦ u.precomp v))
    (hs : Surjective (fun v : (φ.pushMod M).Hom N ↦ u.precomp v)) :
    u.IsPush := by
  obtain ⟨v, hv⟩ := hs (φ.counitMod M)
  have he (p : X.pt) (x) : u p (v (f p) x) = φ.counitMod M p x :=
    congrArg (fun w : Map φ (φ.pushMod M) M ↦ w p x) hv
  have hl : v.comp u.transpose = Hom.id _ := hi (by
    ext p x; simp [he, counitMod_transpose])

  have hr : u.transpose.comp v = Hom.id _ :=
    (φ.isPush_counitMod M).ext_hom (by simp [counitMod_transpose, he])
  rw [isPush_iff_bijective_transpose]
  intro q
  exact bijective_iff_has_inverse.mpr ⟨v q,
    fun x ↦ congrArg (fun w : N.Hom N ↦ w q x) hl,
    fun x ↦ congrArg (fun w : (φ.pushMod M).Hom (φ.pushMod M) ↦ w q x) hr⟩

end ModSh.Map

end OAI.NumberTheory.Transcendence
