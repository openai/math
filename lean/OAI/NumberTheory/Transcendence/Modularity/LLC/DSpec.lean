module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.DTube
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSS
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TH
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgKsup
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Function

variable {q : Nat.Primes} {d : ℕ}

namespace Ksup

variable (V : Rep ℂ (GLq.K q)) (W : Rep ℂ (GLq.K q))

/-- Exactness on K-supers. -/
lemma lift (f : V.Hom' W) (hV : V.IsSmooth) {y : W} (hy : y ∈ Ksup W)
    (hr : ∃ x : V, f x = y) : ∃ x ∈ Ksup V, f x = y := by
  obtain ⟨s, hs⟩ := hV.ss.split f.rangeRestrict f.rangeRestrict_surjective
  have hx : (⟨y, hr⟩ : f.range'.rep) ∈ Ksup f.range'.rep :=
    reflect _ _ f.range'.subtype f.range'.subtype_injective hy
  exact ⟨_, map _ _ s hx, congrArg Subtype.val (hs ⟨y, hr⟩)⟩

lemma lift' (f : V →ₗ[ℂ] W) (comm : ∀ k x, f (V.ρ k x) = W.ρ k (f x))
    (hV : V.IsSmooth) {y : W} (hy : y ∈ Ksup W)
    (hr : ∃ x : V, f x = y) : ∃ x ∈ Ksup V, f x = y :=
  lift V W ⟨f, fun k => LinearMap.ext (comm k)⟩ hV hy hr

end Ksup

variable {B : Type*} [Group B]

/-- The restricted K-action on an `Away×K×B` representation. -/
abbrev onK (V : Rep ℂ (GLAd.Away {q} × GLq.K q × B)) :=
  V.pull ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))

lemma onK_ρ (V : Rep ℂ (GLAd.Away {q} × GLq.K q × B)) (k) :
    (onK V).ρ k = V.ρ (1, k, 1) := rfl

lemma Dom.singleK (m : Lvl) (k : GLq.K q) : Dom m m (GLAd.single q k) :=
  .k _ ((GLAd.single_mem_K _ _).mpr k.2)

namespace MovSys

section

variable (s : DSys q d) (i : DLvl q d)

def levelKAction : Representation ℂ (GLq.K q) (s.V i) where
  toFun k := s.act (.singleK i k)
  map_one' := s.act_K i (by simp)
  map_mul' k l := s.act_mul_of_eq (.singleK i k) (.singleK i l) _ (by simp)

abbrev levelK : Rep ℂ (GLq.K q) := .of (s.levelKAction i)

lemma levelK_ρ (k) : (s.levelK i).ρ k = s.act (.singleK i k) := rfl

lemma levelK_fix (k : GLq.K q) (hk : k.val ∈ GLq.Kp q d) : (s.levelK i).ρ k = 1 :=
  s.act_K i (by rwa [LvlIndex.lvl_dlvl, single_mem_K, i.depth])

lemma levelK_smooth : (s.levelK i).IsSmooth := by
  intro x
  filter_upwards [((GLq.isOpen_Kp q d).preimage continuous_subtype_val).mem_nhds
    (show (1 : GLq.K q).val ∈ GLq.Kp q d from one_mem _)] with k hk
  rw [s.levelK_fix i k hk]
  rfl

variable {i}

lemma push_levelK {j} (h : i ≤ j) (k : GLq.K q) (x : s.V i) :
    s.push h ((s.levelK i).ρ k x) = (s.levelK j).ρ k (s.push h x) := by
  rw [levelK_ρ, levelK_ρ, push_act, act_push]

variable (a : s.Extra B)

lemma incl_levelK (k : GLq.K q) (x : s.V i) :
    s.incl i ((s.levelK i).ρ k x) = (onK (s.colimExtra a)).ρ k (s.incl i x) := by
  rw [onK_ρ, colimExtra_plain]
  exact (s.ρ_here_incl ..).symm

lemma onK_colimExtra_smooth : (onK (s.colimExtra a)).IsSmooth := by
  intro x
  obtain ⟨i,y,rfl⟩ := s.exists_incl x
  filter_upwards [s.levelK_smooth i y] with k hk
  rw [← incl_levelK, hk]

end

section

variable {s : DSys q d} {t : DSys q d}

/-- An equivariant family between systems, including the extra action. -/
structure ExtraFamily (a : s.Extra B) (b : t.Extra B) where
  f (i : DLvl q d) : s.V i →ₗ[ℂ] t.V i
  act {i j : DLvl q d} {g} (h : Dom i j g) (x : s.V i) :
    f j (s.act h x) = t.act h (f i x)
  extra (i : DLvl q d) (g : B) (x : s.V i) : f i (a.r i g x) = b.r i g (f i x)

namespace ExtraFamily

variable {a : s.Extra B} {b : t.Extra B} (v : ExtraFamily a b)

lemma push {i j} (h : i ≤ j) (x : s.V i) : v.f j (s.push h x) = t.push h (v.f i x) :=
  v.act _ x

lemma level (i) (k : GLq.K q) (x : s.V i) :
    v.f i ((s.levelK i).ρ k x) = (t.levelK i).ρ k (v.f i x) := v.act _ x

lemma compat {i j} (h : i ≤ j) (x : s.V i) :
    (t.incl j ∘ₗ v.f j) (s.push h x) = (t.incl i ∘ₗ v.f i) x := by simp [v.push]

def hom : (s.colimExtra a).Hom' (t.colimExtra b) where
  toLinearMap := s.lift (fun i => t.incl i ∘ₗ v.f i) v.compat
  isIntertwining' := by
    rintro ⟨g,k,l⟩
    apply LinearMap.ext
    intro x
    obtain ⟨i,x,rfl⟩ := s.exists_incl x
    obtain ⟨j,h⟩ := (LvlGroup.eventual i (g,k)).exists
    change Dom i j (depthEmbed q (g,k)) at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, s.colimExtra_incl a g k l h, lift_incl s _ v.compat,
      lift_incl s _ v.compat, LinearMap.comp_apply, LinearMap.comp_apply, t.colimExtra_incl b g k l h, v.act, v.extra]

@[simp] lemma hom_incl (i) (x : s.V i) : v.hom (s.incl i x) = t.incl i (v.f i x) := rfl

attribute [local irreducible] Col extendedRep hom
lemma ker_incl {x} (hx : v.hom x = 0) :
    ∃ i y, v.f i y = 0 ∧ s.incl i y = x := by
  obtain ⟨i,y,rfl⟩ := s.exists_incl x
  rw [hom_incl] at hx
  obtain ⟨j,h,hj⟩ := (t.incl_eq_zero _).mp hx
  exact ⟨j,s.push h y, by rw [v.push, hj], by simp⟩

/-- Levelwise bijectivity on K-supers passes to colimits. -/
lemma bijOn_Ksup
    (h : ∀ i, Set.BijOn (v.f i) (Ksup (s.levelK i)) (Ksup (t.levelK i))) :
    Set.BijOn v.hom (Ksup (onK (s.colimExtra a))) (Ksup (onK (t.colimExtra b))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Ksup.map' (onK (s.colimExtra a)) (onK (t.colimExtra b)) v.hom.toLinearMap
      (fun k y => v.hom.isIntertwining _ _ (1,k,1) y) hx
  · suffices ∀ x ∈ Ksup (onK (s.colimExtra a)), v.hom x = 0 → x = 0 by
      intro x hx y hy he
      exact sub_eq_zero.mp (this _ (sub_mem hx hy) (by rw [map_sub, he, sub_self]))
    intro x hx he
    obtain ⟨i,hi⟩ := s.exists_incl x
    obtain ⟨y,hy,rfl⟩ := Ksup.lift' (s.levelK i) (onK (s.colimExtra a)) (s.incl i) (s.incl_levelK a) (s.levelK_smooth i) hx hi
    rw [hom_incl] at he
    obtain ⟨j,hij,hj⟩ := (t.incl_eq_zero _).mp he
    have hy' := Ksup.map' (s.levelK i) (s.levelK j) (s.push hij) (s.push_levelK hij) hy
    have e : s.push hij y = 0 := (h j).injOn hy' (zero_mem _) (by rw [v.push, hj, map_zero])
    rw [← s.incl_push hij y, e, map_zero]
  · intro x hx
    obtain ⟨i,hi⟩ := t.exists_incl x
    obtain ⟨y,hy,rfl⟩ := Ksup.lift' (t.levelK i) (onK (t.colimExtra b)) (t.incl i) (t.incl_levelK b) (t.levelK_smooth i) hx hi
    obtain ⟨z,hz,rfl⟩ := (h i).surjOn hy
    exact ⟨_, Ksup.map' (s.levelK i) (onK (s.colimExtra a)) (s.incl i) (s.incl_levelK a) hz, v.hom_incl i z⟩

end ExtraFamily
end

end MovSys

/-! ## Cohomology of the tubes -/

open CategoryTheory AlgebraicGeometry
open Arith Arith.Local

variable {m n l : Lvl} {g g' : GLAd}

namespace Tube

/-- Map from tube down to the base over qbar. -/
def qinc (x : (X m).pt (kBar q)) : tube x ⟶ Fiber (X m) qbar :=
  inc x ≫ Fiber.bmap _ (embed q)

/-- Direct product (finite) of H¹ of tubes at a level. -/
abbrev Space (p q : Nat.Primes) (m : Lvl) :=
  ∀ x : SS q m, Et.oneC (tube x.pt) p

variable (p : Nat.Primes)

/-- Pull by move and inertia, no twist (trivial for the inertia here when q ≠ p). -/
def action (h : Dom m n g) (σ : inertia q) :
    Space p q m →ₗ[ℂ] Space p q n :=
  LinearMap.pi fun x =>
    Et.pullOneC p (map (move h) σ (show _ = (x.move h).pt from rfl)) ∘ₗ
      LinearMap.proj (x.move h)

lemma action_at (h : Dom m n g) (σ : inertia q) (v : Space p q m)
    (x : SS q n) {y : SS q m} (e : (move h).pt x.pt = y.pt) :
    action p h σ v x = Et.pullOneC p (map (move h) σ e) (v y) := by
  have : x.move h = y := SS.ext e
  subst y
  rfl

lemma action_K (h : Dom m m g) (hg : g ∈ K m) :
    action p h (1 : inertia q) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun x => ?_
  rw [action_at p h _ _ _ (y := x) (by rw [move_trivial _ hg, Scheme.pt.pt_id]),
    map_congr (move_trivial _ hg) (k := Scheme.pt.pt_id x.pt) rfl, map_id, Et.pullOneC_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma action_mul (h : Dom m n g) (h' : Dom l m g') (σ τ : inertia q) :
    action p (h.mul h') (σ * τ) = action p h σ ∘ₗ action p h' τ := by
  refine LinearMap.ext fun v => funext fun x => ?_
  rw [LinearMap.comp_apply,
    action_at p (h.mul h') _ _ _ (y := (x.move h).move h') (by rw [SS.move_move]; rfl),
    action_at p h _ _ _ (y := x.move h) rfl,
    action_at p h' _ _ _ (y := (x.move h).move h') rfl,
    ← LinearMap.comp_apply, ← Et.pullOneC_comp, map_map]
  exact congrArg (fun f => Et.pullOneC p f _) (map_congr (move_comp ..).symm rfl)

lemma action_comp (h : Dom m n g) (h' : Dom l m g') (σ τ : inertia q)
    {g'' : GLAd} (k : Dom l n g'') (u : inertia q) (e : g * g' = g'') (e' : σ * τ = u) :
    action p h σ ∘ₗ action p h' τ = action p k u := by
  subst g''; subst u; exact (action_mul ..).symm

def res (p q : Nat.Primes) (m : Lvl) : (HSys p).V m →ₗ[ℂ] Space p q m :=
  LinearMap.pi fun x => Et.pullOneC p (qinc x.pt)

lemma res_at (x : SS q m) (v) : res p q m v x = Et.pullOneC p (qinc x.pt) v := rfl

lemma res_act (h : Dom m n g) (v : (HSys p).V m) :
    res p q n ((HSys p).act h v) =
      action p h (1 : inertia q) (res p q m v) := by
  funext x
  rw [action_at p h _ _ _ (y := x.move h) rfl, res_at, res_at]
  change Et.pullOneC _ _ (Et.pullOneC _ (Fiber.xmap _ _) v) = _
  rw [← LinearMap.comp_apply, ← Et.pullOneC_comp, ← LinearMap.comp_apply, ← Et.pullOneC_comp]
  simp [qinc, map_inc_assoc, Fiber.bmap, Fiber.xmap, Fiber.map_map]

lemma galRepSmall_inertia (hne : q ≠ p) (m : Lvl) (σ : inertia q) (v) :
    galRepSmall p m (loc q σ) v = Et.pullOneC p (Fiber.galQ _ (loc q σ)) v := by
  obtain ⟨v, rfl⟩ := (hEquiv p m).surjective v
  have hc : cycQ p (loc q σ) = 1 :=
    cycQ_inertia _ σ.property (fun e => hne (Subtype.ext e))
  rw [galRepSmall_hEquiv, galOneC_apply, hc]
  simp [hEquiv]

lemma res_inertia (hne : q ≠ p) (m : Lvl) (σ : inertia q) (v : (HSys p).V m) :
    res p q m (galRepSmall p m (loc q σ) v) =
      action p (.one le_rfl) σ (res p q m v) := by
  funext x
  rw [galRepSmall_inertia p hne, action_at _ _ _ _ _ (y := x) (by simp), res_at, res_at,
    ← LinearMap.comp_apply, ← Et.pullOneC_comp, ← LinearMap.comp_apply, ← Et.pullOneC_comp,
    qinc, Category.assoc, map_inc_assoc, ← Fiber.gal_embed]
  simp [Fiber.gal, Fiber.bmap]

end Tube

open Tube

section
variable (p q : Nat.Primes) (d : ℕ)

/-- Directed system with the SS tube cohomology spaces. -/
abbrev SSsys : DSys.{0} q d where
  V i := Space p q i
  act h := action p h 1
  act_K _ _ hg := action_K _ _ hg
  act_mul hg hh := (action_comp p hg hh _ _ _ _ rfl (one_mul _)).symm

def SSextra : (SSsys p q d).Extra (inertia q) where
  r i :=
    { toFun := action p (.one le_rfl)
      map_one' := action_K _ _ (one_mem _)
      map_mul' := fun _ _ => (action_comp _ (.one le_rfl) (.one le_rfl) _ _ _ _ (one_mul _) rfl).symm }
  comm h σ v := by
    change action p (.one le_rfl) _ (action p h _ _) = action p h _ (action p (.one le_rfl) _ _)
    rw [← LinearMap.comp_apply, action_comp _ _ _ _ _ h σ (one_mul _) (mul_one _),
      ← LinearMap.comp_apply, action_comp _ _ _ _ _ h σ (mul_one _) (one_mul _)]

/-- The representation on the SS tubes, at fixed q-depth. -/
abbrev SSRep := (SSsys p q d).colimExtra (SSextra p q d)

variable {q d}

/-- Action formula at the colimit. Use `Tube.action_at` to evaluate via
`Et.pullOneC` on a given point. -/
lemma SSRep_incl {i j : DLvl q d} (a k σ) {g}
    (h : Dom i j g) (e : depthEmbed q (a, k) = g) (v : Space p q i) :
    (SSRep p q d).ρ (a,k,σ) ((SSsys p q d).incl i v) =
      (SSsys p q d).incl j (action p h σ v) := by
  subst g
  rw [MovSys.colimExtra_incl _ _ _ _ _ h]
  exact congrArg _ (LinearMap.congr_fun (action_comp p h (.one le_rfl) 1 σ h σ (mul_one _) (one_mul _)) v)

end

variable {p : Nat.Primes}

def Tube.resFamily (hne : q ≠ p) (d : ℕ) :
    MovSys.ExtraFamily (depthExtra p q d) (SSextra p q d) where
  f i := res p q i
  act h x := res_act p h x
  extra i σ x := res_inertia p hne i σ x

/-- Equivariant restriction map. -/
def tubeRes (hne : q ≠ p) (d : ℕ) : (Hdepth p q d).Hom' (SSRep p q d) :=
  (resFamily hne d).hom

lemma tubeRes_iHdepth (hne : q ≠ p) (i : DLvl q d) (x) :
    tubeRes hne d (iHdepth p q d i x) =
      (SSsys p q d).incl i (res p q i (hEquiv p i x)) :=
  (resFamily hne d).hom_incl ..

/-! ## Ordinary vectors -/

section
variable (p q : Nat.Primes)

/-- H with action restricted to the local factor. -/
abbrev Hlocal := ((H p).pull (MonoidHom.inl _ _)).pull (GLAd.single q)

/-- Ordinary relation. The reciprocity convention is arithmetic. -/
structure IsOrdVec (d : ℕ) (x : H p) : Prop where
  fixed : x ∈ (Hlocal p q).Fixed (GLq.Kp q d)
  frob : x = GLq.upInv q d (Hlocal p q) ((H p).ρ (1,FrobQ q) x)
  inertia {σ : GQp q} (hs : σ ∈ inertia q) (u : ℚ_[q]ˣ)
      (hu : ((cyc q σ).val : ℚ_[q]) * u.val = 1) :
    (H p).ρ (1,loc q σ) x = (Hlocal p q).ρ (GLq.d q u) x

/-- Span of K-translates of ordinary vectors. -/
def ordSpan (d : ℕ) : Submodule ℂ (H p) :=
  Submodule.span ℂ {x | ∃ y, IsOrdVec p q d y ∧ ∃ k : GLq.K q, (Hlocal p q).ρ k y = x}

end

/-- Nearby sequence consequences. -/
class Nearby : Prop where
  bij {p q : Nat.Primes} (hne : q ≠ p) (d : ℕ) : Set.BijOn (tubeRes hne d)
    (Ksup (onK (Hdepth p q d))) (Ksup (onK (SSRep p q d)))
  ord {p q : Nat.Primes} (hne : q ≠ p) {d} (hd : 0 < d)
    (x : Hdepth p q d) (hx : tubeRes hne d x = 0) :
    fromHdepth p q d x ∈ ordSpan p q d

/-! ## Intermediate step -/

namespace Tube

/-- Input from finite-level geometry. -/
class FiniteNearby : Prop where
  bij {p q : Nat.Primes} (hne : q ≠ p) {d} (i : DLvl q d) :
    Set.BijOn (res p q i)
      (Ksup (((HSys p).depth q d).levelK i))
      (Ksup ((SSsys p q d).levelK i))
  ord {p q : Nat.Primes} (hne : q ≠ p) {d} (hd : 0 < d) (i : DLvl q d)
    (x : (HSys p).V i) (hx : res p q i x = 0) :
    (HSys p).incl i x ∈ ordSpan p q d

end Tube

theorem Nearby.assemblyStep [FiniteNearby] : Nearby where
  bij hne d := (resFamily hne d).bijOn_Ksup (FiniteNearby.bij hne)
  ord hne d hd x hx := by
    obtain ⟨i,y,hy,rfl⟩ := (resFamily hne d).ker_incl hx
    exact FiniteNearby.ord hne hd i y hy

end OAI.NumberTheory.Transcendence.Modularity.LLC
