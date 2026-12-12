module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.EllKummer
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Bridge
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgExtract
import OAI.NumberTheory.Transcendence.Deep.Et.OneTorsion

/-!
# The outliers

For exceptional j's we have constructed modular parametrizations.
Put the Kummer classes together to exhibit the desired Galois
representation in modular-curve cohomology. This lets us detect
the requisite form directly, bypassing the abstract lifting theorem.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Arith

namespace EllKummer

/-! ## Pass Kummer classes to étale cohomology -/

section
open AbSh.single

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {Y : Scheme.{0}}

abbrev cmp : (AbSh.const (EtSite Y) A).H 1 →+ Et.cohom A Y 1 :=
  (toConst _ 0 A).rg.H 1

lemma cmp_inj : Function.Injective (cmp (A := A) (Y := Y)) := by
  refine Function.LeftInverse.injective (g := (fromConst _ 0 A).rg.H 1) (fun x => ?_)
  rw [cmp, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
    fromConst_toConst,CxSh.Hom.rg_id,Cx.Hom.id_H]
  rfl

lemma cmp_post (u : A →+ B) (x : (AbSh.const (EtSite Y) A).H 1) :
    (Et.post Y u).H 1 (cmp x) = cmp ((AbSh.Hom.const _ u).H 1 x) := by
  change _ = (toConst _ 0 B).rg.H 1 (((AbSh.Hom.const _ u).single 0).rg.H 1 x)
  unfold cmp Et.post
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp]
  rfl

lemma cmp_arrow (u : A →+ B) (x : (AbSh.const (EtSite Y) A).H 1) (f : Y ⟶ Y) :
    (Et.post Y u).H 1 ((Et.pull A f).H 1 (cmp x)) =
      cmp ((AbSh.Arrow.const (EtSite.map f) u).H 1 x) := by
  change _ = (toConst _ 0 B).rg.H 1 (((AbSh.Arrow.const _ u).single 0).rg.H 1 x)
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Et.rg_post_pull]
  unfold cmp
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp]
  rw [toConst_natural]
end

section
variable {Y : Scheme.{0}} {M N O : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]

abbrev H (Y : Scheme.{0}) (M : Type) [AddCommGroup M] := Et.cohom M Y 1
abbrev push (f : M →+ N) : H Y M →+ H Y N := (Et.post Y f).H 1
abbrev act (g : Y ⟶ Y) : H Y M →+ H Y M := (Et.pull M g).H 1

lemma push_comp (f : M →+ N) (g : N →+ O) (x : H Y M) :
    push g (push f x) = push (g.comp f) x := by
  rw [push,push,push,Et.post_comp,Cx.Hom.comp_H]
  rfl

lemma push_add (f g : M →+ N) (x : H Y M) :
    push (f + g) x = push f x + push g x := by
  rw [push,push,push,Et.post_add,Cx.Hom.add_H]
  rfl

lemma push_act (f : M →+ N) (g : Y ⟶ Y) (x : H Y M) :
    push f (act g x) = act g (push f x) := by
  unfold push act
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Et.post_pull, Cx.Hom.comp_H]
  rfl

lemma push_smul {R : Type} [Ring R] [Module R M] (r : R) (x : H Y M) :
    push (DistribSMul.toAddMonoidHom M r) x = r • x := by
  rw [push,Et.post_smul,Cx.smulMap_H_apply]

lemma vanish {R : Type} [Ring R] [Module R M] (b : Module.Basis (Fin 2) R M)
    (x : H Y M) (h : ∀ i, push (b.coord i).toAddMonoidHom x = 0) : x = 0 := by
  let inb (i) : R →+ M := (LinearMap.toSpanSingleton R M (b i)).toAddMonoidHom
  have e : AddMonoidHom.id M =
      (inb 0).comp (b.coord 0).toAddMonoidHom + (inb 1).comp (b.coord 1).toAddMonoidHom := by
    refine AddMonoidHom.ext (fun v => ?_)
    simpa only [Fin.sum_univ_two] using! (b.sum_repr v).symm
  have i : push (AddMonoidHom.id M) x = x := by rw [push,Et.post_id,Cx.Hom.id_H]; rfl
  rw [← i,e,push_add, ← push_comp, ← push_comp, h,h,map_zero,map_zero,zero_add]

end

/-! ## The two coordinate classes -/

open Deep LLC PadicInt TateModule

variable {Y : Scheme.{0}} {p : Nat.Primes} {E : EC ℚ}

abbrev Z (Y : Scheme.{0}) := Fiber Y qbar
abbrev pr (Y : Scheme.{0}) := Fiber.snd Y qbar
abbrev W (E : EC ℚ) (p : Nat.Primes) (n : ℕ) := ker E qbar (p.val^n)
abbrev Rn (p : Nat.Primes) (n : ℕ) := ZMod (p.val^n)

lemma sur (E : EC ℚ) (p : Nat.Primes) :
    Function.Surjective (fun P : (geometric E).Pt => p.val • P) :=
  (geometric E).nsmul_surjective p.2.ne_zero

variable (b : E.Frame p)

abbrev coord (i : Fin 2) (n : ℕ) : W E p n →+ Rn p n :=
  ((redBasis b (sur E p) n).coord i).toAddMonoidHom

lemma coord_red (i : Fin 2) (n : ℕ) (x) :
    coord b i n (red n x) = toZModPow n (b.repr x i) :=
  redBasis_repr b (sur E p) _ _ _

variable (a : Z Y ⟶ E.scheme.X)

def delta (p : Nat.Primes) (n : ℕ) : H (Z Y) (W E p n) :=
  cmp (kum E (pr Y) (pow_ne_zero n p.2.ne_zero) a)

def xs (i : Fin 2) (n : ℕ) : H (Z Y) (Rn p n) :=
  push (coord b i n) (delta a p n)

lemma compat (i : Fin 2) {m n} (h : m ≤ n) :
    push ((ATower.base p).map h) (xs b a i n) = xs b a i m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let d := p.val^k
  let f : W E p (m+k) →+ W E p m :=
    { toFun := fun P => ⟨d • P.val, by
        change p.val^m • (p.val^k • P.val) = 0
        rw [← mul_smul, ← pow_add]
        exact P.property⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun _ _ => Subtype.ext (smul_add ..) }
  have eq : push f (delta a p (m+k)) = delta a p m := by
    rw [delta,push,cmp_post,
      kum_change E _ d (pow_add p.val m k).symm f (fun _ => rfl) _ (pow_ne_zero m p.2.ne_zero)]
    rfl
  have square : ((ATower.base p).map h).comp (coord b i (m+k)) = (coord b i m).comp f := by
    apply AddMonoidHom.ext
    intro t
    obtain ⟨x,rfl⟩ := red_surjective (sur E p) (m+k) t
    have tr : f (red _ x) = red _ x := Subtype.ext (step_iter x m k)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, tr, coord_red, coord_red, ATower.base_map]
    exact cast_toZModPow _ _ h _
  rw [xs,xs,push_comp,square,← push_comp,eq]

def ys (i : Fin 2) : (etOne p Y).Lim :=
  ⟨xs b a i, fun h => compat b a i h⟩

lemma ys_ne (ha : Geometry.Stout a) : ys b a ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := ha p
  have d : delta a p n = 0 :=
    vanish (redBasis b (sur E p) n) _ (fun i =>
      congrArg (fun f : Fin 2 → (etOne p Y).Lim => f i n) h)
  obtain ⟨c,hc⟩ := kum_zero E (pr Y) (pow_ne_zero n p.2.ne_zero) a
    (cmp_inj (d.trans (map_zero _).symm))
  exact hn _ hc

/-! ## Galois action -/

open Fiber

variable (g : GQ)

abbrev gal (E : EC ℚ) (p : Nat.Primes) (g : GQ) (n : ℕ) : W E p n →+ W E p n :=
  (E.galTor _ g).toAddMonoidHom

lemma square (n : ℕ) (i : Fin 2) :
    (coord b i n).comp (gal E p g n) =
      (DistribSMul.toAddMonoidHom _ ((E.rho b g).val i 0)).comp (coord b 0 n) +
      (DistribSMul.toAddMonoidHom _ ((E.rho b g).val i 1)).comp (coord b 1 n) := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨x,rfl⟩ := red_surjective (sur E p) _ t
  have eq : gal E p g n (red n x) = red n (E.galTate p g x) := rfl
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,eq,coord_red,coord_red,coord_red,E.rho_val,
    ← LinearMap.toMatrix_mulVec_repr b b, Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    map_add,map_mul,map_mul]
  rfl

lemma delta_gal (ha : galQ Y g ≫ a = a) (n : ℕ) :
    push (gal E p g n) (act (galQ Y g) (delta a p n)) = delta a p n := by
  rw [delta,push,act,cmp_arrow,
    kum_gal E _ (galQ Y g) g.toRingHom (map_snd ..) _ (fun _ => rfl),ha]

lemma ys_gal (ha : galQ Y g ≫ a = a) (i : Fin 2) :
    ys b a i =
      (E.rho b g).val i 0 • (Et.pullTower p 1 (galQ Y g)).lim (ys b a 0) +
      (E.rho b g).val i 1 • (Et.pullTower p 1 (galQ Y g)).lim (ys b a 1) := by
  apply ATower.Lim.ext
  intro n
  have e := congrArg (push (coord b i n)) (delta_gal a g ha n)
  rw [push_comp,square,push_add, ← push_comp, ← push_comp,push_smul,push_smul,
    push_act,push_act] at e
  exact e.symm

/-! ## Complexifying -/

open scoped CScalar Matrix

def c (i : Fin 2) : (etOne p Y).CX :=
  (etOne p Y).toCX (ys b a i)

lemma c_ne (ha : Geometry.Stout a) : c b a ≠ 0 := fun h =>
  ys_ne b a ha (funext fun i => (etOne p Y).toCX_injective
    ((congrFun h i).trans (map_zero _).symm))

abbrev rC : GR GQ ℂ := (E.rho b).map (algebraMap ℤ_[p] ℂ)

lemma c_gal (ha : galQ Y g ≫ a = a) (i : Fin 2) :
    c b a i =
      (rC b g).val i 0 • (Et.pullTower p 1 (galQ Y g)).cx (c b a 0) +
      (rC b g).val i 1 • (Et.pullTower p 1 (galQ Y g)).cx (c b a 1) := by
  have e := congrArg (etOne p Y).toCX (ys_gal b a g ha i)
  rw [map_add,map_smul,map_smul, ← ATower.Hom.cx_toCX, ← ATower.Hom.cx_toCX,
    ← algebraMap_smul ℂ, ← algebraMap_smul ℂ ((E.rho b g).val i 1)] at e
  exact e

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (z : Fin 2 → V)

def pair : (Fin 2 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj 0).smulRight (z 1) - (LinearMap.proj 1).smulRight (z 0)

lemma pair_def (v) : pair z v = v 0 • z 1 - v 1 • z 0 := rfl

lemma pair_ne (h : z ≠ 0) : pair z ≠ 0 := by
  intro e
  have e' (v : Fin 2 → ℂ) : v 0 • z 1 - v 1 • z 0 = 0 := LinearMap.congr_fun e v
  apply h
  funext i
  fin_cases i
  · simpa using e' ![0,1]
  · simpa using e' ![1,0]

lemma pair_change (r : Matrix (Fin 2) (Fin 2) ℂ) (g : V →ₗ[ℂ] V)
    (h : ∀ i, z i = r i 0 • g (z 0) + r i 1 • g (z 1)) (v) :
    r.det • g (pair z v) = pair z (r *ᵥ v) := by
  rw [pair_def,map_sub,map_smul,map_smul]
  conv_rhs =>
    rw [pair_def]
    lhs; rhs; rw [h]
  conv_rhs => rhs; rhs; rw [h]
  simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  module
end

variable (G : EC.GoodTheory)
include G

lemma rC_det : ((rC b).det g).val = algebraMap ℤ_[p] ℂ (Local.cycQ p g).val := by
  rw [rC,GR.det_map,G.det]
  rfl

lemma pair_gal (ha : galQ Y g ≫ a = a) (v) :
    galOneC p Y g (pair (c b a) v) = pair (c b a) ((rC b g).val *ᵥ v) := by
  rw [galOneC_apply, ← rC_det b g G]
  exact pair_change _ _ _ (c_gal b a g ha) _

end EllKummer

/-! ## Extracting the form -/

open Filter LLC EllKummer
open scoped CScalar

variable (G : EC.GoodTheory) [DelExtract] [Model]

include G

lemma extract {E : EC ℚ} {p : Nat.Primes} {m : Lvl} (b : E.Frame p)
    (ha : (E.rho b).AbsIrr) (h : Geometry.HasGeneric E m) :
    E.WeakModular := by
  obtain ⟨a,stout,fix⟩ := Geometry.exists_map (K := qbar) h
  obtain ⟨f,hf⟩ := DelExtract.detect p m (rC b) (ha.map _) _
    (pair_ne _ (c_ne b a stout)) (fun g => pair_gal b a g G (fix _))
  refine ⟨MixedTate.Modular.Weight.two f,?_⟩
  filter_upwards [eventually_cofinite_ne p,f.good_cofinite,G.eventually b] with q hq qf hg
  obtain ⟨t,d⟩ := hf q hq qf
  constructor
  · rw [rC,GR.tr_map,hg.2,map_intCast] at t
    exact t
  · rw [rC_det b _ G,cycQ_FrobQ hq,map_natCast,
      MixedTate.Modular.Weight.Newform.S,pow_zero,one_mul] at d
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.2.ne_zero)
      (d.symm.trans (mul_one _).symm)

theorem assemblyStepOutlier : OutlierTheorem := by
  rintro E a b s ⟨h,ha,hb⟩
  obtain ⟨u⟩ := G.frame E p₂
  obtain ⟨c⟩ := s.cubic (residual u)
  have irr := c.absolute (six_sthree (.inl h) s.ne s.j_eq)
  obtain ⟨m,hm⟩ := Geometry.four_hasGeneric s h ha hb
  exact extract G u ((GR.absIrr_map _ PadicInt.toZMod).mp irr) hm

end OAI.NumberTheory.Transcendence.Modularity.Switch
