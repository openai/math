module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformRelative
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hirsch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell

/-!
# The line with prime-power coefficients

Upgrade of the mod ℓ line splitting, for a strictly local base and varying
powers of ℓ. We lift a generator arbitrarily and show that on geometric
fibers the splitting lifts too. Inertia compatibility will come from
proper specialization to the closed point.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

namespace Sparse

def Pure (A : Cx) : Prop :=
  ∀ i, i%2 = 1 → Subsingleton (A.H i)

variable {A B C : Cx} {f : A ⟶ₖ B} {g : B ⟶ₖ C}

open Function

lemma left (s : Cx.ShortExact f g) (ha : Pure A) (hc : Pure C) (i) :
    Injective (f.H i) := by
  by_cases h : i%2 = 1
  · exact fun _ _ _ => (ha i h).allEq ..
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (s.exact_left (sub_add_cancel i 1) x).mp hx
  rw [(hc (i-1) (by omega)).allEq y 0, map_zero]

lemma right (s : Cx.ShortExact f g) (ha : Pure A) (hc : Pure C) (i) :
    Surjective (g.H i) := by
  intro y
  by_cases h : i%2 = 1
  · exact ⟨0,(hc i h).allEq ..⟩
  exact (s.exact_right rfl y).mp ((ha (i+1) (by omega)).allEq ..)

end Sparse

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjectiveLine

namespace Split

open Et
open Function (Injective Exact Bijective)

variable {S T : Scheme.{0}} {j i : ℤ}

lemma pure_center (R : Type) [CommRing R] (s : S) (hs : IsStrictCenter s) :
    Sparse.Pure (cochain R S) := by
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective s
  intro i hi
  -- qisos globalEval at strict center + aug
  have h : Subsingleton ((Cx.single 0 R).H i) := by
    rcases lt_or_ge i 0 with e|e
    · exact Cx.single.isGE.H i e
    · exact Cx.single.isLE.H i (by omega)
  exact (Hirsch.qiso_constant (K := Cx.single 0 R) ⟨0,Cx.single.isGE⟩
    hs.etCenter i).2.subsingleton

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma pure_line (h : Sparse.Pure (cochain R S)) {c : cohom R (ProjectiveLine S) 2}
    (hc : LineSplit (π S) c) :
    Sparse.Pure (cochain R (ProjectiveLine S)) := by
  intro i hi
  have : Subsingleton (cohom R S i) := h i hi
  have : Subsingleton (cohom R S (i-2)) := h _ (by omega)
  exact (hc (sub_add_cancel i 2)).2.subsingleton

def fold (c : cohom R (ProjectiveLine S) 2) (h : j + 2 = i) :
    cohom R S i × cohom R S j →+ cohom R (ProjectiveLine S) i where
  toFun x := pullH _ (π S) _ x.1 + cupH h (pullH _ (π S) _ x.2) c
  map_zero' := by simp
  map_add' _ _ := by simp; abel

abbrev pairPost (S : Scheme.{0}) (i j : ℤ) (a : R →+ R') :=
  ((post S a).H i).prodMap ((post S a).H j)

lemma post_pullH (a : R →+ R') (f : T ⟶ S) (x) :
    (post T a).H i (pullH _ f i x) = pullH _ f i ((post S a).H i x) := by
  change (post T a).H i ((Et.pull _ f).H i x) = _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, post_pull, Cx.Hom.comp_H]
  rfl

lemma post_fold (a : R →+* R') (c : cohom R (ProjectiveLine S) 2) (h : j+2=i) (x) :
    (post _ a.toAddMonoidHom).H i (fold c h x) =
      fold ((post _ a.toAddMonoidHom).H 2 c) h (pairPost S i j a.toAddMonoidHom x) := by
  change (post _ a.toAddMonoidHom).H i (pullH _ (π S) _ x.1 + cupH h _ c) = _
  rw [map_add, post_pullH, post_cupH, post_pullH]
  rfl

end

open Deep.ATower

variable (p : ℕ) [Fact p.Prime] (a b : ℕ)

abbrev mod {a b : ℕ} (e : a ≤ b) : ZMod (p^b) →+ ZMod (p^a) :=
  (ZMod.castHom (pow_dvd_pow p e) _).toAddMonoidHom

lemma coeff_exact (S : Scheme.{0}) :
    Cx.ShortExact (post S (inc p a b)) (post S (mod p (Nat.le_add_left b a))) :=
  shortExact_post S (inc_injective p a b) (inc_exact p a b)
    (base_surjective p (Nat.le_add_left b a))

lemma right_surj (s : S) (hs : IsStrictCenter s) {a b : ℕ} (h : a ≤ b) :
    Function.Surjective ((post S (mod p h)).H i) := by
  obtain ⟨d,rfl⟩ : ∃ d, b = d+a := ⟨b-a,by omega⟩
  exact Sparse.right (coeff_exact p d a S) (pure_center _ s hs) (pure_center _ s hs) i

omit [Fact p.Prime] in
lemma inc_mod (x) :
    (post S (inc p a b)).H i ((post S (mod p (Nat.le_add_right a b))).H i x) = p^b • x := by
  have e : (inc p a b).comp (mod p (Nat.le_add_right a b)) =
      DistribSMul.toAddMonoidHom _ (p^b : ZMod (p^(a+b))) := by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
    simp [mod, inc_intCast]
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp,
    e, post_smul, Cx.smulMap_H_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

abbrev red {a b} (e : a ≤ b) : cohom (ZMod (p^b)) S i →+ cohom (ZMod (p^a)) S i :=
  (post S (mod p e)).H i

omit [Fact p.Prime] in
lemma red_fold {a b} (e : a ≤ b) (c : cohom (ZMod (p^b)) (ProjectiveLine S) 2)
    (h : j+2=i) (x) :
    red p e (fold c h x) =
      fold (red p e c) h (pairPost S i j (mod p e) x) :=
  post_fold _ c h x

lemma split_step (s : S) (hs : IsStrictCenter s)
    (c : cohom (ZMod (p^(a+b))) (ProjectiveLine S) 2)
    (ha : LineSplit (π _) (red p (Nat.le_add_right _ _) c))
    (hb : LineSplit (π _) (red p (Nat.le_add_left _ _) c)) :
    LineSplit (π _) c := by
  intro i j h
  let ca := red p (Nat.le_add_right _ _) c
  let cb := red p (Nat.le_add_left _ _) c
  let l := pairPost S i j (inc p a b)
  let r (d : ℕ) (hd : d ≤ a+b) := pairPost S i j (mod p hd)
  have sur (d : ℕ) (hd : d ≤ a+b) : Function.Surjective (r d hd) := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := right_surj p s hs hd x
    obtain ⟨y,rfl⟩ := right_surj p s hs hd y
    exact ⟨⟨x,y⟩, rfl⟩
  have left (x) :
      (post _ (inc p a b)).H i (fold ca h x) = fold c h (l x) := by
    obtain ⟨y,rfl⟩ := sur a (by omega) x
    rw [← red_fold, inc_mod, ← map_nsmul]
    congr 1
    exact Prod.ext (inc_mod ..).symm (inc_mod ..).symm
  have ba : Bijective (fold ca h) := ha h
  have bb : Bijective (fold cb h) := hb h
  have inj := Sparse.left (coeff_exact p a b (ProjectiveLine S))
    (pure_line (pure_center _ s hs) ha) (pure_line (pure_center _ s hs) hb) i
  change Bijective (fold c h)
  have bd : b ≤ a+b := by omega
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : r b bd x = 0 := by
      apply bb.1
      rw [map_zero, ← red_fold, hx, map_zero]
    obtain ⟨y,rfl⟩ : ∃ y, l y = x := by
      obtain ⟨y,hy⟩ := ((coeff_exact p a b S).exact_mid i x.1).mp (congrArg Prod.fst hx')
      obtain ⟨z,hz⟩ := ((coeff_exact p a b S).exact_mid j x.2).mp (congrArg Prod.snd hx')
      exact ⟨⟨y,z⟩, Prod.ext hy hz⟩
    have : y = 0 := ba.1 (inj (by rw [left, hx, map_zero, map_zero]))
    rw [this,map_zero]
  · intro z
    obtain ⟨x,hx⟩ := bb.2 (red p bd z)
    obtain ⟨x,rfl⟩ := sur b bd x
    obtain ⟨y,hy⟩ := ((coeff_exact p a b _).exact_mid i (z - fold c h x)).mp (by
      change red p bd _ = _
      rw [map_sub, red_fold, sub_eq_zero]
      exact hx.symm)
    obtain ⟨y,rfl⟩ := ba.2 y
    exact ⟨l y + x, by rw [map_add, ← left, hy, sub_add_cancel]⟩


omit [Fact p.Prime] in
lemma red_red {a b d : ℕ} (e : a ≤ b) (f : b ≤ d) (x : cohom (ZMod (p^d)) S i) :
    red p e (red p f x) = red p (e.trans f) x := by
  have eq : (mod p e).comp (mod p f) = mod p (e.trans f) := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
    simp [mod]
  unfold red
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, eq]

omit [Fact p.Prime] in
lemma red_self {a : ℕ} (x : cohom (ZMod (p^a)) S i) : red p le_rfl x = x := by
  have eq : mod p (le_refl a) = AddMonoidHom.id _ := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
    simp [mod]
  unfold red
  rw [eq, post_id, Cx.Hom.id_H]
  rfl

lemma boost (s : S) (hs : IsStrictCenter s) (h : 1 ≤ a)
    (c : cohom (ZMod (p^a)) (ProjectiveLine S) 2)
    (hc : LineSplit (π _) (red p h c)) :
    LineSplit (π _) c := by
  induction a, h using Nat.le_induction with
  | base => rwa [red_self] at hc
  | succ a ha ih =>
    exact split_step p a 1 s hs c (ih _ (by rw [red_red]; exact hc)) hc

lemma liftable (s : S) (hs : IsStrictCenter s) (h : 1 ≤ a)
    (c : cohom (ZMod (p^1)) (ProjectiveLine S) 2)
    (hc : LineSplit (π _) c) :
    ∃ d, red p h d = c := by
  induction a, h using Nat.le_induction with
  | base => exact ⟨c, red_self ..⟩
  | succ a ha ih =>
    obtain ⟨d,hd⟩ := ih
    have hd' := boost p a s hs ha d (by rw [hd]; exact hc)
    exact Sparse.right (coeff_exact p a 1 (ProjectiveLine S))
      (pure_line (pure_center _ s hs) hd') (pure_line (pure_center _ s hs) hc) 2 c

variable [EtProperBaseChange.{0}]

lemma global (s : S) (hs : IsStrictCenter s) (h : 1 ≤ a)
    (c : cohom (ZMod (p^1)) (ProjectiveLine S) 2)
    (hc : ∀ {Y : Scheme} (f : Y ⟶ S), LineSplit (π _) (pullH _ (map f) 2 c)) :
    ∃ d : cohom (ZMod (p^a)) (ProjectiveLine S) 2,
    ∀ {Y : Scheme} (f : Y ⟶ S), LineSplit (π _) (pullH _ (map f) 2 d) := by
  have hc' := hc (𝟙 _)
  rw [map_id, pullH_id] at hc'
  obtain ⟨d,hd⟩ := liftable p a s hs h c hc'
  refine ⟨d, ?_⟩
  intro Y f
  refine LineSplit.of_fiber _ isAddTorsion_of_finite _ ?_
  intro L _ _ z
  refine ⟨_,_,_,isPullback_map z,
    boost p a default (isStrictCenter_field _) h _ ?_⟩
  rw [pullH_pullH, ← map_comp]
  unfold red at *
  rw [post_pullH, hd]
  exact hc _

public theorem split [EtHasLineGenerator] [EtIntegralBC.{1}]
    (s : S) (hs : IsStrictCenter s) (h : 1 ≤ a) (z : KummerRoot.On p S) :
    ∃ c : cohom (ZMod (p^a)) (ProjectiveLine S) 2,
    ∀ {Y : Scheme} (f : Y ⟶ S), LineSplit (π _) (pullH _ (map f) 2 c) := by
  obtain ⟨L⟩ := EtHasLineGenerator.nonempty p (Fact.out (p := p.Prime) |>.one_lt)
  have : ∃ d : cohom (ZMod (p^1)) (ProjectiveLine S) 2,
      ∀ {Y : Scheme} (f : Y ⟶ S), LineSplit (π _) (pullH _ (map f) 2 d) := by
    rw [pow_one]
    exact ⟨L.c z,fun f => by rw [L.naturalH]; exact L.split _⟩
  obtain ⟨d,hd⟩ := this
  exact global p a s hs h d hd

public theorem fixed {n : ℕ} [NeZero n] (x : S.GeomPt) (hx : IsStrictCenter x.center)
    (σ : S ⟶ S) (h : x.hom ≫ σ = x.hom)
    (c : cohom (ZMod n) (ProjectiveLine S) i) :
    pullH _ (map σ) i c = c := by
  have comp : (EtSite.map (map x.hom)).Compare (coeff (ZMod n) _) :=
    EtProperBaseChange.compare (isPullback_map x.hom)
      hx (isStrictCenter_field default) rfl (Et.coeff_isGE _ _).boundedBelow
      (CxSh.KilledBy.of_scalar.isTorsion (NeZero.pos n))
  have eq : (Et.pull (ZMod n) (map x.hom)).Qiso :=
    comp.arrow (.const _ (.id _)) rfl (fun _ _ => Function.bijective_id)
  have inj : Injective (pullH (ZMod n) (map x.hom) i) := (eq i).1
  exact inj (by rw [pullH_pullH, ← map_comp, h])

end Split

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
