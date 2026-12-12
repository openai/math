module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk

/-!
# An edge-of-hypercohomology nilpotence lemma

We need both directions: from stalks to global cohomology, and back when
nilpotence is known outside a closed point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

open Function (Bijective)

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Iterated difference. -/
def tdif (f : A →+ A) : ℕ → A →+ A
  | 0 => .id _
  | n+1 => f.comp (tdif f n) - tdif f n

def Killed (f : A →+ A) (n : ℕ) : Prop :=
  ∀ x, tdif f n x = 0

variable {f : A →+ A} {g : B →+ B} {n m : ℕ}

lemma tdif_nat (a : A →+ B) (h : ∀ x, a (f x) = g (a x)) (n) (x) :
    a (tdif f n x) = tdif g n (a x) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [tdif, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      map_sub, h, ih]

lemma tdif_add (f : A →+ A) (n m) (x) :
    tdif f (n + m) x = tdif f m (tdif f n x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, tdif, tdif]
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, ih]

lemma Killed.mono (h : Killed f n) (e : n ≤ m) : Killed f m := by
  obtain ⟨_,rfl⟩ := Nat.exists_eq_add_of_le e
  intro x
  rw [tdif_add, h, map_zero]

lemma Killed.of_surjective (h : Killed f n) (a : A →+ B) (ha : Function.Surjective a)
    (e : ∀ x, a (f x) = g (a x)) : Killed g n := by
  intro y
  obtain ⟨x,rfl⟩ := ha y
  rw [← tdif_nat a e, h, map_zero]

lemma Killed.of_injective (h : Killed g n) (a : A →+ B) (ha : Function.Injective a)
    (e : ∀ x, a (f x) = g (a x)) : Killed f n := by
  intro x
  apply ha
  rw [tdif_nat a e, h, map_zero]

end

namespace Edge

open CxSh
variable {S : Site} {A B C : CxSh S}

section
variable {D : AbSh S}

def difSh (f : D.Hom D) : ℕ → D.Hom D
  | 0 => .id _
  | n+1 => f.comp (difSh f n) - difSh f n

lemma difSh_app (f : D.Hom D) (n) (p) :
    (difSh f n).app p = tdif (f.app p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f.app p).comp ((difSh f n).app p) - ((difSh f n).app p) = _
    rw [ih, tdif]

lemma difSh_rg (f : D.Hom D) (n) (k i : ℤ) :
    ((difSh f n).single k).rg.H i = tdif ((f.single k).rg.H i) n := by
  let F : D.Hom D →+ (_ →+ _) := {
    toFun := fun u => (u.single k).rg.H i
    map_zero' := by simp
    map_add' := fun u v => by rw [AbSh.Hom.single_add, Hom.rg_add, Cx.Hom.add_H]
  }
  have e (m : ℕ) : F (difSh f m) = tdif (F f) m := by
    induction m with
    | zero => simp [F, difSh, tdif]
    | succ m ih =>
      rw [difSh, map_sub, tdif, ← ih]
      simp [F, Hom.rg_comp, AbSh.Hom.single_comp]
  exact e n

lemma killed_single {f : D.Hom D} {n} (h : ∀ p, Killed (f.app p) n) (k i : ℤ) :
    Killed ((f.single k).rg.H i) n := by
  have hz : difSh f n = 0 := AbSh.Hom.ext (funext fun p => by
    rw [difSh_app]; exact AddMonoidHom.ext (h p))
  intro x
  rw [← difSh_rg, hz]
  simp

end

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.Cx_comm
    {X Y : Cx} {u : X ⟶ₖ X} {v : Y ⟶ₖ Y} {a : X ⟶ₖ Y}
    (h : a.comp u = v.comp a) (i : ℤ) (x) :
    a.H i (u.H i x) = v.H i (a.H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, h, Cx.Hom.comp_H]
  rfl

lemma sq {u : A.Hom A} {v : B.Hom B} {a : A.Hom B}
    (h : a.comp u = v.comp a) : a.rg.comp u.rg = v.rg.comp a.rg := by
  rw [← Hom.rg_comp, ← Hom.rg_comp, h]

variable {f : A.Hom A} {n : ℕ}

abbrev lower (f : A.Hom A) (i) := f.restrict (truncGEKer.mapsTo' f i)
abbrev trunc (f : A.Hom A) (i) := f.restrict (truncLE.mapsTo' f i)

def Low (f : A.Hom A) (k : ℕ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < k → ∀ p, Killed ((f.app p).H j) n

abbrev sub (A : CxSh S) (i : ℤ) :=
  Subcomplex.inclusion (truncGEKer.le (X := A) (n := i))

lemma sub_sq (f : A.Hom A) (k) :
    (sub A k).comp (lower f k) = (trunc f k).comp (sub A k) := rfl

lemma kernel {i k : ℤ} (h : Killed ((lower f k).rg.H i) n) {x}
    (e : (truncLE.proj A k).rg.H i x = 0) :
    tdif ((trunc f k).rg.H i) n x = 0 := by
  obtain ⟨y,rfl⟩ := ((truncLE.shortExact A k).rg.exact_mid i x).mp e
  rw [← tdif_nat (f := (lower f k).rg.H i) _ (Cx_comm (sq (sub_sq f k)) i), h, map_zero]

lemma killed_lower {k : ℕ} (ha : A.IsGE 0) (h : Low f k n) (i : ℤ) :
    Killed ((lower f k).rg.H i) (k*n) := by
  induction k with
  | zero =>
    let K := A.truncGEKer (0 : ℕ)
    have hz : (0 : K.cx.Hom K.cx).Qiso := by
      intro p j
      have : Subsingleton ((K.cx.stalk p).H j) := by
        rcases lt_or_ge j 0 with hj|hj
        · exact (K.isGE_cx ha).H p j hj
        · exact truncGEKer.isHLE (i := -1) rfl p j (by omega)
      constructor
      · exact fun _ _ _ => Subsingleton.elim ..
      · exact fun y => ⟨0, Subsingleton.elim ..⟩
    intro x
    apply (hz.rg i).1
    rw [Hom.rg_zero, Cx.Hom.zero_H]
    rfl
  | succ k ih =>
    let a := Subcomplex.inclusion (truncGEKer.of_lt
      (X := A) (show (k : ℤ) < k.succ by omega))
    have e : a.Qiso := truncGEKer.qiso_inclusion (by omega)
    have r : a.comp (trunc f k) = (lower f k.succ).comp a := rfl
    refine Killed.of_surjective (f := (trunc f k).rg.H i) ?_
      (a.rg.H i) (e.rg i).2 (Cx_comm (sq r) i)
    intro x
    rw [Nat.succ_mul, Nat.add_comm, tdif_add]
    apply kernel (ih fun j e => h j (by omega))
    rw [tdif_nat _ (Cx_comm (sq (truncLE.naturality' f _).symm) i)]
    exact killed_single (f := f.H k) (h k (by omega)) k i _

lemma detect {i : ℤ} (ha : A.IsGE i) (x : A.Rsections.H i)
    (h : ∀ p, (A.god.globalEval p).H i x = 0) : x = 0 := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  suffices x = 0 from this ▸ Cx.cl_zero
  apply section_ext
  rintro p ⟨⟩
  have w := h p
  rw [Cx.Hom.H_cl _ hx, Cx.cl_eq_zero (hx.map _), Cx.bdry_iff (sub_add_cancel _ 1)] at w
  obtain ⟨y,hy⟩ := w
  rw [(ha.god p (i-1) (by omega)).allEq y 0, map_zero] at hy
  exact hy.symm

lemma eval (a : A.Hom B) (p) (i) (x) :
    (B.god.globalEval p).H i (a.rg.H i x) =
      (a.god.app p).H i ((A.god.globalEval p).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
  rfl

lemma inc_sq (f : A.Hom A) (i) :
    (A.truncLE i).ι.comp (trunc f i) = f.comp (A.truncLE i).ι := rfl

theorem edge {k : ℕ} (ha : A.IsGE 0) (h : Low f k n) (x : A.Rsections.H k)
    (hx : ∀ p, (A.god.globalEval p).H k x = 0) :
    tdif (f.rg.H k) (k*n) x = 0 := by
  have e : (A.truncLE k).ι.QisoLE k := truncLE.qisoLE
  obtain ⟨y,rfl⟩ := (e.rg k le_rfl).2 x
  rw [← tdif_nat _ (Cx_comm (sq (inc_sq f k)) k),
    kernel (killed_lower ha h k), map_zero]
  apply detect (AbSh.single.isGE _ _)
  intro p
  have hy : _ := hx p
  rw [eval] at hy ⊢
  rw [(e.god p k le_rfl).1 (hy.trans (map_zero _).symm), map_zero]

lemma edge_global {k : ℕ} {m : ℕ} (ha : A.IsGE 0) (h : Low f k n)
    (hg : Killed (f.rg.H k) m) :
    Killed (((f.H k).single k).rg.H k) (k*n + m) := by
  let s := (truncLE.shortExact A k).rg
  have htr : Killed ((trunc f k).rg.H k) m := hg.of_injective _
    ((truncLE.qisoLE (X := A) (n := k)).rg k le_rfl).1
    (Cx_comm (sq (inc_sq f k)) k)
  have h₁ := sq (sub_sq f k)
  have h₂ := sq (truncLE.naturality' f k).symm
  intro x
  have : s.δ rfl (tdif (((f.H k).single k).rg.H k) (k*n) x) = 0 := by
    rw [tdif_nat _ (s.naturality s _ _ _ h₁ h₂ rfl)]
    exact killed_lower ha h _ _
  obtain ⟨y, hy⟩ := (s.exact_right _ _).mp this
  rw [tdif_add, ← hy, ← tdif_nat _ (Cx_comm h₂ k), htr, map_zero]

end Edge
namespace Edge
open AlgebraicGeometry CategoryTheory CxSh
universe u
variable {X D : Scheme.{0}}

private lemma on_eval {S : Site} {A : CxSh S} {g : A.Hom A} {i}
    (hl : A.IsLE i) (hg : A.IsGE i) (hz : g.rg.H i = 0) (p) (x) :
    (g.app p).f i ((A.globalEval p).f i x) = 0 := by
  let y := (A.augment.arrow.global).f i x
  have hx : A.globalCx.Cycle x :=
    (Cx.cycle_iff rfl x).mpr ((hl.sectionCx _ _ (by omega)).allEq ..)
  have hy : A.Rsections.Cycle y := hx.map _
  have w : g.rg.f i y = 0 := by
    have hy' : A.Rsections.cl (g.rg.f i y) = 0 := by rw [← Cx.Hom.H_cl _ hy, hz]; rfl
    rw [Cx.cl_eq_zero (hy.map _), Cx.bdry_iff (sub_add_cancel _ 1)] at hy'
    obtain ⟨z,hz⟩ := hy'
    rw [← hz, (hg.god.sectionCx _ _ (by omega)).allEq z 0, map_zero]
  apply A.augment_injective p i
  rw [map_zero]
  change ((A.augment.comp g).app p).f i _ = _
  rw [Hom.augment]
  exact (congrArg ((A.god.globalEval p).f i) w).trans (map_zero _)

variable [EtIntegralBC.{u}]

private lemma supported (d : D ⟶ X) [IsClosedImmersion d] (q : D.GeomPt)
    (hq : IsStrictCenter q.center)
    {A : CxSh.{_,u} (EtSite X)} (f : A.Hom A) (i : ℤ)
    (h : ∀ p : X.GeomPt, p.center ∉ Set.range d → ∀ x, (f.app p).f i x = 0)
    (x) :
    ∃ y, (A.globalEval (q.push d)).f i y = (f.app (q.push d)).f i x := by
  let p := q.push d
  let F := EtSite.map d
  let a := toClip d A
  let B := clip d A
  let b (r) := (a.app r).f i
  choose g hg using (fun r z => (surjective_toClip d A r i : Function.Surjective (b r)) z)
  let k r z := (f.app r).f i (g r z)
  have eq (r : X.GeomPt) (z) : k r (b r z) = (f.app r).f i z := by
    unfold k
    by_cases hr : r.center ∈ Set.range d
    · rw [(bijective_toClip d A r hr i).1 (hg r (b r z))]
    · rw [h r hr, h r hr]
  have map : (B.sheets i).Map (A.sheets i) k :=
    (a.map i).of_surjective (fun r => surjective_toClip d A r i) (by
      change (A.sheets i).Map _ (fun r z => k r (b r z))
      simp only [eq]
      exact f.map i)
  obtain ⟨t,ht⟩ : ∃ t, (B.globalEval p).f i t = b p x := by
    let C := F.pullCx A
    obtain ⟨s,hs⟩ := (C.globalEval_bijective hq.etCenter i).2
      (((F.counitCx C).app q).f i (b p x))
    rw [← F.counit_pushToStalk C] at hs
    exact ⟨(F.globalToPush C).f i s, (EtIntegralBC.counit_closed d C q i).1 hs⟩
  refine ⟨⟨_, map.comp t.map⟩, ?_⟩
  change k p ((B.globalEval p).f i t) = _
  rw [ht, eq]

private lemma skyscraper (d : D ⟶ X) [IsClosedImmersion d] (q : D.GeomPt)
    (hq : IsStrictCenter q.center)
    {T : AbSh.{_,u} (EtSite X)} (f : T.Hom T) (i : ℤ) {m n : ℕ}
    (h : ∀ p : X.GeomPt, p.center ∉ Set.range d → Killed (f.app p) m)
    (hg : Killed ((f.single i).rg.H i) n) :
    Killed (f.app (q.push d)) (m + n) := by
  let A := T.single i
  let g l : A.Hom A := (difSh f l).single i
  have hz : (g n).rg.H i = 0 := (difSh_rg ..).trans (AddMonoidHom.ext hg)
  let v r : ((A.stalk r).E i) →+ _ := Cx.single.val
  have eq (r l z) : v r (((g l).app r).f i z) = tdif (f.app r) l (v r z) := by
    rw [← difSh_app]
    rfl
  intro x
  obtain ⟨y,hy⟩ := supported d q hq (g m) i (by
    intro r hr z
    exact Subtype.ext ((eq r m z).trans (h r hr _))) (Cx.single.mk i x)
  have H := on_eval (AbSh.single.isLE T i) (AbSh.single.isGE T i) hz (q.push d) y
  rw [hy] at H
  have H' := congrArg (v (q.push d)) H
  rw [eq, eq, map_zero] at H'
  rw [tdif_add]
  exact H'

theorem exceptional (d : D ⟶ X) [IsClosedImmersion d] (q : D.GeomPt)
    (hq : IsStrictCenter q.center)
    {A : CxSh.{_,u} (EtSite X)} {f : A.Hom A} {k m n l : ℕ}
    (ha : A.IsGE 0) (h : Low f k n)
    (hg : Killed (f.rg.H k) l)
    (hoff : ∀ p : X.GeomPt, p.center ∉ Set.range d → Killed ((f.app p).H k) m) :
    Killed ((f.app (q.push d)).H k) (m + (k*n + l)) :=
  skyscraper d q hq (f.H k) k hoff (edge_global ha h hg)

end Edge

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
