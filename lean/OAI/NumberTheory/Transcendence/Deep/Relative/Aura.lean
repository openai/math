module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.BTGauss
public import OAI.NumberTheory.Transcendence.Deep.Relative.Patch
public import OAI.NumberTheory.Transcendence.Deep.Lisse.BaseTransport
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Norm

/-!
# Specialization and luminous values

We work on a stage at a prime p. We evaluate periods on "planets": geometric
points with valuation, arithmetic path and root sequence. Over a patch around
a planet, we consider other planets specializing the first; in particular their
paths are required to be compatible for transport of étale classes, a condition
also satisfied in obvious situations like field extension.

This file defines `Luminous`: a regularity condition on integral PD-period-valued
functions on planets (or appropriate subsets such as the two discs for the stage).
It means values are represented locally on patches, even for specialization. We also
show that the coordinate variables (and the Tate period obtained from the path) are
luminous.

Luminous integral values (`Glow`) give, via inverting p, a ℚp-algebra `Aura`
of functions evaluated in BT. They satisfy bounds and Lipschitz estimates
with respect to root choices, and their restrictions along families of probes
belong to the disc algebras used for vertical estimates.

On the belt, i.e. where X is a unit, the lifted coordinate lands in the ordinary
locus: invertibility after specialization is easy from the shape of the divisor,
and to spread inversion back to the belt we use luminous spreading of inverse.
Thus we can evaluate any regular function on the ordinary locus as an Aura.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PX Filter Arith.Local

/-- Valued point with auxiliary data. -/
structure Planet (S : Stage) (K : TraceKit S.base.line S.a) (p : ℕ) [Fact p.Prime] where
  pt : TracePt S.base.line
  v : RZ pt.Ω
  g : K.Arrow pt
  xs : RootsOf p pt.x

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
    {K : TraceKit S.base.line S.a} {p : ℕ} [Fact p.Prime] (T : BaseTransport S I K)
variable (P : Planet S K p)

namespace Planet
abbrev field := P.pt.Ω
abbrev x := P.pt.x
abbrev V := P.v.ring
abbrev incl : P.V →+* P.field := P.V.subtype
lemma onPt : S.On P.x := P.pt.ok.isUnit
lemma x_ne : P.x ≠ 0 := P.onPt.isUnit.ne_zero
end Planet

/-- The point, ordinary, and the nth root, spread to the patch. -/
structure OpenAt (H : Atlas P.v) (U : Patch P.v) (n : ℕ) : Prop where
  mem : P.x ∈ H.A U
  onPt : S.On (⟨P.x, mem⟩ : H.A U)
  root : P.xs.z n ∈ H.A U

open Polynomial in
lemma eventually_openAt (H : Atlas P.v) (n : ℕ) : ∀ᶠ U in atTop, OpenAt P H U n := by
  filter_upwards [H.eventually_A P.x, H.eventually_A (P.xs.z n),
    H.eventually_A (aeval P.x S.C.d)⁻¹] with U hx hn hd
  refine ⟨hx, IsUnit.of_mul_eq_one (⟨_, hd⟩ : H.A U) ?_, hn⟩
  apply H.injective_final
  rw [map_mul, hom_eval₂, map_one]
  exact mul_inv_cancel₀ P.onPt.ne_zero

variable {P} {Q : Planet S K p} {H : Atlas P.v} {U U' : Patch P.v} {n : ℕ}
namespace OpenAt
variable (e : OpenAt P H U n)

abbrev x : H.A U := ⟨_, e.mem⟩
abbrev xn : H.A U := ⟨_, e.root⟩

lemma final_x : H.final U e.x = P.x := rfl
lemma final_xn : H.final U e.xn = P.xs.z n := rfl

lemma pow_xn : e.xn ^ (p ^ n) = e.x := Subtype.ext (P.xs.z_pow n)

include e
lemma step (h : U ≤ U') : OpenAt P H U' n :=
  ⟨H.mono h e.mem, e.onPt.map (H.step h), H.mono h e.root⟩

lemma step_x (h : U ≤ U') : H.step h e.x = (e.step h).x := rfl

end OpenAt

/-- Conditions on a map specializing one planet to another over a patch. -/
structure Ray (e : OpenAt P H U n) (Q : Planet S K p) where
  left : H.A U →+* Q.field
  right : U.R →+* Q.V
  sq : Q.incl.comp right = left.comp (H.map U)
  map_x : left e.x = Q.x
  map_xn : left e.xn = Q.xs.z n
  unity : ∀ (m : ℕ) [NeZero m] (b : H.A U), b ^ m = 1 → ∀ (ζ : qbar),
    K.inc P.g ζ = H.final U b → K.inc Q.g ζ = left b
  tors (β : (S.atPt P.x).ETZ p S.r) (a : (S.atPt e.x).Het (ZMod (p^n)) S.r) :
    (S.change (H.final U) e.final_x).pullHet _ _ a = β n →
    ∃ γ : (S.atPt Q.x).ETZ p S.r, T.coord p Q.g γ = T.coord p P.g β ∧
      (S.change left map_x).pullHet _ _ a = γ n

lemma exists_ray (e : OpenAt P H U n)
    {q : TracePt S.base.line} {w : RZ q.Ω} {xs : RootsOf p q.x}
    (f : H.A U →+* q.Ω) (k : U.R →+* w.ring) (sq : w.ring.subtype.comp k = f.comp (H.map U))
    (hx : f e.x = q.x) (hn : f e.xn = xs.z n) :
    ∃ (g : K.Arrow q) (r : Ray T e ⟨q, w, g, xs⟩), r.right = k := by
  obtain ⟨g, hg, h⟩ := T.connect (z := q) e.x e.onPt (H.final U) f e.final_x hx P.g
  exact ⟨g, ⟨f, k, sq, hx, hn, hg, h p n⟩, rfl⟩

section change
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
  {x : A} {y : B} {z : C}

abbrev pull (S : Stage) (f : A →+* B) (h : f x = y) {R : Type} [Ring R] :=
  (S.change f h).pullHet R S.r

lemma pull_pull {f : A →+* B} {g : B →+* C} (hf : f x = y) (hg : g y = z)
    {R : Type} [Ring R] (a : (S.atPt x).Het R S.r) :
    pull S g hg (pull S f hf a) = pull S (g.comp f) (by rw [RingHom.comp_apply, hf, hg]) a := by
  unfold pull
  rw [← S.change_change f hf g hg, Cell.Along.pullHet_comp']; rfl

end change

namespace Ray

variable {T} {e : OpenAt P H U n}

lemma sq_apply (r : Ray T e Q) (x) : (r.right x : Q.field) = r.left (H.map U x) :=
  DFunLike.congr_fun r.sq x

/-- A ray remains a ray after expanding the patch. -/
def restrict (e : OpenAt P H U n) (h : U ≤ U') (r : Ray T (e.step h) Q) :
    Ray T e Q where
  left := r.left.comp (H.step h)
  right := r.right.comp (Patch.step h)
  sq := by rw [← RingHom.comp_assoc, r.sq]; rfl
  map_x := r.map_x
  map_xn := r.map_xn
  unity m _ b hb := r.unity m (H.step h b) (by rw [← map_pow, hb, map_one])
  tors β a ha := by
    have haux :
        pull S (H.final U') (e.step h).final_x (pull S _ (e.step_x h) a) = β n :=
      (pull_pull (e.step_x h) (e.step h).final_x a).trans ha
    obtain ⟨γ, hg, hγ⟩ := r.tors β _ haux
    exact ⟨γ, hg, (pull_pull (e.step_x h) r.map_x a).symm.trans hγ⟩

variable (T)

/-- Obvious ray over a geometric extension (which needn't preserve
the valuation as long as the patch values go into the target valuation ring). -/
def geometric (e : OpenAt P H U n)
    (i : P.pt.Hom Q.pt) (hg : K.changePt i P.g = Q.g)
    (hn : i (P.xs.z n) = Q.xs.z n)
    (k : U.R →+* Q.V) (hk : ∀ x, (k x : Q.field) = i x) :
    Ray T e Q where
  left := i.f.comp (H.final U)
  right := k
  sq := RingHom.ext hk
  map_x := i.map_x
  map_xn := hn
  unity _ _ _ _ ζ h := by rw [← hg, K.inc_change, h]; rfl
  tors β a ha := by
    refine ⟨(S.change i.f i.map_x).pullETZ p S.r β, ?_, ?_⟩
    · rw [← hg, T.coord_change]
    · refine (pull_pull e.final_x i.map_x a).symm.trans ?_
      exact congrArg (pull S i.f i.map_x) ha

def final (e : OpenAt P H U n) : Ray T e P :=
  geometric T e (Q := P) (.id _) (K.change_id _) rfl U.final (fun _ => rfl)

end Ray

/-! ### Luminous values -/

abbrev Integ (D : Set (Planet S K p)) (l : ℕ) := ∀ P : D, PD p P.val.V l ⊤

variable {D D' : Set (Planet S K p)} {l : ℕ}

/-- Representation of values on a patch. -/
def Shows (e : OpenAt P H U n) (s : Integ D l) (a : PD p U.R l n) : Prop :=
  ∀ ⦃Q⦄ (hQ : Q ∈ D) (r : Ray T e Q), PD.map p l n r.right a = PD.proj n (s ⟨Q, hQ⟩)

/-- Integral values are luminous if, around each planet in the domain,
they admit local representation at every precision. -/
def Luminous (s : Integ D l) : Prop :=
  ∀ ⦃P⦄, P ∈ D → ∀ (H : Atlas P.v) (n : ℕ),
    ∃ U, ∃ e : OpenAt P H U n, ∃ a, Shows T e s a

variable {T} {s t : Integ D l}

namespace Shows

variable {e : OpenAt P H U n} {a : PD p U.R l n}

lemma final (ha : Shows T e s a) (hP : P ∈ D) :
    PD.map p l n U.final a = PD.proj n (s ⟨P, hP⟩) :=
  ha hP (.final ..)

lemma step (ha : Shows T e s a) (h : U ≤ U') :
    Shows T (e.step h) s (PD.map p l n (Patch.step h) a) := by
  intro Q hQ r
  rw [← PD.map_comp]
  exact ha hQ (.restrict e h r)

lemma of_mul (ha : Shows T e s a)
    {b : PD p U.R l n} (he : a*b = 1) (ht : s*t = 1) : Shows T e t b := by
  intro Q hQ r
  have hb := congrArg (PD.map p l n r.right) he
  have hs := congrArg (PD.proj n) (congrFun ht ⟨Q, hQ⟩)
  rw [map_one, map_mul, ha hQ] at hb
  rw [Pi.mul_apply, map_mul, Pi.one_apply, map_one] at hs
  exact left_inv_eq_right_inv ((mul_comm ..).trans hb) hs

end Shows

namespace Luminous

lemma mono (hs : Luminous T s) (h : D' ⊆ D) :
    Luminous T (fun x : D' => s ⟨_, h x.property⟩) := by
  intro P hP H n
  obtain ⟨U, e, a, ha⟩ := hs (h hP) H n
  exact ⟨U, e, a, fun _ hQ => ha (h hQ)⟩

lemma eventually_shows (hs : Luminous T s) (hP : P ∈ D) (H : Atlas P.v) (n : ℕ) :
    ∀ᶠ U in atTop, ∃ e : OpenAt P H U n, ∃ a, Shows T e s a := by
  obtain ⟨U, e, a, ha⟩ := hs hP H n
  exact (eventually_ge_atTop U).mono fun _ h => ⟨e.step h, _, ha.step h⟩

lemma zp (c : ℤ_[p]) : Luminous T (algebraMap ℤ_[p] (Integ D l) c) := by
  intro P _ H n
  obtain ⟨U, e⟩ := (eventually_openAt P H n).exists
  refine ⟨U, e, algebraMap ℤ_[p] _ c, fun _ _ r => ?_⟩
  exact (PD.whole ..).zp_ext ((PD.map p l n r.right).comp (algebraMap _ _))
    ((PD.proj n).comp (algebraMap _ _)) c

lemma add (hs : Luminous T s) (ht : Luminous T t) : Luminous T (s+t) := by
  intro P hP H n
  obtain ⟨U, ⟨e, a, ha⟩, _, b, hb⟩ :=
    ((hs.eventually_shows hP H n).and (ht.eventually_shows hP H n)).exists
  exact ⟨U, e, a+b, fun _ hQ _ => by rw [map_add, ha hQ, hb hQ, Pi.add_apply, map_add]⟩

lemma mul (hs : Luminous T s) (ht : Luminous T t) : Luminous T (s*t) := by
  intro P hP H n
  obtain ⟨U, ⟨e, a, ha⟩, _, b, hb⟩ :=
    ((hs.eventually_shows hP H n).and (ht.eventually_shows hP H n)).exists
  exact ⟨U, e, a*b, fun _ hQ _ => by rw [map_mul, ha hQ, hb hQ, Pi.mul_apply, map_mul]⟩

lemma of_mul (hs : Luminous T s) (ht : s*t = 1) : Luminous T t := by
  intro P hP H n
  obtain ⟨U, ⟨e, a, ha⟩, b, hb⟩ :=
    ((hs.eventually_shows hP H n).and (Patch.extend_period (PD.proj n (t ⟨P, hP⟩)))).exists
  have he : PD.map p l n U.final (a*b) = PD.map p l n U.final 1 := by
    rw [map_mul, ha.final hP, hb, ← map_mul, ← Pi.mul_apply, ht, Pi.one_apply, map_one, map_one]
  obtain ⟨V, h, hv⟩ := ((eventually_ge_atTop U).and (Patch.shrink_eq he)).exists
  exact ⟨V, e.step h, PD.map _ _ _ (Patch.step h) b,
    (ha.step h).of_mul (by rw [← map_mul, hv h, map_one]) ht⟩

/-- Naturality at precision n (so we also get root sequence Lipschitz estimates). -/
lemma proj_map (hs : Luminous T s) (hP : P ∈ D) (hQ : Q ∈ D)
    (i : P.pt.Hom Q.pt) (hg : K.changePt i P.g = Q.g)
    (hn : i (P.xs.z n) = Q.xs.z n)
    (k : P.V →+* Q.V) (hk : ∀ x, (k x : Q.field) = i x) :
    PD.proj n (PD.map p l ⊤ k (s ⟨P, hP⟩)) = PD.proj n (s ⟨Q, hQ⟩) := by
  obtain ⟨U, e, a, ha⟩ := hs hP (.wide _) n
  refine (PD.lower_map ..).trans ?_
  change PD.map _ _ _ _ (PD.proj n _) = _
  rw [← ha.final hP, ← PD.map_comp]
  exact ha hQ (.geometric T e i hg hn (k.comp U.final) (fun x => hk (U.final x)))

lemma map (hs : Luminous T s) (hP : P ∈ D) (hQ : Q ∈ D)
    (i : P.pt.Hom Q.pt) (hg : K.changePt i P.g = Q.g)
    (hn : ∀ n, i (P.xs.z n) = Q.xs.z n)
    (k : P.V →+* Q.V) (hk : ∀ x, (k x : Q.field) = i x) :
    PD.map p l ⊤ k (s ⟨P, hP⟩) = s ⟨Q, hQ⟩ :=
  PD.proj_ext fun n => hs.proj_map hP hQ i hg (hn n) k hk

end Luminous

abbrev Planet.cyclo (P : Planet S K p) (η : Cyclo p qbar) :=
  (η.map (K.inc P.g)).valuationRestriction P.V

lemma Ray.map_cyclo {e : OpenAt P H U n} (r : Ray T e Q) (η : Cyclo p qbar) :
    (RZ.restrictCyclo (η.map (K.inc P.g)) U.zone).map r.right = Q.cyclo η := by
  let E := RZ.restrictCyclo (η.map (K.inc P.g)) U.zone
  apply Cyclo.ext
  intro m
  apply Subtype.ext
  change (r.right (E.z m) : _) = K.inc Q.g (η.z m)
  rw [r.sq_apply]
  refine (r.unity (p^m) _ ?_ _ rfl).symm
  rw [← map_pow, show E.z m ^ (p^m) = 1 from (E.seq.z_pow m).trans E.start, map_one]

lemma luminous_t (η : Cyclo p qbar) :
    Luminous T (fun P : D => PD.t l ⊤ (P.val.cyclo η)) := by
  intro P _ H n
  obtain ⟨U, e⟩ := (eventually_openAt P H n).exists
  refine ⟨U, e, PD.t l n (RZ.restrictCyclo (η.map (K.inc P.g)) _), fun Q _ r => ?_⟩
  beta_reduce
  rw [PD.map_t, r.map_cyclo η, PD.proj, PD.lower_t]

/-! ### Disc coordinates

Here "disc" refers to planets whose valuation ring contains one of the coordinates:
X (left), or its inverse (right). We call the intersection the belt.
-/

variable {d : Side}

def chart (S : Stage) : Side → S.Chart
  | .left => S.C.aff
  | .right => S.C.inv

def chartOrd (S : Stage) : (d : Side) → S.Lift (chart S d)
  | .left => S.first
  | .right => S.second

section coordinates
variable {A B : Type*} [CommRing A] [CommRing B]

def Locates : Side → A → A → Prop
  | .left, x, z => x = z
  | .right, x, z => x*z = 1

namespace Locates
variable {x z : A}

lemma map (h : Locates d x z) (f : A →+* B) : Locates d (f x) (f z) := by
  cases d
  · exact congrArg f h
  · exact (map_mul f x z).symm.trans ((congrArg f h).trans (map_one f))

lemma reflects (f : A →+* B) (hf : Function.Injective f) (h : Locates d (f x) (f z)) :
    Locates d x z := by
  cases d
  · exact hf h
  · exact hf ((map_mul f x z).trans (h.trans (map_one f).symm))

lemma unique (h : Locates d x z) {u : A} (h' : Locates d x u) : z = u := by
  cases d
  · exact Eq.trans (Eq.symm h) h'
  · exact left_inv_eq_right_inv ((mul_comm ..).trans h) h'

end Locates

end coordinates

open Polynomial in
lemma locates_ord (S : Stage) (d : Side) :
    Locates d S.C.line.t ((chartOrd S d).map X) := by
  cases d
  · rfl
  · simp [Locates, chartOrd, Stage.second]

open Polynomial in
lemma Locates.atPt {A : Type} [CommRing A] [Algebra ℚ A] {x z : A}
    (h : Locates d x z) (hx : S.On x) : S.At (chart S d) x z := by
  have he := (locates_ord S d).map (S.ev x hx)
  rw [Stage.ev_t] at he
  rw [h.unique he]
  exact (chartOrd S d).locate x hx

namespace Planet
variable (P)

def z : Side → P.field
  | .left => P.x
  | .right => P.x⁻¹

lemma locates (d : Side) : Locates d P.x (P.z d) := by
  cases d
  · rfl
  · exact mul_inv_cancel₀ P.x_ne

def roots : (d : Side) → RootsOf p (P.z d)
  | .left => P.xs
  | .right => P.xs.inv

lemma locates_root (d : Side) (n : ℕ) : Locates d (P.xs.z n) ((P.roots d).z n) := by
  cases d
  · rfl
  · exact mul_inv_cancel₀ ((P.xs.seq.z_ne _).mpr (by rw [P.xs.init]; exact P.x_ne))

end Planet

def cap (d : Side) : Set (Planet S K p) := {P | P.z d ∈ P.V}
def belt : Set (Planet S K p) := cap .left ∩ cap .right

lemma belt_sub (d : Side) : (belt : Set (Planet S K p)) ⊆ cap d := by
  cases d
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right

namespace Planet

abbrev zs (P : Planet S K p) (h : P ∈ cap d) := (P.roots d).restrict P.V h

@[simp] lemma zs_val (h : P ∈ cap d) (i) : ((P.zs h).z i : P.field) = (P.roots d).z i := rfl
lemma zs_zero (h : P ∈ cap d) : P.incl ((P.zs h).z 0) = P.z d := (P.roots d).init
lemma locates_zs (h : P ∈ cap d) : Locates d P.x (P.incl ((P.zs h).z 0)) :=
  (P.zs_zero h).symm ▸ P.locates d

def patchZ (P : Planet S K p) {U : Patch P.v} (h : P.z d ∈ U.R) : RootSeq p U.R :=
  RZ.restrictRoots (P.roots d).seq (by rw [(P.roots d).init]; exact h)

lemma patchZ_val (h : P.z d ∈ U.R) (i) :
    ((P.patchZ h).z i : P.field) = (P.roots d).z i := rfl

lemma patchZ_final (h : P.z d ∈ U.R) (hP : P ∈ cap d) :
    (P.patchZ h).map U.final = P.zs hP := rfl

lemma patchZ_step (h : P.z d ∈ U.R) (hu : U ≤ U') :
    (P.patchZ h).map (Patch.step hu) = P.patchZ (Patch.mono hu h) := rfl

end Planet

lemma OpenAt.locates (e : OpenAt P H U n) (h : P.z d ∈ U.R) :
    Locates d e.x (H.map U ((P.patchZ h).z 0)) :=
  Locates.reflects _ H.injective_final (P.locates_zs (d := d) (Patch.of_mem h))

lemma Ray.map_patchZ {e : OpenAt P H U n} (r : Ray T e Q)
    (h : P.z d ∈ U.R) (hQ : Q ∈ cap d) :
    r.right ((P.patchZ h).z n) = (Q.zs hQ).z n := by
  have l : Locates d e.xn (H.map U ((P.patchZ h).z n)) :=
    Locates.reflects _ H.injective_final (P.locates_root d n)
  apply Subtype.ext
  rw [r.sq_apply]
  apply (l.map r.left).unique
  rw [r.map_xn]
  exact Q.locates_root d n

lemma luminous_coord (d : Side) :
    Luminous T (fun P : cap (S := S) (p := p) (K := K) d =>
      (P.val.zs P.property).teich l ⊤) := by
  intro P hP H n
  obtain ⟨U, e, h⟩ := ((eventually_openAt P H n).and
    (Patch.eventually_R (show P.z d ∈ P.V from hP))).exists
  refine ⟨U, e, (P.patchZ h).teich l n, fun Q hQ r => ?_⟩
  beta_reduce
  rw [RootSeq.map_teich, RootSeq.proj_teich]
  exact RootSeq.teich_eq_of_eq (r.map_patchZ h hQ)

/-! ### The Gauss point and the generic point -/

abbrev gauss (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    Planet S K p :=
  ⟨_, ⟨integers _⟩, g, xs⟩

lemma gauss_belt (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    gauss (S := S) g xs ∈ belt :=
  ⟨Xc_mem p, Xc_inv_mem p⟩

abbrev genPt (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) (v : RZ PX.D) :
    Planet S K p :=
  ⟨_, v, h, xs⟩

lemma gen_cap {h : K.Arrow (.generic _)} {xs : RootsOf p Xd} {v : RZ PX.D}
    (hv : v ∈ d.disc) : genPt (S := S) h xs v ∈ cap d := by cases d <;> exact hv

lemma gen_belt {h : K.Arrow (.generic _)} {xs : RootsOf p Xd} (σ : Probe p) :
    genPt (S := S) h xs σ.point ∈ belt :=
  ⟨gen_cap (Side.left.probe_mem _), gen_cap (Side.right.probe_mem _)⟩

namespace Luminous
variable (hD : belt ⊆ D)
include hD

lemma gauss_proj (hs : Luminous T s) (g : K.Arrow (.gauss _ p)) {xs ys : XRoot p}
    (h : xs.z n = ys.z n) :
    PD.proj n (s ⟨_, hD (gauss_belt g xs)⟩) =
      PD.proj n (s ⟨_, hD (gauss_belt g ys)⟩) := by
  rw [← PD.map_id (s ⟨_, hD (gauss_belt g xs)⟩)]
  exact hs.proj_map (hD (gauss_belt g xs)) (hD (gauss_belt g ys))
    (.id _) (K.change_id _) h _ (fun _ => rfl)

lemma probe (hs : Luminous T s) (h : K.Arrow (.generic _))
    (xs : RootsOf p Xd) (σ : Probe p) :
    PD.map p l ⊤ σ.int (s ⟨genPt h xs σ.point, hD (gen_belt σ)⟩) =
      s ⟨_, hD (gauss_belt (K.changePt (TracePt.probe _ σ) h) (σ.roots xs))⟩ :=
  hs.map (hD (gen_belt (h := h) (xs := xs) σ))
    (hD (gauss_belt (K.changePt (TracePt.probe _ σ) h) (σ.roots xs)))
    (TracePt.probe _ σ) rfl (fun _ => rfl) _ (fun _ => rfl)

omit hD

open Topology in
lemma adic {s : Integ (cap (K := K) (p := p) (S := S) d) l}
    (hs : Luminous T s) (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) :
    RZ.PDAdic (fun v : d.disc => s ⟨genPt h xs v, gen_cap v.property⟩) := by
  intro n v
  obtain ⟨U, ⟨e, a, ha⟩, hu⟩ := ((hs.eventually_shows
    (gen_cap (h := h) (xs := xs) v.property) (.wide _) n).and
    (Patch.eventually_s ((d.mem_disc).mp v.property))).exists
  refine ⟨U.zone, fun _ hw => hw hu, nhdsWithin_le_nhds U.nhds, a, fun w hw => ?_⟩
  exact (ha (gen_cap (h := h) (xs := xs) w.property)
    (.geometric T e (.id _) (K.change_id _) rfl (RZ.regularStalk hw) (fun _ => rfl))).symm

end Luminous

end OAI.NumberTheory.Transcendence.Deep.Rel

/-! ## Algebras of luminous values -/

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PX Arith.Local

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
    {K : TraceKit S.base.line S.a} {p : ℕ} [Fact p.Prime] (T : BaseTransport S I K)
variable {D D' : Set (Planet S K p)} {l : ℕ}

def glow (D : Set (Planet S K p)) (l : ℕ) : Subalgebra ℤ_[p] (Integ D l) where
  carrier := {s | Luminous T s}
  algebraMap_mem' := Luminous.zp
  add_mem' := Luminous.add
  mul_mem' := Luminous.mul

def Glow (D : Set (Planet S K p)) (l : ℕ) := ↥(glow T D l)

instance : CommRing (Glow T D l) := inferInstanceAs (CommRing (glow T D l))
instance : Algebra ℤ_[p] (Glow T D l) := inferInstanceAs (Algebra ℤ_[p] (glow T D l))
abbrev Aura (D : Set (Planet S K p)) (l : ℕ) := Invert p (Glow T D l)

variable {T} {P Q : Planet S K p}

namespace Glow

lemma luminous (s : Glow T D l) : Luminous T s.val := s.property

def ev (hP : P ∈ D) : Glow T D l →ₐ[ℤ_[p]] PD p P.V l ⊤ :=
  (Pi.evalAlgHom ℤ_[p] (fun P : D => PD p P.val.V l ⊤) ⟨P, hP⟩).comp (glow T D l).val

lemma ext {s t : Glow T D l} (h : ∀ P (hP : P ∈ D), ev hP s = ev hP t) : s = t :=
  Subtype.ext (funext fun P => h P.val P.property)

lemma isUnit (s : Glow T D l) (h : ∀ P (hP : P ∈ D), IsUnit (ev hP s)) :
    IsUnit s := by
  let t : Integ D l := fun P => ↑((h _ P.property).unit⁻¹)
  have ht : s.val * t = 1 := funext fun P => (h _ P.property).unit.mul_inv
  exact IsUnit.of_mul_eq_one ⟨t, (luminous s).of_mul ht⟩ (Subtype.ext ht)

lemma unit (s : Glow T D l) (h : (p : Glow T D l) ∣ s - 1) : IsUnit s := by
  refine isUnit s (fun _ hP => (PD.whole ..).unit ?_)
  simpa using map_dvd (ev hP) h

def res (h : D' ⊆ D) : Glow T D l →ₐ[ℤ_[p]] Glow T D' l :=
  (AlgHom.pi (fun P : D' => ev (h P.property))).codRestrict _ (fun s => (luminous s).mono h)

variable (T p l)

def coord (d : Side) : Glow T (cap (p := p) d) l :=
  ⟨_, luminous_coord d⟩

def tate (η : Cyclo p qbar) : Glow T D l :=
  ⟨_, luminous_t η⟩

end Glow

namespace Aura

def of : Glow T D l →ₐ[ℤ_[p]] Aura T D l where
  __ := Invert.of p _
  commutes' := Invert.of_zp

def res (h : D' ⊆ D) : Aura T D l →ₐ[ℚ_[p]] Aura T D' l :=
  Invert.mapAlg (Glow.res h)

lemma res_of (h : D' ⊆ D) (s : Glow T D l) :
    res h (of s) = of (Glow.res h s) := by
  unfold res
  rw [Invert.mapAlg_apply]
  exact Invert.map_of p (Glow.res h).toRingHom s

lemma hom_ext {A : Type*} [CommRing A] [Algebra ℚ_[p] A]
    {i j : Aura T D l →ₐ[ℚ_[p]] A}
    (h : ∀ s, i (of s) = j (of s)) (x : Aura T D l) :
    i x = j x :=
  Invert.ext (f := i.toRingHom) (g := j.toRingHom) h x

lemma clear (x : Aura T D l) :
    ∃ (n : ℕ) (s : Glow T D l), (p : Aura T D l)^n * x = of s :=
  Invert.clear x

private def extend {R A : Type*} [CommRing R] [CommRing A] [Algebra ℤ_[p] R]
    [Algebra ℤ_[p] A] [Algebra ℚ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    (f : R →ₐ[ℤ_[p]] A) : Invert p R →ₐ[ℚ_[p]] A where
  __ := Invert.lift f.toRingHom (PA.qp_unit ..)
  commutes' := Invert.qp_ext _ (fun a =>
    (Invert.lift_of ..).trans ((f.commutes a).trans (IsScalarTower.algebraMap_apply ..)))

@[no_expose] def ev (hP : P ∈ D) : Aura T D l →ₐ[ℚ_[p]] BT p P.V l :=
  extend (BT.inc.comp (Glow.ev hP))

lemma ev_of (hP : P ∈ D) (s : Glow T D l) :
    ev hP (of s) = BT.inc (Glow.ev hP s) :=
  Invert.lift_of (BT.inc.comp (Glow.ev hP)).toRingHom _ s

lemma ev_res (h : D' ⊆ D) (hP : P ∈ D') (x : Aura T D l) :
    ev hP (res h x) = ev (h hP) x := by
  refine hom_ext (i := (ev hP).comp (res h)) ?_ x
  intro s
  rw [AlgHom.comp_apply, res_of, ev_of, ev_of]; rfl

lemma ext {x y : Aura T D l}
    (h : ∀ P (hP : P ∈ D), ev hP x = ev hP y) : x = y := by
  obtain ⟨n, s, hs⟩ := clear (x-y)
  have hz : s = 0 := by
    refine Glow.ext (fun _ hP => BT.inj ?_)
    rw [← ev_of, ← hs, map_mul, map_sub, h, sub_self, mul_zero, map_zero, map_zero]
  rw [hz, map_zero, mul_sub, sub_eq_zero] at hs
  exact ((Invert.unit ..).pow n).mul_right_inj.mp hs

lemma map_ev (hP : P ∈ D) (hQ : Q ∈ D)
    (i : P.pt.Hom Q.pt) (hg : K.changePt i P.g = Q.g)
    (hn : ∀ n, i (P.xs.z n) = Q.xs.z n)
    (k : P.V →+* Q.V) (hk : ∀ x, (k x : Q.field) = i x)
    (x : Aura T D l) :
    BT.map p l k (ev hP x) = ev hQ x := by
  refine hom_ext (i := (BT.map p l k).comp (ev hP)) ?_ x
  intro s
  rw [AlgHom.comp_apply, ev_of, ev_of, BT.map_inc]
  exact congrArg _ ((Glow.luminous s).map hP hQ i hg hn k hk)

end Aura

abbrev Belt (p : ℕ) [Fact p.Prime] (T : BaseTransport S I K) (l : ℕ) :=
  Aura T (belt (p := p)) l

namespace Aura

lemma ratio (x : Aura T D l) :
    ∃ (c : ℚ_[p]) (s : Glow T D l), x = c • of s := by
  obtain ⟨n, s, hs⟩ := clear x
  refine ⟨((p : ℚ_[p])^n)⁻¹, s, ?_⟩
  rw [← hs, ← map_natCast (algebraMap ℚ_[p] (Aura T D l)), ← map_pow,
    ← Algebra.smul_def, inv_smul_smul₀ (pow_ne_zero n (NeZero.ne _))]

lemma bound (x : Aura T D l) : ∃ c : ℝ, ∀ P (hP : P ∈ D), ‖ev hP x‖ ≤ c := by
  obtain ⟨c, s, rfl⟩ := ratio x
  refine ⟨‖c‖, fun _ hP => ?_⟩
  rw [map_smul, ev_of, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (BT.norm_inc_le _)

/-- Value at Gauss. -/
def test (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    Belt p T l →ₐ[ℚ_[p]] BTGauss p l :=
  ev (gauss_belt g xs)

lemma test_of (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (s : Glow T (belt (p := p)) l) :
    test g xs (of s) = BT.inc (Glow.ev (gauss_belt g xs) s) :=
  ev_of _ s

lemma bound_test (x : Belt p T l) :
    ∃ c : ℝ, ∀ g xs, ‖test g xs x‖ ≤ c :=
  (bound x).imp (fun _ h _ _ => h _ _)

lemma lip (x : Belt p T l) :
    ∃ c : ℝ, ∀ g (xs ys : XRoot p) n, xs.z n = ys.z n →
      ‖test g xs x - test g ys x‖ ≤ c / p ^ n := by
  obtain ⟨c, s, rfl⟩ := ratio x
  refine ⟨‖c‖, fun g xs ys n h => ?_⟩
  rw [map_smul, map_smul, test_of, test_of, ← smul_sub, norm_smul, ← map_sub, div_eq_mul_inv,
    ← inv_pow, ← Padic.norm_p]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [BT.norm_dvd, ← PD.proj_zero, map_sub, sub_eq_zero]
  exact (Glow.luminous s).gauss_proj (Set.Subset.refl _) g h

lemma gal (σ : PX.C p →ₐ[PX.K p] PX.C p) (hσ : Isometry σ)
    (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (x : Belt p T l) :
    BT.map p l (mapInt σ.toRingHom hσ) (test g xs x) =
      test (K.changePt (TracePt.gaussEnd _ σ) g)
        (xs.map σ.toRingHom (σ.commutes (PX.Xk p))) x :=
  map_ev (gauss_belt g xs)
    (gauss_belt (K.changePt (TracePt.gaussEnd _ σ) g)
      (xs.map σ.toRingHom (σ.commutes (PX.Xk p))))
    (TracePt.gaussEnd _ σ) rfl (fun _ => rfl) _ (coe_mapInt _ _) x

def probes (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) :
    Belt p T l →ₐ[ℚ_[p]] (Probe p → BTGauss p l) :=
  AlgHom.pi (fun σ => test (K.changePt (TracePt.probe _ σ) h) (σ.roots xs))

lemma probes_apply (h : K.Arrow (.generic _)) (xs : RootsOf p Xd)
    (x : Belt p T l) (σ : Probe p) :
    probes h xs x σ = test (K.changePt (TracePt.probe _ σ) h) (σ.roots xs) x := rfl

abbrev restrict (d : Side) : Aura T (cap (p := p) d) l →ₐ[ℚ_[p]] Belt p T l :=
  res (belt_sub d)

/-- Probe functions of values defined on all of one disc have no poles there. -/
lemma probes_mem {d : Side} (x : Aura T (cap (p := p) d) l)
    (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) :
    probes h xs (restrict d x) ∈ d.functions p l := by
  obtain ⟨n, s, hs⟩ := clear x
  apply Side.mem_extend ((Glow.luminous s).adic h xs) n
  intro σ
  rw [probes_apply, test, ev_res]
  have e := congrArg (ev (belt_sub d (gauss_belt
    (K.changePt (TracePt.probe _ σ) h) (σ.roots xs)))) hs
  rw [map_mul, map_pow, map_natCast, ev_of] at e
  refine e.trans ((BT.map_inc ..).trans ?_).symm
  exact congrArg BT.inc ((Glow.luminous s).probe (belt_sub d) h xs σ)

/-! ### Coordinates -/

variable (T p l)

def coord (d : Side) : Aura T (cap (p := p) d) l :=
  of (Glow.coord p T l d)

def z (d : Side) : Belt p T l :=
  restrict d (coord p T l d)

def tate (η : Cyclo p qbar) : Aura T D l :=
  of (Glow.tate p T l η)

variable {p}

lemma ev_tate (hP : P ∈ D) (η : Cyclo p qbar) :
    ev hP (tate p T l η) = (η.map (K.inc P.g)).t P.V l :=
  (ev_of ..).trans (BT.inc_t ..)

lemma test_tate (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (η : Cyclo p qbar) :
    test g xs (tate p T l η) = (η.map (K.inc g)).t (integers (PX.C p)) l :=
  ev_tate _ _ (gauss_belt g xs) _

lemma ev_coord {d : Side} (hP : P ∈ cap d) :
    ev hP (coord p T l d) = (P.roots d).teich P.V hP l :=
  ev_of ..

lemma ev_z (hP : P ∈ belt) (d : Side) :
    ev hP (z p T l d) = (P.roots d).teich P.V (belt_sub d hP) l :=
  (ev_res ..).trans (ev_coord T l (belt_sub d hP))

lemma test_left (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    test g xs (z p T l .left) = xs.valueBT l :=
  ev_z T l (gauss_belt g xs) _

lemma test_right (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    test g xs (z p T l .right) = xs.invBT l :=
  ev_z T l (gauss_belt g xs) _

variable (p)

lemma z_mul : z p T l .left * z p T l .right = 1 := by
  refine ext (fun P hP => ?_)
  rw [map_mul, ev_z, ev_z, map_one]
  exact P.xs.teich_inv hP.1 hP.2 P.x_ne

lemma locates (d : Side) : Locates d (z p T l .left) (z p T l d) := by
  cases d
  · rfl
  · exact z_mul ..

lemma z_eq_of (d : Side) :
    z p T l d = of (Glow.res (belt_sub d) (Glow.coord p T l d)) :=
  res_of ..

open Polynomial

end Aura

open Polynomial

/-- Transport across any ring hom when the ground scalars are unique. -/
lemma mapEval {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)]
    {M : Type*} [FunLike M A B] [RingHomClass M A B] (f : M) (x : A) (q : R[X]) :
    f (aeval x q) = aeval (f x) q := by
  have h :=
    map_aeval_eq_aeval_map (ψ := (f : A →+* B)) (φ := RingHom.id _) (Subsingleton.elim ..) q x
  rw [Polynomial.map_id] at h
  exact h

lemma ring_poly_ext {R B : Type*} [CommRing R] [CommRing B] [Subsingleton (R →+* B)]
    {f g : R[X] →+* B} (h : f X = g X) : f = g :=
  ringHom_ext (DFunLike.congr_fun (Subsingleton.elim (f.comp Polynomial.C)
    (g.comp Polynomial.C))) h

namespace Aura

lemma unit_Q {q : ℤ[X]} (hq : q.coeff 0 = 1) (x : Glow T D l) :
    IsUnit (aeval (p * of x) q) := by
  rw [← map_natCast of, ← map_mul, ← mapEval]
  apply IsUnit.map _ (Glow.unit _ ?_)
  have h := map_dvd (aeval (p*x)) (show X ∣ q - 1 by rw [X_dvd_iff]; simp [hq])
  rw [aeval_X, map_sub, map_one] at h
  exact dvd_of_mul_right_dvd h

variable (T l) (hf : S.Fortified ⟨p, Fact.out⟩)

include hf in
lemma ordinary : IsUnit (aeval (z p T l .left) S.C.d) := by
  obtain ⟨q, hq, he⟩ := hf.1
  rw [he, map_mul, aeval_X, aeval_comp, map_mul, aeval_X, aeval_C, map_natCast,
    aeval_map_algebraMap]
  apply (IsUnit.of_mul_eq_one _ (z_mul ..)).mul
  rw [z_eq_of]
  exact unit_Q hq _

/-- Lift the ordinary coordinate ring. -/
def ordinaryEval : S.R →+* Belt p T l :=
  (S.C.line.eval (algebraMap ℚ _) _ (ordinary T l hf)).toRingHom

lemma ordinaryEval_t : ordinaryEval T l hf S.C.line.t = z p T l .left :=
  S.C.line.eval_t ..

lemma ordinaryEval_coord (d : Side) :
    ordinaryEval T l hf ((chartOrd S d).map X) = z p T l d := by
  have e := (locates_ord S d).map (ordinaryEval T l hf)
  rw [ordinaryEval_t] at e
  exact e.unique (locates p T l d)

lemma ordinaryEval_poly (d : Side) (q : ℚ[X]) :
    ordinaryEval T l hf ((chartOrd S d).map q) = aeval (z p T l d) q := by
  rw [(chartOrd S d).map_eq]
  refine (mapEval _ _ _).trans ?_
  rw [ordinaryEval_coord]

end Aura

end OAI.NumberTheory.Transcendence.Deep.Rel
