module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Surface
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tabulate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Tow
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Grid transfer via common readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Probe

variable [Serre.Available.{0}]

structure Lit (S : Stock M) : Prop where
  basic : S.E.Basic
  rise : S.E.Rise
  ideal : S.Ideal
  verified : S.reader.Verified S.E
  detects : S.Detects

variable {σ : Type} [Finite σ] {d : σ → ℕ} {s : Lab.Stencil σ S.F}
  {o : Entry I Idle} {θ : σ → ℚ →+ Entry I Idle} {A : Atlas M d}

structure Ray (S : Stock M) {σ : Type} [Finite σ] {d : σ → ℕ}
    (s : Lab.Stencil σ S.F) (A : Atlas M d)
    (o : Entry I Idle) (θ : σ → ℚ →+ Entry I Idle) : Prop where
  lit : S.Lit
  prism : S.Prism s A o θ
  ready : A.Ready S.E o θ s
  dir (a) : 0 ≤ s.dir a
  uses {x y} (f : bundle d x ⟶ bundle d y) : (A.arrow f).Uses S.U S.w.region

lemma Lit.ray [GridLaw] (k : S.Lit) (p : S.Prism s A o θ)
    (h : ∀ a, 0 ≤ s.dir a) : S.Ray s A o θ :=
  ⟨k,p,p.licit.ready' k.basic p.stencil,h,
    p.licit.uses k.basic (fun _ => .of_forall fun _ => bot_le)⟩

namespace Ray
variable (h : S.Ray s A o θ)
include h

lemma ok (x) : S.OK (A.sheet o θ x) :=
  ⟨.ofParcel (S.E.ok_iff.mp (h.ready.ok x)),
    h.lit.ideal.mono h.prism.policy (h.ready.footprint x)⟩

lemma go {x y} (f : bundle d x ⟶ bundle d y) :
    S.book.Go false (A.sheet o θ x) (A.sheet o θ y) (A.arrow f) := by
  by_cases e : x ≤ y
  · let := Fintype.ofFinite σ
    have u : s.label x ≤ s.label y := by
      unfold Lab.Stencil.label Lab.Stencil.mat
      rw [Euler.columns_apply, Euler.columns_apply]
      exact add_le_add le_rfl (Finset.sum_le_sum fun a _ i =>
        mul_le_mul_of_nonneg_right (e a) (h.dir a i))
    rw [← h.ready.label, ← h.ready.label] at u
    refine Stock.go (fun i => ?_) (h.uses f)
    by_cases k : i ∈ S.F
    · exact u ⟨i,k⟩
    rw [(h.ok x).approaches.supports i k, (h.ok y).approaches.supports i k]
  · have z : f = 0 := by
      induction f using Line.induction with
      | zero => rfl
      | add _ _ a b => rw [a,b,add_zero]
      | smul _ _ a => rw [a,smul_zero]
      | edge m => exact (e m.le).elim
    rw [z,map_zero]
    exact .zero (.refl _)

@[implicit_reducible]
def packet (x : σ → ℚ) : S.Packet := ⟨A.sheet o θ x, h.ok x⟩

def send {x y} : (bundle d x ⟶ bundle d y) →ₗ[ℚ] (h.packet x ⟶ h.packet y) :=
  (S.book.arrow _ _).comp A.arrow

@[implicit_reducible]
def line : Line ℚ d ⥤ S.Packet where
  obj X := h.packet (Line.level X)
  map {X Y} f := h.send (x := Line.level X) (y := Line.level Y) f
  map_id X := S.book.arrow_congr _ _ (h.ready.id (Line.level X))
  map_comp {X Y Z} f g :=
    let x := Line.level X
    let y := Line.level Y
    let z := Line.level Z
    (S.book.arrow_congr _ _ (h.ready.seq (x := x) (y := y) (z := z) f g)).trans
      (S.book.arrow_comp (h.go f) (h.go g)).symm

instance lineAdd : h.line.Additive :=
  ⟨fun {X Y} f g => map_add (h.send (x := Line.level X) (y := Line.level Y)) f g⟩

lemma domain {x : Context M Idle} {X} (d : S.spot x (h.line.obj X)) :
    x.domain S.E S.E.head (h.ready.line.obj X) :=
  ⟨d.use,d.white⟩

lemma map_eq {x : Context M Idle} (k : x.OK S.s)
    {X Y} (f : X ⟶ Y) (i : S.spot x (h.line.obj X)) (j : S.spot x (h.line.obj Y)) :
    S.arrow x.sheet (h.line.map f) = S.reader.view S.E x (h.ready.line.map f) :=
  ((h.lit.detects.page x k).arrow i j (h.go (x := Line.level X) (y := Line.level Y) f)).trans
    (((h.lit.verified.proper k).arrow (h.domain i) (h.domain j)
      (h.ready.go (x := Line.level X) (y := Line.level Y) f)).symm)

open Cube cpx

lemma transfer [MoritaLaw] {n} (K : Vtx n ⥤ Line ℚ d)
    (z : S.E.program.test.null (tot (K ⋙ h.ready.line))) :
    S.test.null (tot (K ⋙ h.line)) := by
  obtain ⟨L,fin,w⟩ := Upper.witnessed (c := PIT.Course.full S.E) z
  have := fin.fintype
  obtain ⟨_,u,j⟩ := Upper.owns_family _ (fun p : L => Upper.own p.val)
  refine (h.lit.detects.floats _).mp ⟨_,u,fun x k d p => ?_⟩
  let b := Upper.audited_full h.lit.basic h.lit.rise h.lit.verified k.stamp
  let m : Upper.Moor S.E x.stamp := ⟨x,k.toOK,rfl⟩
  let q := b.page m
  rintro ⟨D,f⟩
  have i (v) : S.spot x (h.line.obj (K.obj v)) := D v
  have g : Cover (tot (K ⋙ h.ready.line)) q.dom := fun v => h.domain (i v)
  have e : p.reading.diagram (K ⋙ h.line) D = q.diagram (K ⋙ h.ready.line) g :=
    Functor.hext (fun _ => rfl) fun v w l =>
      heq_of_eq (h.map_eq k.toOK (K.map l) (i v) (i w))
  rw [Test.Reading.apply_tot, e, ← Test.Reading.apply_tot] at f
  exact w b m (fun p a => d.mono (j ⟨p,a⟩)) ⟨g,f⟩

variable [MoritaLaw]

@[implicit_reducible]
def pencil : S.test.Pencil d s where
  f := h.line
  add := h.lineAdd
  rank := h.ready.rank
  label := h.ready.label
  koszul x a _ ht := h.transfer _ (h.ready.koszul x a ht)

private lemma power {X Y} (f : X ⟶ Y) :
    h.pencil.f.map f = S.book.arrow (h.packet (Line.level X)) (h.packet (Line.level Y))
      (A.arrow (x := Line.level X) (y := Line.level Y) f) := rfl

omit h [Serre.Available.{0}] [MoritaLaw] in
private lemma sq {C : Type} [SmallCategory C] {x y z t : C}
    {a : x ⟶ y} {b : z ⟶ t} {p : x = z} {q : y = t}
    (e : HEq a b) : a ≫ eqToHom q = eqToHom p ≫ b := by
  subst p q; cases e; simp

lemma literal : S.Literal A o θ h.pencil := by
  refine ⟨h.ok,h.go,fun _ => rfl, fun f => ?_⟩
  exact sq (heq_of_eq (h.power f))

end Ray

lemma Lit.rich [GridLaw] [MoritaLaw] (k : S.Lit) (g : S.test.Good)
    {r} (a : S.Arsenal r) : S.test.Rich (S.F.light r) where
  toGood := g
  finite := k.basic.heading.finite
  pencil {σ} _ s p := by
    let := Fintype.ofFinite σ
    obtain ⟨_,b,_,_,_,w⟩ := a.grid s p
    have u : ∀ i, 0 ≤ s.dir i := fun i j => by
      exact_mod_cast (show (0 : ℝ) ≤ s.dir i j from (p i j).le)
    exact ⟨_, b, ⟨(k.ray w u).pencil⟩⟩

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Shared-stencil comparison and studio validity
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open DG PIT _root_.CategoryTheory Emission Supply Probe
open Stock

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

structure Show (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  old : P.bill.Stocked (P.F.light s)
  arsenal : (stock P π).Arsenal s
  det : (stock P π).Detects
  good : (stock P π).test.Good

namespace Show

variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop} (h : Show P s π)

include h

local notation "S" => stock P π
local notation "col" => roll P π

abbrev ctx (a : P.V) := P.bill.context (P.key a)
abbrev plate (a : P.V) (p : Sheet P.M.N Idle) := (ctx a).sheet * p

lemma lit : (S).Lit :=
  ⟨h.old.basic,h.old.rise,h.arsenal.toIdeal,h.old.verified,h.det⟩

lemma use (a : P.V) {A} (u : (S).Used A) : (ctx a).Use (S).s A := by
  refine ⟨?_,h.old.stamp.2 _ u.toAllowed u.spare⟩
  filter_upwards [h.old.roles,(h.old.parcel (P.key a)).usage.roles,u.roles] with i d v w
  exact Finset.disjoint_left.mpr fun t x y => Set.disjoint_left.mp d (v t x) (w t y)

lemma context (a : P.V) : (ctx a).OK (S).s := h.old.context _

lemma spot {a : P.V} {p} (x : (col).live a p) : (S).spot (ctx a) p :=
  ⟨h.use a (holds p).used,x⟩

lemma print (a) : (S).test.Print ((col).live a) ((col).obj a) ((col).map a) := by
  have p := h.det.page _ (h.context a)
  refine ⟨⟨fun _ x => p.id _ (h.spot x), fun _ _ _ f g x y z =>
    p.comp (h.spot x) (h.spot y) (h.spot z) f g,
    fun _ _ f g x y => p.add (h.spot x) (h.spot y) f g⟩, ?_⟩
  intro X n d
  obtain ⟨_,u,_,k⟩ := h.det.resolution X n
  have r := k _ (h.context a) (h.use a u) p
  by_contra m
  exact r ⟨fun i => h.spot (d i),m⟩

lemma tail (a) : (S).test.Tail ((col).live a) := by
  refine ⟨-Lab.qr (P.bill.label (P.key a)),fun p k => ?_⟩
  change P.F.White (P.bill.plate _ _).tag.width
  rw [P.bill.plate_width]
  have b := h.old.basic.heading
  apply b.live_of_pos ((h.old.parcel (P.key a)).approaches.supports.add
    (broad p).approaches.supports) (a := 0)
  rw [sub_neg_eq_add, add_comm] at k
  rw [← map_add] at k
  exact k

abbrev strip {a b : P.V} (e : P.Edge a b) (p : Sheet P.M.N Idle) :=
  P.bill.stampMX (i := P.key a) (j := P.key b) e.shoot.mx p

abbrev leftMX (a : P.V) {p q} (f : MX P.M p q) :=
  f.wl (ctx a).sheet.box

lemma comm {a b : P.V} (e : P.Edge a b) {p q f}
    (ax : (S).Fit (plate a p)) (ay : (S).Fit (plate a q))
    (bx : (S).Fit (plate b p)) (by' : (S).Fit (plate b q))
    (u : MX.Uses (S).U (S).w.region f) :
    (S).see (plate a p) (plate a q) (leftMX a f) ≫
      (S).see _ (plate b q) (strip e q) =
    (S).see (plate a p) (plate b p) (strip e p) ≫
      (S).see _ (plate b q) (leftMX b f) := by
  erw [see_comp ax ay by', see_comp ax bx by']
  have v : e.shoot.mx.Uses (S).U P.H.region :=
    e.supports.mono fun _ t _ _ _ => t
  symm
  apply see_eq
  apply Null.same
  exact ((v.wl P.bill.stamp.batch).interchange u h.old.regions).mono
    fun _ t j => sub_eq_zero.mpr (t j)

lemma fit {a : P.V} {p} (x : (col).live a p) : (S).Fit (plate a p.val) :=
  h.det.bright (glint (h.context a) (h.spot x))

lemma fit' {a : P.V} {p} (x : P.live a p) : (S).Fit (plate a p.val) :=
  h.det.bright ⟨(Broad.ofParcel ((S).E.ok_iff.mp p.ok)).meter (h.context a)
    (h.old.use _ p), x⟩

lemma natural : (col).Natural :=
  fun {_ _} e {_ _} f ax ay bx bz =>
    h.comm e (h.fit ax) (h.fit ay) (h.fit bx) (h.fit bz) (uses ((S).book.go_rep f))

lemma natural' : P.roll.Natural :=
  fun {_ _} e {_ _} f ax ay bx bz =>
    h.comm e (h.fit' ax) (h.fit' ay) (h.fit' bx) (h.fit' bz)
      (Loom.uses (P.bill.edict.program.go_rep f))

lemma correct [GridLaw] [MoritaLaw] : (studio P π).Correct (P.F.light s) :=
  ⟨h.lit.rich h.good h.arsenal,h.print,h.tail,h.natural⟩

lemma correct' [CastLaw] : (small P).Correct (P.F.light s) :=
  ⟨h.old.rich, fun _ => h.old.correct.print _, fun _ => h.old.correct.tail _,h.natural'⟩

omit h [Serre.Available.{0}] in
private lemma update {T A : Type*} [Category* T] [Category* A] {G : Graph}
    (R : Roll G T A)
    (u : ∀ i, ∀ {x y}, (x ⟶ y) → (R.obj i x ⟶ R.obj i y))
    (j : ∀ i, ∀ {x y} (f : x ⟶ y), R.live i x → R.live i y → R.map i f = u i f) :
    let R' := {R with map := u}
    Nonempty (R'.Match R) ∧ Nonempty (R.Match R') :=
  ⟨⟨⟨id,fun _ _ _ => .refl _, fun i _ _ f a b =>
    (Category.comp_id _).trans ((j i f a b).symm.trans (Category.id_comp _).symm),
    fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩,
   ⟨⟨id,fun _ _ _ => .refl _, fun i _ _ f a b =>
    (Category.comp_id _).trans ((j i f a b).trans (Category.id_comp _).symm),
    fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩⟩

lemma match_ray [MoritaLaw] {σ : Type} [Fintype σ] {d : σ → ℕ} {r} {A : Atlas P.M d} {o θ}
    (l : (S).Ray r A o θ) :
    let R := (small P).film l.ready.pencil
    let R' := (studio P π).film l.pencil
    Nonempty (R.Match R') ∧ Nonempty (R'.Match R) :=
  update ((studio P π).film l.pencil) (((small P).film l.ready.pencil).map)
    (fun i _ _ f a b => l.map_eq (h.context i) f (h.spot a) (h.spot b))

omit h [Serre.Available.{0}] in
private lemma enters (F : Face) : (F.window F).route.Enters F.cone F.cone := by
  rw [Face.window_route,Face.route_self]
  exact Lab.Route.enters_id _

lemma axis [GridLaw] (W) (u : (S).Used W) :
    ∃ (A : Atlas P.M (P.F.degrees s)), ∃ θ, (S).Ray (P.F.window P.F) A 0 θ ∧
      apartFrom (S).s W A.whole ∧ A.origin = .unit _ := by
  obtain ⟨_,_,p,t⟩ := h.arsenal.axis W u
  exact ⟨_, _, h.lit.ray p (fun a b => (P.F.sun_rays a).nonneg b), t⟩

theorem surface [GridLaw] [MoritaLaw] [CastLaw] : Surface P s π := by
  obtain ⟨_,_,l,_⟩ := h.axis _ .empty
  have a := h.correct'.high l.ready.pencil (enters _)
  have b := h.correct.high l.pencil (enters _)
  refine {
    valid := ⟨h.correct, fun _ => id, ⟨_,_,_,_,_,P.F.window_covers,b⟩⟩
    validSmall := ⟨h.correct', fun _ => id, ⟨_,_,_,_,_,P.F.window_covers,a⟩⟩
    shared := ⟨_,_,a,b,h.match_ray l⟩
    context := h.context
    glint i _ x := ⟨h.spot x,glint (h.context i) (h.spot x)⟩
    detects := h.det
    axis := ?_ }
  intro W u
  obtain ⟨_,_,r,x,y⟩ := h.axis W u
  exact ⟨_,_,r.prism,x,y,_,h.correct.high r.pencil (enters _),r.literal⟩

end Show
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
