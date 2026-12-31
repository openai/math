module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Tow
import OAI.NumberTheory.Langlands.LatticeModifications.Test.ShortCube
import OAI.NumberTheory.Langlands.DG.ChangeCells
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Boot
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dichotomy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Native null cubes on shared packets become null in the full tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube cpx

section
variable [Serre.Available.{0}]

theorem Lit.read (h : S.Lit) {p q} (op : S.E.program.ok p) (oq : S.E.program.ok q)
    (a : S.book.ok p) (b : S.book.ok q) {f}
    (n : S.E.program.Go false p q f) (s : S.book.Go false p q f)
    {x : Context M Idle} (k : x.OK S.s)
    (i : S.spot x ⟨p, a⟩) (j : S.spot x ⟨q, b⟩) :
    S.arrow x.sheet (S.book.arrow ⟨p, a⟩ ⟨q, b⟩ f) =
      S.reader.view S.E x (S.E.program.arrow ⟨p, op⟩ ⟨q, oq⟩ f) := by
  have I : x.domain S.E S.E.head ⟨p, op⟩ := ⟨i.use, i.white⟩
  have J : x.domain S.E S.E.head ⟨q, oq⟩ := ⟨j.use, j.white⟩
  exact ((h.detects.page x k).arrow i j s).trans ((h.verified.proper k).arrow I J n).symm

/-- Null cube totals transfer across any two runs of the very same raw cube.
Reuse the reading/witness argument of `Ray.transfer`. -/
theorem Lit.seep [MoritaLaw] (h : S.Lit) {n} {X : Board M Idle n}
    (r : S.E.program.Runs X) (s : S.book.Runs X)
    (z : S.E.program.test.null (tot r.cube)) :
    S.test.null (tot s.cube) := by
  obtain ⟨L, fin, w⟩ := Upper.witnessed (c := PIT.Course.full S.E) z
  have := fin.fintype
  obtain ⟨_, u, j⟩ := Upper.owns_family _ (fun p : L => Upper.own p.val)
  refine (h.detects.floats _).mp ⟨_, u, fun x k d p => ?_⟩
  let b := Upper.audited_full h.basic h.rise h.verified k.stamp
  let m : Upper.Moor S.E x.stamp := ⟨x, k.toOK, rfl⟩
  let q := b.page m
  rintro ⟨D, f⟩
  have i (v) : S.spot x (s.cube.obj v) := D v
  have g : Cover (tot r.cube) q.dom := fun v => ⟨(i v).use, (i v).white⟩
  have e : p.reading.diagram s.cube D = q.diagram r.cube g :=
    Functor.hext (fun _ => rfl) fun v w l =>
      heq_of_eq (h.read (r.ok _) (r.ok _) (s.ok _) (s.ok _)
        (r.go (le l)) (s.go _) k.toOK (i v) (i w))
  rw [Test.Reading.apply_tot, e, ← Test.Reading.apply_tot] at f
  exact w b m (fun p a => d.mono (j ⟨p, a⟩)) ⟨g, f⟩

end

namespace Seep

private lemma null_of_iso [RoofLaw] {ι} (S : Test ι) (X : Vtx 1 ⥤ S.Packet)
    (h : IsIso (S.gen.map (X.map (hom (bot_le (a := ⊤)))))) :
    S.null (tot X) := by
  have i {v w} (f : v ⟶ w) : IsIso (S.gen.map (X.map f)) := by
    rcases Upper.vlt (le f) with rfl|⟨rfl, rfl⟩
    · rw [uniq f (𝟙 _), X.map_id, S.gen.map_id]; infer_instance
    · rwa [uniq f (hom bot_le)]
  obtain ⟨_, t⟩ := Cube.tri 0 X
  apply S.null_iff.mpr
  apply (S.q.exact t).iso₁_iff.mp
  let Y := tot (faceF 0 true ⋙ X)
  exact cpx.isIso_along (tot (faceF 0 false ⋙ X)) Y.cell Y.d Y.d_zero Y.d_sq
    (Functor.whiskerRight (link 0) X).app (fun _ _ => (naturality_delta ..).symm)
    S.q (fun x => i ((link 0).app x))

variable {U : UFrame I} {D ι : Type} (x y : Sheet M.N D)

def tip : Bool → Sheet M.N D
  | false => x
  | true => y

def step (f : MX M x.box y.box) : {i j : Bool} → i ≤ j → MX M (tip x y i).box (tip x y j).box
  | false, false, _ => MX.id _ _
  | false, true, _ => f
  | true, true, _ => MX.id _ _
  | true, false, h => ((by decide : ¬ true ≤ false) h).elim

def beam (f : MX M x.box y.box) : Board M D 1 where
  obj v := tip x y (v 0)
  map h := step x y f (h 0)

variable {x y} [AddCommGroup D] {P : Program M U D ι}

set_option backward.isDefEq.respectTransparency.types false in
lemma runs {f} (a : P.ok x) (b : P.ok y) (h : P.Go false x y f) :
    P.Runs (beam x y f) where
  ok v := by unfold beam; dsimp; cases v 0 <;> assumption
  go {s t} g := by
    have i := g 0
    change P.Go false _ _ (step x y f i)
    generalize s 0 = u, t 0 = v at *
    cases u <;> cases v
    exact .id _
    exact h
    contradiction
    exact .id _
  comm := by
    constructor
    · intro s
      change (step x y f (le_refl (s 0))).Same _ (MX.id _ _)
      cases s 0 <;> exact .refl _
    · intro s t u g h
      have i := g 0
      have j := h 0
      change ((step x y f i).seq (step x y f j)).Same _ (step x y f (i.trans j))
      generalize s 0 = v, t 0 = w, u 0 = z at *
      cases v <;> cases w <;> cases z <;> try contradiction
      all_goals simp only [step, MX.seq_id, MX.id_seq]; exact .refl _

lemma iso_iff' [RoofLaw] {X : Board M D 1} (r : P.Runs X) :
    IsIso (P.test.gen.map (P.arrow ⟨_, r.ok ⊥⟩ ⟨_, r.ok ⊤⟩ (X.map bot_le))) ↔
      P.test.null (tot r.cube) :=
  ⟨null_of_iso P.test r.cube, fun z =>
    P.test.unit_of_null_cube r.cube z (hom (bot_le (a := ⊤)))⟩

lemma iso_iff [RoofLaw] {f} (a : P.ok x) (b : P.ok y) (h : P.Go false x y f) :
    IsIso (P.test.gen.map (P.arrow ⟨x, a⟩ ⟨y, b⟩ f)) ↔
      P.test.null (tot (runs a b h).cube) :=
  iso_iff' (runs a b h)

end Seep

theorem Lit.inverts [Serre.Available.{0}] [RoofLaw] (h : S.Lit) {p q}
    (op : S.E.program.ok p) (oq : S.E.program.ok q)
    (a : S.book.ok p) (b : S.book.ok q) {f}
    (n : S.E.program.Go false p q f) (s : S.book.Go false p q f)
    (i : IsIso (S.E.program.test.gen.map (S.E.program.arrow ⟨p, op⟩ ⟨q, oq⟩ f))) :
    IsIso (S.test.gen.map (S.book.arrow ⟨p, a⟩ ⟨q, b⟩ f)) :=
  (Seep.iso_iff a b s).mpr (h.seep _ _ ((Seep.iso_iff op oq n).mp i))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Functorial spans for native/official comparison
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Stock Supply DG Emission _root_.CategoryTheory Filter Cube

section

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
variable {P Q : Program M U D ι}

theorem Permit.car (s : Permit P Q) (lab : Q.lab = P.lab)
    (tiles : ∀ {n} {X : Board M D n} (r : P.Runs X), P.Tile X →
      Q.test.null (tot (s.runs r).cube)) :
    GoodCar P.test Q.test s.functor where
  add := (inferInstance : s.functor.Additive)
  rank _ := rfl
  label x := congrFun lab x.val.tag
  rel := by
    rintro _ ⟨n, X, r, t, rfl⟩
    rw [Cube.map_tot, s.cube r]
    exact tiles r t

end

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ}
variable {π : (I → Tokens) → Prop}

namespace Cross

lemma left (P : Bonus.Port K T) : Permit (miniProgram P) (nativeProgram P) where
  ok := (Edict.mini.ok _ _).mp
  go _ _ := Edict.mini.send

lemma up (P : Bonus.Port K T) (π) :
    Permit (officialProgram P π) (officialProgram P free) where
  ok h := ⟨h.toBroad, trivial⟩
  go _ _ h := (go_iff (S := stock P free)).mpr ((go_iff (S := stock P π)).mp h)

lemma shared {p} (o : (nativeProgram P).ok p) :
    (officialProgram P π).ok p ↔ π p.box.use :=
  ⟨fun h => h.policy,
    fun t => ⟨.ofParcel (P.bill.edict.ok_iff.mp o), t⟩⟩

lemma up_cube {n} (X : Board P.M Idle n) :
    (officialProgram P π).cube X → (officialProgram P free).cube X := by
  rintro (x | ⟨c, k, y, rfl⟩)
  · exact .inl x
  · exact .inr ⟨c, ⟨k.motion, k.sound⟩, y, rfl⟩

/-- Native raw arrows use permitted storage. Unless germ zero,
they are both limiting-width and yearly-width ordered. -/
lemma domestic {p q f b} (o : (nativeProgram P).ok q)
    (g : (nativeProgram P).Go b p q f) :
    f.Uses P.U P.bill.edict.region ∧
    (f.Same P.U 0 ∨ (p.tag.width ≤ q.tag.width ∧ (∀ᶠ i in P.U.f, p.tag.year i ≤ q.tag.year i))) := by
  have a : (bareOffice P.F P.v).Approves P.bill.edict.st P.bill.edict.st.Open
      P.bill.edict.head P.bill.edict.toOrders :=
    ⟨fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
  exact ⟨Loom.uses g, (Edict.dichotomy (e := P.bill.edict) a.ascending o g).imp_right UpFee.le⟩

lemma go {p q f b} (o : (nativeProgram P).ok q)
    (g : (nativeProgram P).Go b p q f) :
    (officialProgram P π).Go false p q f := by
  obtain ⟨u, z|e⟩ := domestic o g
  · exact .zero z
  · exact Stock.go (S := stock P π) e.1 u

section
variable {M : Machine I} {S : Stock M}

omit [Serre.Available] in
private lemma stuck_null (d : Bare.Dock S.s S.v.lamp)
    (mask : ∀ i, Subsingleton (M.Mask i))
    {p f} (h : Stuck S.s S.E.head (bareOffice S.F S.v) true p f) :
    S.Null f := by
  obtain ⟨_, r, _, t⟩ := h
  apply null_shot mask
  filter_upwards [t] with i e
  have b : ((bareOffice S.F S.v).lamp i).Bright := (d.aboard.full i).toGood.bright
  have z : (S.v.map f i).range ≤ ⊥ := by
    refine le_trans e (Finset.sup_le ?_)
    intro j _
    simp only [Plate.atom, Plate.signed, d.true_cut, Mor.push_bot, b.wr_bot, le_refl]
  exact Mor.ext fun x => by rw [Mor.zero_apply]; exact z ⟨x, rfl⟩

omit [Serre.Available] in
private lemma mini_null (d : Bare.Dock S.s S.v.lamp)
    (mask : ∀ i, Subsingleton (M.Mask i))
    {p q b f} (g : (S.E.mini (bareOffice S.F S.v)).program.Go b p q f) :
    b = true → S.Null f := by
  induction g with
  | invited h =>
    rintro rfl
    cases h.1 with
    | extra e =>
      cases e with
      | shot s => exact stuck_null d mask s.2
  | soft | id => simp
  | zero h => exact fun _ => .same h
  | add _ _ x y => exact fun h => .add (x h) (y h)
  | smul _ _ x => exact fun h => .smul (x h) _
  | seq _ _ _ x y =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .seq (x h) _
    · exact .pre (y h) _
  | wl _ _ _ _ x => exact fun h => .wl (x h) _

end

omit [Serre.Available] in
lemma mask (P : Bonus.Port K T) (i) : Subsingleton (P.M.Mask i) := by
  exact (inferInstance : Subsingleton Unit)

lemma right (d : Bare.Dock P.bill.edict.st P.v.lamp) :
    Permit (miniProgram P) (officialProgram P free) where
  ok h := (shared ((left P).ok h)).mpr trivial
  go x y g := by
    have t := go (π := free) ((left P).ok y) ((left P).go x y g)
    obtain ⟨u, _, z⟩ := (go_iff (S := stock P free)).mp t
    exact (go_iff (S := stock P free)).mpr ⟨u, mini_null d (mask P) g, z⟩

variable (d : Bare.Dock P.bill.edict.st P.v.lamp) (k : Show P s free)

include k in
private lemma mini_eq (i : P.V) {p q} (f : p ⟶ q)
    (a : (roll P free).live i ((right d).widen p))
    (b : (roll P free).live i ((right d).widen q)) :
    P.roll.map i ((left P).send f) = (roll P free).map i ((right d).send f) := by
  have g := (miniProgram P).go_rep f
  exact (k.lit.read ((left P).ok p.ok) ((left P).ok q.ok)
    ((right d).ok p.ok) ((right d).ok q.ok)
    ((left P).go p.ok q.ok g) ((right d).go p.ok q.ok g)
    (k.context i) (k.spot a) (k.spot b)).symm

include k in
private lemma up_eq (i : P.V) {p q} (f : p ⟶ q)
    (a : (roll P free).live i ((up P π).widen p))
    (b : (roll P free).live i ((up P π).widen q)) :
    (roll P π).map i f = (roll P free).map i ((up P π).send f) :=
  ((k.det.page _ (k.context i)).arrow (k.spot a) (k.spot b)
    ((up P π).go p.ok q.ok ((officialProgram P π).go_rep f))).symm

include d k in
theorem cross [RoofLaw] (h : Show P s π) : Crossing P π where
  left := left P
  right := right d
  up := up P π
  left_car := (left P).car rfl (fun r t =>
    (nativeProgram P).test.null_of_rel (((Edict.mini.tile _ _).mp t).rel ((left P).runs r)))
  right_car := (right d).car rfl (fun r t =>
    k.lit.seep ((left P).runs r) ((right d).runs r)
      ((nativeProgram P).test.null_of_rel (((Edict.mini.tile _ _).mp t).rel _)))
  up_car := (up P π).car rfl (fun _ t =>
    (officialProgram P free).test.null_of_rel (((up P π).tile up_cube t).rel _))
  mini_eq := mini_eq d k
  up_eq := up_eq k
  shared := shared
  go := go
  seep := h.lit.seep
  inverts op oq a b g := h.lit.inverts op oq a b g (go oq g)

end Cross

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
