module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Surface
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Center
import OAI.NumberTheory.Langlands.AG.FpqcTools

/-!
# The exceptional direction

First local at a specialization with predecessor, then descent,
then equivariance.
-/

@[expose] public section
noncomputable section

/-!
Exceptional direction at a specialization from a peak. Divide by d
before specializing; epi specializes to an epi.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory WittVector

/-- Linear algebra for a divided functional. -/
lemma liftDivide
    {A B : Type} [CommRing A] [CommRing B]
    {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module A M] [Module B N] [Module B L] (i : M →ₗ[A] A) (d : A)
    (him : i.range = Ideal.span {d})
    (φ : A →+* B) (cancel : ∀ x, d * x = 0 → φ x = 0)
    (f : M →ₛₗ[φ] N) (hf : IsBC f)
    (v : L) (hv : ∀ x, ∃ b : B, b • v = x) :
    ∃ g : N →ₗ[B] L, Function.Surjective g ∧
      ∀ m k, i m = d * k → g (f m) = φ k • v := by
  have div (m : M) : d ∣ i m := Ideal.mem_span_singleton.mp (him ▸ ⟨_,rfl⟩)
  choose q hq using div
  have formula (m : M) k (h : i m = d * k) : φ (q m) = φ k := by
    rw [← sub_eq_zero, ← map_sub]
    apply cancel
    rw [mul_sub, ← hq, ← h, sub_self]
  let g : M →ₛₗ[φ] L := {
    toFun := fun m => φ (q m) • v
    map_add' := by
      intro x y
      rw [formula _ (q x + q y), map_add, add_smul]
      rw [map_add, mul_add, ← hq, ← hq]
    map_smul' := by
      intro a m
      rw [formula _ (a * q m), map_mul, mul_smul]
      rw [map_smul, mul_left_comm, ← hq]
      rfl }
  have eqn (m : M) k (h : i m = d * k) : hf.lift g (f m) = φ k • v :=
    (hf.lift_apply g m).trans (congrArg (· • v) (formula m k h))
  refine ⟨_, ?_, eqn⟩
  intro x
  obtain ⟨b,rfl⟩ := hv x
  have h : d ∈ i.range := by rw [him]; exact Ideal.subset_span rfl
  obtain ⟨m,hm⟩ := h
  exact ⟨b • f m, by rw [map_smul, eqn _ 1 (by rw [hm,mul_one]), map_one, one_smul]⟩

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {Q : QC Z}

structure Exception (w : Through T j t u Z) (i : Q ⟶ QC.unit Z)
    (d e : EStamp G) (f : Y ⟶ X) (g : Y ⟶ Z.baseChange constantCoeff) : Prop where
  cap : ∃ n, Cap t u n
  cut : Cut w (QC.imageIdeal i) d
  split : (d.mul e).ideal = u.ideal
  surface : Surface t e f
  ends : w.Ends f g

namespace Exception

variable {i : Q ⟶ QC.unit Z}
  {w : Through T j t u Z} {d e : EStamp G}
  {f : Y ⟶ X} {g : Y ⟶ Z.baseChange constantCoeff}
  {B B' C C' : R.Alg} {x : X B} {y : Y C} {φ : B ⟶ C}
  (h : Exception w i d e f g)

abbrev Src (g : Y ⟶ Z.baseChange constantCoeff) (Q : QC Z) : QC Y :=
  (QC.pull g).obj ((QC.baseChange constantCoeff).obj Q)

abbrev Line (d : EStamp G) (f : Y ⟶ X) : QC Y :=
  (QC.pull f).obj d.L.sheaf.val

abbrev evalAt (d : EStamp G) (x : X B) : d.L.sheaf.val.obj x →ₗ[B] B :=
  d.e.hom.appL x

section
include h
lemma u_le : u.ideal ≤ e.ideal := by
  rw [← h.split, EStamp.mul_ideal]
  exact fun _ _ => Ideal.mul_le_right

lemma mul {b c : B} (bd : Equation d x b) (ce : Equation e x c) :
    Equation u x (b*c) := by
  rw [Equation, ← h.split]
  exact bd.mul ce
end

structure Reach (_ : Exception w i d e f g)
    (x : X B) (y : Y C) (φ : B ⟶ C) where
  spec : X.map φ x = f.app y
  fd : d.L.val.Frame x
  fe : e.L.val.Frame x
  a : B
  z : WittVector R.p B
  r : B
  q : Peak T j t u x a z r

def launch (hs : Sound t x) (spec : X.map φ x = f.app y)
    (fd : d.L.val.Frame x) (fe : e.L.val.Frame x) : h.Reach x y φ where
  spec := spec
  fd := fd
  fe := fe
  a := t.val x
  z := pegTag T j (t.val x)
  r := evalAt d x fd.vec * evalAt e x fe.vec
  q := hs.peak (h.mul (d.stamp.val_frame fd) (e.stamp.val_frame fe))

namespace Reach
variable {h} (s : h.Reach x y φ)

abbrev tank := Basin.tank s.z s.r
abbrev hand : B →* s.tank := (Basin.hand s.z s.r).toMonoidHom
abbrev point : Z s.tank := s.q.toSample.point w
abbrev eval : Q.obj s.point →ₗ[s.tank] s.tank := i.appL _
abbrev b : B := evalAt d x s.fd.vec
abbrev c : B := evalAt e x s.fe.vec

lemma bd : Equation d x s.b := d.stamp.val_frame s.fd
lemma ce : Equation e x s.c := e.stamp.val_frame s.fe

lemma echo : Echo t u f x s.r y φ :=
  ⟨h.surface.mono h.u_le, s.q.perfect, s.q.full, s.spec⟩

abbrev trace : s.tank ⟶ restrictAlg constantCoeff C := s.echo.trace s.q
abbrev tr : s.tank →+* C := s.trace.hom.toRingHom

lemma tr_hand (a : B) : s.tr (s.hand a) = φ a := s.echo.trace_hand s.q _

lemma trace_point : Z.map s.trace s.point = g.app y :=
  s.echo.trace_point s.q h.ends

abbrev specialize : Q.obj s.point →ₛₗ[s.tr] (Src g Q).obj y :=
  Q.mapL s.trace s.trace_point

abbrev carry : d.L.sheaf.val.obj x →ₛₗ[φ.hom.toRingHom] (Line d f).obj y :=
  d.L.sheaf.val.mapL φ s.spec

lemma bc : IsBC s.specialize :=
  Q.isBC s.trace s.trace_point

lemma image : s.eval.range = Ideal.span {s.hand s.b} :=
  h.cut.peak h.cap.choose_spec s.q s.bd

lemma cancel (k : s.tank) (hk : s.hand s.b * k = 0) : s.tr k = 0 := by
  have p : Echo t e f x s.c y φ := ⟨h.surface,s.q.perfect,s.ce,s.spec⟩
  apply Basin.cancel
    (s.q.equation.dvd (h.mul s.bd s.ce) le_rfl) _ s.tr
    ((s.tr_hand s.c).trans p.van) _ hk
  exact s.q.wideAt.regular_of_dvd s.q.reg
    ((s.q.equation.dvd s.bd h.cut.le).trans (s.q.dvd_pow h.cap.choose_spec))

/-- A representation of the image of a generator, not necessarily
using a frame. -/
abbrev Rep (m : Q.obj s.point) (v : d.L.sheaf.val.obj x) (k : s.tank) :=
  s.eval m = s.hand (evalAt d x v) * k

lemma exists_rep (m : Q.obj s.point) : ∃ v k, s.Rep m v k :=
  ⟨s.fd.vec, Ideal.mem_span_singleton.mp (s.image.le ⟨m,rfl⟩)⟩

lemma exists_dir :
    ∃ F : (Src g Q).obj y →ₗ[C] (Line d f).obj y, Function.Surjective F ∧
      ∀ m v k, s.Rep m v k →
        F (s.specialize m) = s.tr k • s.carry v := by
  have hv (x) : ∃ a : C, a • s.carry s.fd.vec = x := by
    have hx := (s.fd.map φ s.spec).coeff_smul_vec x
    rw [QC.Line.Frame.vec_map] at hx
    exact ⟨_,hx⟩
  obtain ⟨F,sur,j⟩ := liftDivide s.eval _ s.image _ s.cancel _ s.bc _ hv
  refine ⟨F,sur,?_⟩
  intro m v k
  obtain ⟨a,rfl⟩ : ∃ a : B, a • s.fd.vec = v := ⟨_,s.fd.coeff_smul_vec v⟩
  intro hm
  rw [j m (k * s.hand a), map_mul, mul_smul, s.tr_hand, s.carry.map_smulₛₗ]
  · rfl
  · rw [hm, map_smul, smul_eq_mul, map_mul, ← mul_assoc, mul_assoc (s.hand a), mul_comm]

def dir : (Src g Q).obj y →ₗ[C] (Line d f).obj y := s.exists_dir.choose

lemma onto : Function.Surjective s.dir := s.exists_dir.choose_spec.1

lemma formula {m v k} (hm : s.Rep m v k) :
    s.dir (s.specialize m) = s.tr k • s.carry v :=
  s.exists_dir.choose_spec.2 _ _ _ hm

end Reach
end Exception
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

/-!
Naturality and descent of exceptional direction.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory WittVector

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {Q : QC Z}

namespace Exception

variable {i : Q ⟶ QC.unit Z}
  {w : Through T j t u Z} {d e : EStamp G}
  {f : Y ⟶ X} {g : Y ⟶ Z.baseChange constantCoeff}
  {B B' C C' : R.Alg} {x : X B} {y : Y C} {φ : B ⟶ C}
  {h : Exception w i d e f g}

namespace Reach
variable {x' : X B'} {y' : Y C'} {φ' : B' ⟶ C'}
  (s : h.Reach x y φ) (s' : h.Reach x' y' φ')

section
variable (σ : B ⟶ B') (hx : X.map σ x = x')

def send (hx : X.map σ x = x') : s.tank ⟶ s'.tank :=
  s.q.toSample.send s'.q.toSample σ hx
    ((s.q.equation.map σ hx).dvd s'.q.equation le_rfl)

lemma send_point : Z.map (s.send s' σ hx) s.point = s'.point :=
  s.q.toSample.send_point s'.q.toSample _ _ _ _

lemma send_hand (a : B) : s.send s' σ hx (s.hand a) = s'.hand (σ a) :=
  Basin.change_hand _ (s.q.toSample.map_tag s'.q.toSample σ hx)
    ((s.q.equation.map σ hx).dvd s'.q.equation le_rfl) _

lemma rep_send {m v k} (hm : s.Rep m v k) :
    s'.Rep (Q.map _ (s.send_point s' σ hx) m)
      (d.L.sheaf.val.map σ hx v) (s.send s' σ hx k) := by
  have hv : evalAt d x' (d.L.sheaf.val.map σ hx v) = σ (evalAt d x v) :=
    d.e.hom.naturality σ hx v
  refine (i.naturality _ (s.send_point s' σ hx) m).trans ?_
  change s.send s' σ hx (s.eval m) = _
  rw [hm, hv, ← s.send_hand s' σ hx]
  exact map_mul (s.send s' σ hx).hom _ _

lemma tr_send (τ : C ⟶ C') (comm : φ ≫ τ = σ ≫ φ') (k : s.tank) :
    s'.tr (s.send s' σ hx k) = τ (s.tr k) := by
  obtain ⟨w,rfl⟩ := Basin.tot_surj _ _ k
  change φ' ((WittVector.map σ.hom.toRingHom w).coeff 0) = (φ ≫ τ) (w.coeff 0)
  rw [comm, map_coeff]
  rfl

lemma specialize_send (τ : C ⟶ C') (comm : φ ≫ τ = σ ≫ φ') (hy : Y.map τ y = y')
    (m : Q.obj s.point) :
    s'.specialize (Q.map _ (s.send_point s' σ hx) m) =
      (Src g Q).map τ hy (s.specialize m) := by
  have hg : Z.map (restrictMap constantCoeff τ) (g.app y) = g.app y' :=
    hy ▸ (g.naturality τ y).symm
  refine (Q.map_map _ s'.trace _ s'.trace_point m).trans ?_
  refine Eq.trans ?_ (Q.map_map _ _ s.trace_point hg m).symm
  apply QC.map_congr
  ext k
  exact s.tr_send s' σ hx τ comm k

lemma carry_send (τ : C ⟶ C') (comm : φ ≫ τ = σ ≫ φ') (hy : Y.map τ y = y')
    (v : d.L.sheaf.val.obj x) :
    s'.carry (d.L.sheaf.val.map σ hx v) =
      (Line d f).map τ hy (s.carry v) := by
  have hf : X.map τ (f.app y) = f.app y' := hy ▸ (f.naturality τ y).symm
  exact (d.L.sheaf.val.map_map σ φ' hx s'.spec v).trans
    ((QC.map_congr comm.symm).trans (d.L.sheaf.val.map_map φ τ s.spec hf v).symm)

include hx in
lemma naturality (τ : C ⟶ C') (comm : φ ≫ τ = σ ≫ φ') (hy : Y.map τ y = y')
    (n : (Src g Q).obj y) :
    (Line d f).map τ hy (s.dir n) = s'.dir ((Src g Q).map τ hy n) := by
  induction n using s.bc.inductionOn with
  | add _ _ hx hy => rw [map_add, QC.map_add', QC.map_add', map_add, hx, hy]
  | smul _ _ hn => rw [map_smul, QC.map_smul', QC.map_smul', map_smul, hn]
  | mem m =>
    obtain ⟨v,k,hm⟩ := s.exists_rep m
    rw [s.formula hm, QC.map_smul', ← s.specialize_send s' σ hx τ comm,
      s'.formula (s.rep_send s' σ hx hm), s.tr_send s' σ hx τ comm,
      s.carry_send s' σ hx τ comm hy]

end

lemma same {φ' : B' ⟶ C} (s' : h.Reach x' y φ')
    (σ : B ⟶ B') (hx : X.map σ x = x') (comm : σ ≫ φ' = φ) :
    s.dir = s'.dir := by
  ext n
  have := s.naturality s' σ hx (𝟙 _) ((Category.comp_id _).trans comm.symm) (Y.map_id _) n
  rwa [QC.map_id, QC.map_id] at this

end Reach

def lines (d e : EStamp G) : Bool → QC.Line X
  | false => d.L.val
  | true => e.L.val

abbrev net (t : Parameter G) (d e : EStamp G) := frames t (lines d e)

def landing (h : Exception w i d e f g) (y : Y C)
    (a : (net t d e).Earlier (f.app y)) : h.Reach a.point y a.into :=
  h.launch a.good.1 a.eqn (a.good.2 false).some (a.good.2 true).some

def Reach.earlier (s : h.Reach x y φ) : (net t d e).Earlier (f.app y) :=
  ⟨B,x,⟨s.q.sound, fun | false => ⟨s.fd⟩ | true => ⟨s.fe⟩⟩, φ, s.spec⟩

def Direction (h : Exception w i d e f g) (F : Src g Q ⟶ Line d f) : Prop :=
  ∀ ⦃B C : R.Alg⦄ ⦃x : X B⦄ ⦃y : Y C⦄ ⦃φ⦄ (s : h.Reach x y φ) (m), F.app y m = s.dir m

variable [ChartedAPI R.k]

lemma Direction.onto {F : Src g Q ⟶ Line d f} (p : h.Direction F) (c : Hall t) :
    QC.Surjective F := by
  intro C y
  apply F.app_surjective_of_fLocal
  apply ((c.frames_thick (lines d e)).covers.on f y).mono
  rintro _ τ ⟨a⟩ n
  obtain ⟨m,rfl⟩ := (h.landing _ a).onto n
  exact ⟨m, p (h.landing _ a) m⟩

lemma exists_direction (h : Exception w i d e f g) (c : Hall t) :
    ∃ F, h.Direction F := by
  have hn : (net t d e).Thick := c.frames_thick _
  obtain ⟨F,hF⟩ := hn.desc_hom f (fun y a => (h.landing y a).dir)
    (fun τ y a => (h.landing y a).naturality (h.landing _ (a.on τ rfl))
      (𝟙 _) (X.map_id _) τ (Category.id_comp _).symm rfl)
    (fun y a b ⟨σ,hx,comm⟩ => (h.landing y a).same (h.landing y b) σ hx comm)
  refine ⟨F, ?_⟩
  intro B C x y φ s m
  rw [hF y s.earlier,
    s.same (h.landing y s.earlier) (𝟙 _) (X.map_id _) (Category.id_comp _)]

end Exception
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

/-!
Equivariance of the exceptional quotient.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory WittVector

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {Q : QC Z}

namespace Exception

variable {i : Q ⟶ QC.unit Z}
  {w : Through T j t u Z} {d e : EStamp G}
  {f : Y ⟶ X} {g : Y ⟶ Z.baseChange constantCoeff}
  {B B' C C' : R.Alg} {x : X B} {y : Y C} {φ : B ⟶ C}
  {h : Exception w i d e f g}

variable {y' : Y C}

/-- Transport on source for two points with same image. -/
def cross (Q : QC Z) (hg : g.app y = g.app y') :
    (Src g Q).obj y →ₗ[C] (Src g Q).obj y' :=
  Q.mapL (𝟙 _) ((Z.map_id _).trans hg)

def actLine {a} (b : G.Edge a (f.app y) (f.app y')) (d : EStamp G) :
    (Line d f).obj y →ₗ[C] (Line d f).obj y' :=
  d.L.sheaf.act b

namespace Reach

variable {x' : X B} {a : G.arr B} (s : h.Reach x y φ) (bx : G.Edge a x x')

def slide (bx : G.Edge a x x') (l : ELine G) (fd : l.val.Frame x) :
    l.val.Frame x' :=
  ⟨(LinearEquiv.ofBijective _ (l.sheaf.act_bij bx)).symm.trans fd.coeffL⟩

include bx in
lemma shift_peak : Peak T j t u x' s.a s.z s.r := by
  have eqn : Equation u x' s.r :=
    (show u.ideal.val x' = u.ideal.val x by
      rw [← bx.src, ← bx.tgt]; exact (u.invariant.val _).symm).trans s.q.full
  exact { s.q with
    divides := eqn.le
    full := eqn
    at_param := (t.inv bx).symm.trans s.q.at_param
    tag := by rw [← t.inv bx]; exact s.q.tag }

def shift (bx : G.Edge a x x') (hx : X.map φ x' = f.app y') :
    h.Reach x' y' φ :=
  ⟨hx, slide bx _ s.fd, slide bx _ s.fe, _,_,_, s.shift_peak bx⟩

variable (hx : X.map φ x' = f.app y')

lemma shift_point : Z.map (𝟙 _) s.point = (s.shift bx hx).point :=
  (Z.map_id _).trans (w.inv bx _ _)

lemma shift_trace : s.trace = (s.shift bx hx).trace := rfl

lemma rep_shift {m v k} (hm : s.Rep m v k) :
    (s.shift bx hx).Rep (Q.map _ (s.shift_point bx hx) m) (d.L.sheaf.act bx v) k := by
  have hv : evalAt d x' (d.L.sheaf.act bx v) = evalAt d x v := d.e.app_act bx v
  erw [Rep, hv]
  exact (i.naturality _ (s.shift_point bx hx) m).trans hm

set_option backward.isDefEq.respectTransparency.types false in
lemma specialize_shift (hg : g.app y = g.app y') (m : Q.obj s.point) :
    cross Q hg (s.specialize m) =
      (s.shift bx hx).specialize (Q.map _ (s.shift_point bx hx) m) := by
  refine (Q.map_map _ (𝟙 _) s.trace_point ((Z.map_id _).trans hg) m).trans ?_
  refine Eq.trans ?_
    (Q.map_map _ _ (s.shift_point bx hx) (s.shift bx hx).trace_point m).symm
  apply QC.map_congr
  rw [Category.comp_id, Category.id_comp]
  exact s.shift_trace bx hx

lemma dir_shift {a'} (b : G.Edge a' (f.app y) (f.app y'))
    (comm : G.arr.map φ a = a') (hg : g.app y = g.app y') (n : (Src g Q).obj y) :
    (s.shift bx hx).dir (cross Q hg n) = actLine b d (s.dir n) := by
  induction n using s.bc.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul _ _ hn => rw [map_smul,map_smul,map_smul,map_smul,hn]
  | mem m =>
    obtain ⟨v,k,hm⟩ := s.exists_rep m
    have hv : (s.shift bx hx).carry (d.L.sheaf.act bx v) =
        actLine b d (s.carry v) :=
      d.L.sheaf.map_act φ bx b s.spec hx comm v
    rw [s.formula hm, s.specialize_shift bx hx hg,
      (s.shift bx hx).formula (s.rep_shift bx hx hm), map_smul, hv]
    rfl

end Reach

lemma map_cross (τ : C ⟶ C') (hg : g.app y = g.app y')
    (hg' : g.app (Y.map τ y) = g.app (Y.map τ y')) (n : (Src g Q).obj y) :
    (Src g Q).map τ rfl (cross Q hg n) = cross Q hg' ((Src g Q).map τ rfl n) := by
  refine (Q.map_map (𝟙 _) (restrictMap constantCoeff τ)
    ((Z.map_id _).trans hg) (g.naturality τ y').symm n).trans ?_
  refine Eq.trans ?_ (Q.map_map (restrictMap constantCoeff τ) (𝟙 _)
    (g.naturality τ y).symm ((Z.map_id _).trans hg') n).symm
  apply QC.map_congr
  rw [Category.id_comp, Category.comp_id]

lemma map_actLine (τ : C ⟶ C') {a} (b : G.Edge a (f.app y) (f.app y'))
    (b' : G.Edge (G.arr.map τ a) (f.app (Y.map τ y)) (f.app (Y.map τ y')))
    (v : (Line d f).obj y) :
    (Line d f).map τ rfl (actLine b d v) = actLine b' d ((Line d f).map τ rfl v) :=
  d.L.sheaf.map_act τ b b' (f.naturality τ _).symm (f.naturality τ _).symm rfl v

abbrev edges (t : Parameter G) (d e : EStamp G) : Net G.arr :=
  frames (edgeParam t) (fun b => (lines d e b).pull G.src)

variable {F : Src g Q ⟶ Line d f} {a : G.arr C}

lemma Direction.edge_at (p : h.Direction F) (b : G.Edge a (f.app y) (f.app y'))
    (hg : g.app y = g.app y') (r : (edges t d e).Earlier a) (n : (Src g Q).obj y) :
    F.app y' (cross Q hg n) = actLine b d (F.app y n) := by
  have bx : G.Edge r.point _ _ := ⟨rfl,rfl⟩
  let s : h.Reach (G.src.app r.point) y r.into :=
    h.launch ⟨r.good.1.perfect,r.good.1.reg⟩
      (by rw [← G.src.naturality,r.eqn,b.src])
      ⟨(r.good.2 false).some.coeffL⟩ ⟨(r.good.2 true).some.coeffL⟩
  have hx : X.map r.into (G.tgt.app r.point) = f.app y' := by
    rw [← G.tgt.naturality,r.eqn,b.tgt]
  rw [p s, p (s.shift bx hx)]
  exact s.dir_shift bx hx b r.eqn hg n

lemma Direction.edge [ChartedAPI R.k] (p : h.Direction F) (c : Arena t)
    (b : G.Edge a (f.app y) (f.app y')) (hg : g.app y = g.app y') (n : (Src g Q).obj y) :
    F.app y' (cross Q hg n) = actLine b d (F.app y n) := by
  have k : (edges t d e).Covers := (c.edge.frames_thick _).covers
  apply QC.eq_of_fLocal
  apply (k a).mono
  rintro _ τ ⟨r⟩
  have hg' : g.app (Y.map τ y) = g.app (Y.map τ y') := by
    rw [g.naturality, hg, g.naturality]
  have b' : G.Edge (G.arr.map τ a) (f.app (Y.map τ y)) (f.app (Y.map τ y')) := by
    rw [f.naturality, f.naturality]
    exact b.map τ
  rw [map_actLine τ b b', ← F.naturality, ← F.naturality, map_cross τ hg hg']
  exact p.edge_at b' hg' r _

end Exception
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
