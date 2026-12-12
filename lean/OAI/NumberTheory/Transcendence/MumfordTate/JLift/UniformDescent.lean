module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformRelative
public import OAI.NumberTheory.Transcendence.Deep.PBC.Cech
import OAI.NumberTheory.Transcendence.Geo.Cx.TowerDies

/-!
# Descent step

Under the lower-degree induction hypothesis, kill classes in degree r
on a tube which disappear after pullback along a proper covering of the
generic fiber (induced by a proper model map). Čech descent, using only
finitely many fiber powers.

This combines with the relative image bound to give our descent lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

namespace Filtration

open Cx Cx.Tower

variable {X : ℕ → Cx} {T : Tower X}

def D (f : T.Hom T) : ℕ → T.Hom T
  | 0 => .id _
  | m+1 => f.comp (D f m) - D f m

lemma tot_D (f : T.Hom T) (m) (i) :
    (D f m).tot.H i = tdif (f.tot.H i) m := by
  induction m with
  | zero => simp [D, tdif]
  | succ _ ih => simp [D, tdif, ih]

lemma app_D (f : T.Hom T) (m) (q) (i) :
    ((D f m).app q).H i = tdif ((f.app q).H i) m := by
  induction m with
  | zero => simp [D, tdif]
  | succ _ ih => simp [D, tdif, ih]

lemma step (f : T.Hom T) {m q : ℕ} {i : ℤ} (hk : Killed ((f.app q).H (vdeg i q)) m)
    {x} (hx : InFilH q x) :
    InFilH (q+1) (tdif (f.tot.H i) m x) := by
  obtain ⟨x,hc,he,rfl⟩ := hx
  rw [← tot_D, Cx.Hom.H_cl _ hc]
  apply InFilH.clear (he.map_tot _) (hc.map _)
  have h := hk ((X q).cl (eval q x))
  rw [← app_D, Cx.Hom.H_cl _ (he.cycle hc),
    cl_eq_zero ((he.cycle hc).map _)] at h
  exact h

lemma kernel (f : T.Hom T) {r k : ℕ} (lo : ∀ q, (X q).IsGE 0)
    (h : ∀ q, 1 ≤ q → q ≤ r → Killed ((f.app q).H (vdeg r q)) k)
    {x} (hx : T.π.H r x = 0) :
    tdif (f.tot.H r) (r*k) x = 0 := by
  have (j : ℕ) (hj : j ≤ r) : InFilH (j+1) (tdif (f.tot.H r) (j*k) x) := by
    induction j with
    | zero => rw [zero_mul]; exact InFilH.one hx
    | succ j ih =>
      rw [Nat.succ_mul, tdif_add]
      exact step f (h _ (by omega) hj) (ih (by omega))
  exact (this r le_rfl).eq_zero (fun q e => (lo q).H _ (by unfold vdeg; omega))

end Filtration

open AlgebraicGeometry SFT CategoryTheory Limits Filter

variable {X Y : Scheme.{0}}

namespace Action

structure Step (A : SFT X) where
  base : X ⟶ X
  obj : A.X ⟶ A.X
  w : obj ≫ A.π = A.π ≫ base

variable {A : SFT X} (e : Step A)

def step (d : ℕ) : (A.power d).X ⟶ (A.power d).X :=
  powerLiftHom ((A.power d).π ≫ e.base)
    (fun j => (A.powerProj j).hom ≫ e.obj) (by
      intro j; rw [Category.assoc, e.w, SFT.Hom.over_assoc])

@[reassoc]
lemma step_proj {d} (j : Fin d) :
    step e d ≫ (A.powerProj j).hom = (A.powerProj j).hom ≫ e.obj :=
  powerLiftHom_proj ..

@[reassoc]
lemma step_over (d) : step e d ≫ (A.power d).π = (A.power d).π ≫ e.base :=
  powerLiftHom_over ..

lemma drop_step {d} (j : Fin (d+1)) :
    step e (d+1) ≫ (A.dropPower j).hom = (A.dropPower j).hom ≫ step e d := by
  refine power_hom_ext (by simp [step_over]) (fun i => ?_)
  simp [step_proj]

def endo (n : ℕ) : (Et.cech A (ZMod n)).Hom (Et.cech A (ZMod n)) where
  app q := Et.pull _ (step e (q+1))
  comm := by
    intros; simp [Et.cech_face, ← Et.pull_comp, drop_step]

lemma kernel [EtCechDescent.{0}] [IsProper A.π] [Surjective A.π]
    {r n k : ℕ} [NeZero n]
    (h : ∀ q, 1 ≤ q → q ≤ r →
      Killed ((Et.pull (ZMod n) (step e (q+1))).H (Cx.Tower.vdeg r q)) k)
    {x} (hx : (Et.pull (ZMod n) A.π).H r x = 0) :
    tdif ((Et.pull (ZMod n) e.base).H r) (r*k) x = 0 := by
  let F := Et.toCech A (ZMod n)
  have hF : F.Qiso := EtCechDescent.proper _ (by
    exact fun x => isOfFinAddOrder_of_finite x)
  have comm : F.comp (Et.pull _ e.base) = (endo e n).tot.comp F := by
    apply Cx.Semi.map_aug
    change _ = (Et.pull _ (step e 1)).comp _
    rw [← Et.pull_comp, ← Et.pull_comp, step_over]
  apply (hF r).1
  rw [tdif_nat _ (Cx_comm comm _), map_zero]
  refine Filtration.kernel (endo e n).tower
    (fun _ => (Et.coeff_isGE _ _).Rsections) h ?_
  have eq : (Et.cech A (ZMod n)).tower.π.comp F = Et.pull _ (A.power 1).π :=
    Cx.Tower.π_aug ..
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, eq,
    ← (A.powerProj (0 : Fin 1)).over, Et.pull_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, hx, map_zero]


-- As in Deep.PBC.ProperBC
variable {u : X ⟶ Y} {B : SFT Y} (c : Cart u A B)

def cartPower : (d : ℕ) → Cart u (A.power d) (B.power d)
  | 0 => Cart.base u
  | d+1 => c.prod (cartPower d)

lemma cart_comm {d} (i : Fin d) :
    (cartPower c d).Comm c (A.powerProj i) (B.powerProj i) := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.cases (c.comm_fst _) (fun j => ?_) i
    exact (c.comm_snd _).comp (ih j)

/-- Equivariance of the base-change map on a fiber power. -/
lemma cart_step {d} (v : Y ⟶ Y) (s : B.X ⟶ B.X)
    (t : (B.power d).X ⟶ (B.power d).X)
    (hv : e.base ≫ u = u ≫ v)
    (hs : e.obj ≫ c.hom = c.hom ≫ s)
    (ht : t ≫ (B.power d).π = (B.power d).π ≫ v)
    (hp : ∀ j : Fin d, t ≫ (B.powerProj j).hom = (B.powerProj j).hom ≫ s) :
    step e d ≫ (cartPower c d).hom = (cartPower c d).hom ≫ t := by
  refine power_hom_ext ?_ (fun j => ?_)
  · rw [Category.assoc, Category.assoc, ht, ← Category.assoc (cartPower c d).hom,
      (cartPower c d).pb.w, step_over_assoc, hv, Category.assoc]
  · rw [Category.assoc, Category.assoc, hp, ← Category.assoc (cartPower c d).hom,
      ← (cart_comm c j).eq, step_proj_assoc, hs, Category.assoc]

end Action

lemma transfer {Z W W' : Scheme.{0}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : W' ⟶ X} {b' : W' ⟶ Y}
    {s : W ⟶ W} {s' : W' ⟶ W'} {v : X ⟶ X} {t : Y ⟶ Y}
    (p : IsPullback a b f g) (p' : IsPullback a' b' f g)
    (ha : s ≫ a = a ≫ v) (hb : s ≫ b = b ≫ t)
    (ha' : s' ≫ a' = a' ≫ v) (hb' : s' ≫ b' = b' ≫ t)
    {i : ℤ} {k n : ℕ} (h : Killed ((Et.pull (ZMod n) s').H i) k) :
    Killed ((Et.pull (ZMod n) s).H i) k := by
  obtain ⟨u,ua,ub⟩ := p'.exists_lift a b p.w
  obtain ⟨r,ra,rb⟩ := p.exists_lift a' b' p'.w
  have ur : u ≫ r = 𝟙 W := p.hom_ext (by simp [ra,ua]) (by simp [rb,ub])
  have e : s ≫ u = u ≫ s' :=
    p'.hom_ext (by rw [Category.assoc, Category.assoc, ua, ha', ← Category.assoc, ua, ha])
      (by rw [Category.assoc, Category.assoc, ub, hb', ← Category.assoc, ub, hb])
  refine h.of_surjective ((Et.pull _ u).H i) (fun x => ⟨(Et.pull _ r).H i x, ?_⟩)
    (Cx_comm (by rw [← Et.pull_comp, ← Et.pull_comp, e]) _)
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Et.pull_comp,
    ur, Et.pull_id, Cx.Hom.id_H]
  rfl

namespace Setup

variable {B : Scheme.{0}} {S : Setup B} {p : X ⟶ B} {g : S.G} {x : X.GeomPt}
  {c : S.Probe p g x}

namespace Rel

variable {A : SFT X} (R : Rel c A.π)

abbrev toModel := Gen.j _ ≫ R.a

lemma square :
    IsPullback R.toModel (Gen.map R.b) A.π (Gen.j _ ≫ x.locMap) :=
  (Gen.pb R.b).flip.paste_horiz R.pb

lemma comm_model :
    Gen.map R.τ ≫ R.toModel = R.toModel ≫ S.act (A.π ≫ p) g := by
  simp [toModel,R.ca]

lemma comm_gen :
    Gen.map R.τ ≫ Gen.map R.b = Gen.map R.b ≫ Gen.map c.τ := by
  rw [← Gen.map_comp, ← Gen.map_comp, R.cb]

abbrev generic : SFT (Gen x.loc) where
  X := Gen R.obj
  π := Gen.map R.b
  sft := MorphismProperty.of_isPullback (P := @IsSFT) R.square inferInstance

def cart : Cart (Gen.j _ ≫ x.locMap) R.generic A := ⟨_,R.square⟩

def step : Action.Step R.generic := ⟨Gen.map c.τ,Gen.map R.τ,R.comm_gen⟩

lemma transfer_step {d k} (R' : Rel c (A.power d).π)
    {i : ℤ} (h : Good (S.n g) i k R'.τ)
    (hπ : S.act ((A.power d).π ≫ p) g ≫ (A.power d).π =
      (A.power d).π ≫ S.act p g)
    (hp : ∀ j : Fin d, S.act ((A.power d).π ≫ p) g ≫ (A.powerProj j).hom =
      (A.powerProj j).hom ≫ S.act (A.π ≫ p) g) :
    Killed ((Et.pull (ZMod (S.n g)) (Action.step R.step d)).H i) k := by
  have e : R.step.base ≫ Gen.j _ ≫ x.locMap =
      (Gen.j _ ≫ x.locMap) ≫ S.act p g := by
    change Gen.map c.τ ≫ _ = _
    rw [Gen.map_j_assoc, c.comm, Category.assoc]
  exact transfer (Action.cartPower R.cart d).pb R'.square
    (Action.cart_step R.step R.cart _ _ _ e R.comm_model hπ hp)
    (Action.step_over R.step d) R'.comm_model R'.comm_gen h

end Rel

/-- Every point hit after passing to the generic locus. -/
@[expose] public def Covers (f : Y ⟶ X) : Prop :=
  ∀ z : Gen X, Gen.j X z ∈ Set.range f

lemma Rel.surj {A : SFT X} (R : Rel c A.π) (h : Covers A.π) :
    Surjective R.generic.π := by
  constructor
  intro z
  obtain ⟨a,_,ha⟩ := R.square.exists_lift _ _ (pullback.condition
    (f := A.π) (g := Gen.j _ ≫ x.locMap))
  obtain ⟨w,hw⟩ : z ∈ Set.range (pullback.snd A.π (Gen.j _ ≫ x.locMap)) := by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, ← Gen.map_j]
    exact h _
  exact ⟨a w, by
    change (a ≫ Gen.map R.b) w = _
    rw [ha,hw]⟩

lemma power_prop (P : MorphismProperty Scheme.{0}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (A : SFT X) (h : P A.π) (d : ℕ) :
    P (A.power d).π := by
  induction d with
  | zero => exact P.id_mem X
  | succ d ih =>
    rw [SFT.power_succ, ← (A.snd (A.power d)).over]
    exact P.comp_mem _ _ (P.of_isPullback (A.prod_pb _) h) ih

variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]

variable {r : ℕ} [IsFP p]

def ColumnBound (p : X ⟶ B) (A : SFT X) (g : S.G) (i : ℤ) (d k : ℕ) : Prop :=
  ∀ ⦃x⦄ (c : S.Probe p g x) (R : Rel c A.π),
    Killed ((Et.pull (ZMod (S.n g)) (Action.step R.step d)).H i) k

lemma column (low : S.Low r) (A : SFT X) [IsProper A.π] [IsFP A.π] {i : ℤ}
    (hi : i < r) (d : ℕ) :
    ∃ k, ∀ᶠ g in S.lim, ColumnBound p A g i d k := by
  have : IsFP (A.power d).π := power_prop (@IsFP) A inferInstance _
  have : IsProper (A.power d).π := power_prop (@IsProper) A inferInstance _
  let π := (A.power d).π
  let q := π ≫ p
  obtain ⟨k,hk⟩ := low.below q
  have e (j : Fin d) : (A.powerProj j).hom ≫ A.π ≫ p = q := by simp [q,π]
  refine ⟨k + r*k, ?_⟩
  filter_upwards [hk,S.eventually_stable q,
    S.motion.comm q p π rfl,
    eventually_all.mpr (fun j => S.motion.comm q _ _ (e j))]
    with g hb hs hπ hp
  intro x c R
  let R' := c.rel hπ
  exact R.transfer_step R' (R'.good_fin hs hb _ hi) hπ hp

variable [EtCechDescent.{0}]

lemma descend (low : S.Low r) (A : SFT X) [IsProper A.π] [IsFP A.π]
    (ha : Covers A.π) (h : S.NiceMap p A.π r) :
    S.NiceDegree p r := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨k,hk⟩ := low.below (A.π ≫ p)
  obtain ⟨m,hm⟩ := finite_bound
    (P := fun (j : Fin r) m g =>
      ColumnBound p A g (Cx.Tower.vdeg r (j+1 : ℕ)) (j+1+1 : ℕ) m)
    (fun j => column low A (by unfold Cx.Tower.vdeg; omega) _)
  refine ⟨l + r*k + r*m, ?_⟩
  filter_upwards [hl,hk,hm,S.eventually_stable (A.π ≫ p),
    S.motion.comm (A.π ≫ p) p A.π rfl] with g hi hb hc hs he
  intro x hx e z
  let c : S.Probe p g x := ⟨hx,e⟩
  let R : Rel c A.π := c.rel he
  have : Surjective R.generic.π := R.surj ha
  have : IsProper R.generic.π :=
    MorphismProperty.of_isPullback (P := @IsProper) R.square inferInstance
  rw [tdif_add]
  refine Action.kernel R.step ?_ (R.image hs hb hi z)
  rintro (_|j) h₁ h₂
  · omega
  obtain ⟨_,e,hj⟩ := hc ⟨j,h₂⟩
  exact (hj c R).mono e

public theorem descent (low : S.Low r) (f : Y ⟶ X) [IsProper f] [IsFP f]
    (hf : Covers f) (h : S.NiceMap p f r) :
    S.NiceDegree p r := by
  let A : SFT X := { X := Y, π := f, sft := .mk }
  have : IsProper A.π := ‹IsProper f›
  have : IsFP A.π := ‹IsFP f›
  exact descend low A hf h

end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
