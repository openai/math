module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Basic
import OAI.NumberTheory.Transcendence.Geo.QC.TwistAction
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Interpolation in families

Call a line bundle on our fixed X interpolating on a tuple of points
if evaluation there is bijective and all higher cohomology vanishes.
We use this also after extension to an affine base. The main theorem
is openness. First prove openness for vanishing of higher cohomology,
by descending induction with derived base change and Nakayama.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
  {T : Base k} {a : Sp A ⟶ Sp k} {b : Sp B ⟶ Sp k}
  {K : Type} [Field K] {s : Sp K ⟶ Sp k}

/-- Line bundle has no cohomology above j. -/
def Bound (L : Y.Line) (j : ℤ) : Prop :=
  ∀ i > j, Subsingleton (L.toMod.H i)

namespace Bound
variable {L : Y.Line} {M : Z.Line}
  {p : Y ⟶ Sp A} [IsProjective p] [Flat p] {q : Z ⟶ Sp B} {σ : A →+* B}

theorem mono {i j} (h : Bound L i) (e : i ≤ j) : Bound L j :=
  fun _ e' => h _ (e.trans_lt e')

theorem bc {i} (h : Bound L i) {f : Z ⟶ Y} (hp : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) :
    letI := L.toMod.scalar p.spSections
    letI := M.toMod.scalar q.spSections
    IsBC σ ((f.map𝒪.mapLineOfEq e).H i) := by
  let := L.toMod.scalar p.spSections
  let := M.toMod.scalar q.spSections
  have := IsProjective.isProper p
  have := (quasiCompact_iff_compactSpace p).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated p
  have h₀ := (QC.cohRBC hp).single (f.map𝒪.mapLineOfEq e)
    ⟨L.qc, Or.inr (L.vb.flatOver p)⟩ (f.map𝒪.isBC_mapLineOfEq e) 0
  refine Cx.Hom.RBC.isBC h₀ i (.inr fun j hj => ?_)
  have := h j hj
  change Module.Flat A (L.toMod.H j)
  infer_instance

theorem sections (h : Bound L 0) {f : Z ⟶ Y} (hp : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) :
    IsBC σ (S.pull (p:=p) (q:=q) f e) :=
  letI := L.toMod.scalar p.spSections
  letI := M.toMod.scalar q.spSections
  letI := Module.compHom L.toMod.Sections p.spSections
  letI := Module.compHom M.toMod.Sections q.spSections
  (IsBC.iff_equiv_square (L.toMod.hZeroLinear p.spSections) (M.toMod.hZeroLinear q.spSections)
    (fun x => ((f.map𝒪.mapLineOfEq e).H_hZero x).symm)).mpr (h.bc hp e)

theorem pull {i} (h : Bound L i) {f : Z ⟶ Y} (hp : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) : Bound M i := by
  intro j hj
  let := L.toMod.scalar p.spSections
  let := M.toMod.scalar q.spSections
  exact Linear.vanishes ((h.mono hj.le).bc hp e) (x:=1)
    (fun _ => (h j hj).elim ..) (isUnit_one.map _)

theorem affine [IsAffine Y] : Bound L 0 := L.qc.acyclic

omit [Flat p] in
theorem some (L : Y.Line) [QC.CohFinite.{0}] [IsNoetherianRing A]
    (p : Y ⟶ Sp A) [IsProjective p] : ∃ i, Bound L i :=
  letI := L.toMod.scalar p.spSections
  (QC.CohFinite.projective p L.fp).above

theorem iso {i} (h : Bound L i) {L' : Y.Line} (e : L.Isomorphic L') : Bound L' i := by
  obtain ⟨g⟩ := LineBundle.isomorphic_iff_equiv.mp e
  intro j hj
  have := h j hj
  exact (g.bijective_toHom_H j).2.subsingleton

def Killed (p : Y ⟶ Sp A) (L : Y.Line) (i : ℤ) (x : A) : Prop :=
  letI := L.toMod.scalar p.spSections
  ∀ m : L.toMod.H i, x • m = 0

theorem killed [QC.CohFinite.{0}] [IsNoetherianRing A]
    {q : Z ⟶ Sp K} {σ : A →+* K} {i} (h : Bound L i)
    {f : Z ⟶ Y} (hp : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) (hz : Subsingleton (M.toMod.H i)) :
    ∃ x, σ x ≠ 0 ∧ Killed p L i x :=
  letI := L.toMod.scalar p.spSections
  letI := M.toMod.scalar q.spSections
  have : Module.Finite A (L.toMod.H i) :=
    QC.FiniteFor.finite_H (QC.CohFinite.projective p) L.fp i
  Linear.killed (h.bc hp e) hz

theorem step {i} (h : Bound L i) {f : Z ⟶ Y} (hp : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) {x} (hx : Killed p L i x) (hu : IsUnit (σ x)) :
    Bound M (i-1) := by
  intro j hj
  rcases lt_or_eq_of_le (show i ≤ j by omega) with hlt | he
  · exact h.pull hp e j hlt
  · subst j
    let := L.toMod.scalar p.spSections
    let := M.toMod.scalar q.spSections
    exact Linear.vanishes (h.bc hp e) hx hu

end Bound

variable {X : SchFT k}

/-- Evaluation test on a tuple. -/
def Evaluates {ι : Type} (y : ι → Point X) (L : (prod X T).Line) : Prop :=
  ∀ v : ι → T.left.Raw, (∀ i, ((sec (y i) T).lineMap L).Reg (v i)) →
    ∃! w, L.Reg w ∧ ∀ i, (sec (y i) T).rawMap w = v i

def Interpolates {ι : Type} (y : ι → Point X) (L : (prod X T).Line) : Prop :=
  Bound L 0 ∧ Evaluates y L

variable {ι : Type} {y : ι → Point X} {L : (prod X T).Line}

theorem scale_reg (u : Y.Rawˣ) {L : Y.Line} {v : Y.Raw} (h : L.Reg v) :
    (Y.principalLine u * L).Reg (u.val * v) :=
  LineBundle.reg_principal_mul.mpr h

theorem unscale_reg (u : Y.Rawˣ) {L : Y.Line} {v : Y.Raw} (h : (Y.principalLine u * L).Reg v) :
    L.Reg ((u⁻¹).val * v) := by
  simpa using scale_reg u⁻¹ h

theorem Evaluates.iso (h : Evaluates y L) {L' : (prod X T).Line}
    (e : L.Isomorphic L') : Evaluates y L' := by
  obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp e
  intro v hv
  let r i := (sec (y i) T).rawMap
  replace hv i : ((sec (y i) T).lineMap L).Reg (r i (u⁻¹).val * v i) := by
    have w := hv i
    rw [map_mul, Scheme.Hom.lineMap_principalLine] at w
    exact unscale_reg _ w
  obtain ⟨s,⟨hs,vs⟩,us⟩ := h _ hv
  refine ⟨_, ⟨scale_reg _ hs, fun i => ?_⟩, ?_⟩
  · dsimp [r] at vs
    rw [map_mul, vs, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · rintro w ⟨hw,vw⟩
    rw [← us _ ⟨unscale_reg u hw, fun i => by rw [map_mul,vw]⟩]
    exact (Units.mul_inv_cancel_left _ _).symm

theorem Interpolates.iso (h : Interpolates y L) {L' : (prod X T).Line}
    (e : L.Isomorphic L') : Interpolates y L' := ⟨h.1.iso e,h.2.iso e⟩

section Ev
variable {N : (prod X (base a)).Line} {M : (prod X (base b)).Line}

abbrev Values (y : ι → Point X) (N : (prod X (base a)).Line) :=
  ∀ i, S (𝟙 (Sp A)) ((sec (y i) (base a)).lineMap N)

def eval (y : ι → Point X) (N : (prod X (base a)).Line) :
    S (snd X (base a)) N →ₗ[A] Values y N :=
  LinearMap.pi fun i => S.pullLinear _ (sec_snd (y i)) rfl

theorem raw_eval (s : S (snd X (base a)) N) (i) :
    S.raw (eval y N s i) = (sec (y i) (base a)).rawMap (S.raw s) := rfl

theorem eval_iff : Evaluates y N ↔ Function.Bijective (eval y N) := by
  constructor
  · intro h
    constructor
    · intro s t e
      apply S.ext
      apply (h _ (fun i => S.reg (eval y N t i))).unique
      · exact ⟨s.reg, fun i => by rw [← e, raw_eval]⟩
      · exact ⟨t.reg, fun i => rfl⟩
    · intro v
      obtain ⟨w,⟨hw,vw⟩,_⟩ := h _ (fun i => S.reg (v i))
      exact ⟨S.mk w hw, funext fun i => S.ext (vw i)⟩
  · intro h v hv
    obtain ⟨s,hs⟩ := h.2 (fun i => S.mk _ (hv i))
    refine ⟨S.raw s, ⟨s.reg, ?_⟩, ?_⟩
    · intro i; rw [← raw_eval (y:=y) s i, hs,S.raw_mk]
    · rintro w ⟨hw,vw⟩
      have : S.mk _ hw = s := h.1 (by rw [hs]; exact funext fun i => S.ext (vw i))
      exact congrArg S.raw this

variable (f : base b ⟶ base a) (e : (act X f).lineMap N = M)

theorem act_pb_coeff : IsPullback (act X f) (snd X (base b)) (snd X (base a))
    (Sp.map (coeff f)) :=
  (Sp.map_pre f.left).symm ▸ act_pb X f

theorem line_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (L) :
    (f ≫ g).lineMap L = f.lineMap (g.lineMap L) := by
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]

theorem raw_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (s) :
    (f ≫ g).rawMap s = f.rawMap (g.rawMap s) := by
  rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply]

include e
theorem sec_line (z : Point X) :
    f.left.lineMap ((sec z _).lineMap N) = (sec z _).lineMap M := by
  rw [← line_comp, ← sec_act, line_comp, e]

def valuesPull (y : ι → Point X) (v : Values y N) : Values y M :=
  fun i => S.pull _ (sec_line f e (y i)) (v i)

theorem eval_pull (s : S (snd X (base a)) N) :
    eval y M (S.pull _ e s) = valuesPull f e y (eval y N s) :=
  funext fun i => S.ext (by rw [raw_eval, S.raw_pull, valuesPull, S.raw_pull, raw_eval,
    ← raw_comp, ← raw_comp, sec_act])

variable [Finite ι]

theorem values_bc : IsBC (coeff f) (valuesPull f e y) :=
  IsBC.pi (fun i => Bound.sections Bound.affine
    (.of_vert_isIso ⟨by rw [Sp.map_pre, Category.comp_id, Category.id_comp]⟩) (sec_line f e (y i)))

variable [Smooth X.π] [IsProjective X.π]

theorem Interpolates.pull (h : Interpolates y N) : Interpolates y M :=
  ⟨h.1.pull (act_pb_coeff f) e, eval_iff.mpr <|
    Linear.bijective_map (h.1.sections (act_pb_coeff f) e) (values_bc f e)
      (eval_pull f e) (eval_iff.mp h.2)⟩

end Ev

variable {U V : Base k}

theorem line_trans {g : U ⟶ T} {f : V ⟶ U} {i : V ⟶ T} (h : f ≫ g = i)
    (L : (prod X T).Line) :
    (act X f).lineMap ((act X g).lineMap L) = (act X i).lineMap L := by
  rw [← h,act_comp,line_comp]

section Shrink
open Filter
variable [QC.CohFinite.{0}] [IsLocallyNoetherian T.left] [Smooth X.π] [IsProjective X.π]

theorem Bound.shrink_some (L : (prod X T).Line) (x : T.left) :
    ∃ i, ∀ᶠ n : Nbd T x in atTop, Bound ((act X n.j).lineMap L) i := by
  obtain ⟨n⟩ := (inferInstance : Nonempty (Nbd T x))
  obtain ⟨i,h⟩ := Bound.some ((act X n.j).lineMap L) (snd X _)
  refine ⟨i, ?_⟩
  filter_upwards [n.eventually_lift] with m hm
  obtain ⟨f,e⟩ := hm
  exact h.pull (act_pb_coeff f) (line_trans e L)

variable {t : base s ⟶ T}

theorem Bound.shrink_aux {i : ℤ} (n : Nbd T (center t))
    (hb : Bound ((act X n.j).lineMap L) i)
    (h : Subsingleton (((act X t).lineMap L).toMod.H i)) :
    ∀ᶠ m : Nbd T (center t) in atTop, Bound ((act X m.j).lineMap L) (i-1) := by
  obtain ⟨g,e⟩ := n.liftPt
  obtain ⟨x,hx,hn⟩ := hb.killed (act_pb_coeff g) (line_trans e L) h
  filter_upwards [n.shrink_basic g e x hx] with m hm
  obtain ⟨f,b,hx⟩ := hm
  exact hb.step (act_pb_coeff f) (line_trans b L) hn hx

theorem Bound.shrink {i} (h : Bound ((act X t).lineMap L) i) :
    ∀ᶠ m : Nbd T (center t) in atTop, Bound ((act X m.j).lineMap L) i := by
  obtain ⟨j,hj⟩ := shrink_some L (center t)
  rcases le_total j i with e | e
  · exact hj.mono fun _ hb => hb.mono e
  obtain ⟨c, ec⟩ := Int.le.dest e
  induction c generalizing i with
  | zero =>
    exact hj.mono fun _ hb => hb.mono (by omega)
  | succ c ih =>
    obtain ⟨n,hn⟩ := ih (i:=i+1) (h.mono (by omega)) (by omega) (by omega) |>.exists
    simpa using shrink_aux n hn (h _ (by omega))

theorem Interpolates.shrink [Finite ι] (h : Interpolates y ((act X t).lineMap L)) :
    ∀ᶠ m : Nbd T (center t) in atTop, Interpolates y ((act X m.j).lineMap L) := by
  obtain ⟨n,hn⟩ := h.1.shrink.exists
  obtain ⟨g,e⟩ := n.liftPt
  have : Module.Projective n.R (Values y ((act X n.j).lineMap L)) :=
    letI := Fintype.ofFinite ι
    .of_equiv (DirectSum.linearEquivFunOnFintype _ _ _)
  obtain ⟨x,hx,ha⟩ := Linear.isIsoAfter
    (hn.sections (act_pb_coeff g) (line_trans e L)) (values_bc g (line_trans e L))
    (eval_pull g (line_trans e L)) (eval_iff.mp h.2)
  filter_upwards [n.shrink_basic g e x hx] with m hm
  obtain ⟨f,b,hx⟩ := hm
  exact ⟨hn.pull (act_pb_coeff f) (line_trans b L), eval_iff.mpr <|
    ha.bijective (hn.sections (act_pb_coeff f) (line_trans b L))
      (values_bc f (line_trans b L)) (eval_pull f (line_trans b L)) hx⟩
end Shrink

/-! ### Constant families -/

theorem single_reg [Subsingleton Y] (L : Y.Line) (s : Y.Raw) : L.Reg s := by
  intro x
  obtain ⟨t,h,e⟩ := L.toMod.exists_regAt (s x)
  have : t = s := funext fun y => (Subsingleton.elim y x).symm ▸ e
  exact this ▸ h

theorem single [Subsingleton Y] (L : Y.Line) : L = 1 :=
  LineBundle.ext (fun x _ => iff_of_true (single_reg _ _ x) (single_reg _ _ x))

def toStar (T : Base k) : T ⟶ star k := Over.homMk T.hom (Category.comp_id _)

theorem toStar_uniq (f : T ⟶ star k) : f = toStar T := by
  ext : 1; exact (Category.comp_id _).symm.trans (Over.w f)

theorem comp_toStar (f : U ⟶ T) : f ≫ toStar T = toStar U := toStar_uniq _

abbrev Fiber (X : SchFT k) := prod X (star k)

def constant (L : (Fiber X).Line) (T : Base k) : (prod X T).Line :=
  (act X (toStar T)).lineMap L

@[simp] theorem pull_constant (f : U ⟶ T) (L : (Fiber X).Line) :
    (act X f).lineMap (constant L T) = constant L U :=
  line_trans (comp_toStar f) L

@[simp] theorem constant_star (L : (Fiber X).Line) : constant L (star k) = L := by
  rw [constant, ← toStar_uniq (𝟙 (star k)), act_id, Scheme.Hom.id_lineMap]
  rfl

@[simp] theorem constant_sec (L : (Fiber X).Line) (z : Point X) :
    (sec z T).lineMap (constant L T) = 1 := by
  rw [constant, ← line_comp, sec_act, line_comp]
  rw [single ((sec z _).lineMap L), map_one]

theorem coeff_flat (f : base a ⟶ star k) : (coeff f).Flat :=
  letI := (coeff f).toAlgebra
  inferInstanceAs (Module.Flat k A)

theorem Evaluates.constant [Finite ι] {N : (Fiber X).Line} (h : Evaluates y N) :
    Evaluates y (Moduli.constant N (base a)) :=
  eval_iff.mpr <| Linear.bijective_map
    (S.pull_flat _ (coeff_flat _) (act_pb_coeff (toStar _)) rfl)
    (values_bc (toStar _) rfl)
    (eval_pull _ rfl) (eval_iff.mp h)

theorem rational [IsAlgClosed k] [LocallyOfFiniteType T.hom]
    {W : Set T.left} (h : IsLocallyClosed W) (hne : W.Nonempty) :
    ∃ z : star k ⟶ T, center z ∈ W := by
  have := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hne h
  exact ⟨Over.homMk _ (pointOfClosedPoint_comp T.hom x hc),
    show pointOfClosedPoint T.hom x hc default ∈ W by
      erw [pointOfClosedPoint_apply]
      exact hx⟩

theorem sec_hits [IsAlgClosed k] {W : Set (Fiber X)} (h : IsOpen W) (hne : W.Nonempty) :
    ∃ z : Point X, sec z (star k) default ∈ W := by
  let S := base (snd X (star k))
  obtain ⟨r,hr⟩ := rational (T:=S) h.isLocallyClosed hne
  let z : Point X := Over.homMk (r.left ≫ fst X (star k)) (by
    rw [Category.assoc, pullback.condition]
    exact (Category.assoc ..).symm.trans (by rw [show r.left ≫ snd X _ = _ from Over.w r]; exact Category.id_comp _))
  have : sec z (star k) = r.left :=
    pullback.hom_ext ((sec_fst z).trans (Category.id_comp _))
      ((sec_snd z).trans (Over.w r).symm)
  exact ⟨z, by rw [this]; exact hr⟩

theorem unit_nonempty [IsIntegral Y] {s : Y.Raw} {N : Y.Line}
    (hs : N.Reg s) (hne : s ≠ 0) : (Y.unitOpen s : Set Y).Nonempty := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  obtain ⟨u,hu⟩ := N.exists_frame' x
  have hr : Y.RegAt x ((u⁻¹).val * s) := (Scheme.regAt_𝒪 _).mp (hu.frame_iff.mp (hs x))
  have := hr.mem_closure_unitOpen (mem_nonZeroDivisors_of_ne_zero
    (mul_ne_zero (IsUnit.ne_zero (show IsUnit ((u⁻¹).val x) from LineBundle.isUnit_apply (R:=Y.𝒪) _ _)) hx))
  rw [Scheme.unitOpen_mul] at this
  obtain ⟨y, -, hy⟩ := closure_nonempty_iff.mp ⟨x, this⟩
  exact ⟨y,hy⟩

/-- Unit section generates H⁰ over affine space. -/
def scalar (A : Type) [CommRing A] : A →ₗ[A] S (𝟙 (Sp A)) 1 :=
  LinearMap.toSpanSingleton _ _ (S.mk 1 (LineBundle.reg_one _))

theorem raw_scalar (x : A) : S.raw (scalar A x) = Sp.raw x := by
  rw [scalar, LinearMap.toSpanSingleton_apply, S.raw_smul,S.raw_mk,mul_one,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  rfl

theorem sp_reg (x : A) : (1 : (Sp A).Line).Reg (Sp.raw x) :=
  raw_scalar x ▸ (scalar A x).reg

theorem scalar_bij : Function.Bijective (scalar A) := by
  constructor
  · intro x y h
    exact Sp.raw_injective (by rw [← raw_scalar, h, raw_scalar])
  · intro s
    obtain ⟨x,hx⟩ := Sp.exists_raw (S.raw s)
      (fun i _ => (Scheme.regAt_𝒪 _).mp (s.reg i))
    exact ⟨x, S.ext ((raw_scalar x).trans hx)⟩

section Sample

theorem sample_linear {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {Y : Type} (f : Y → Module.Dual k V) (h : ∀ v, (∀ y, f y v = 0) → v = 0) :
    ∃ (ι : Type) (_ : Finite ι) (P : ι → Y), Function.Bijective (LinearMap.pi (f ∘ P)) := by
  have hspan : Submodule.span k (Set.range f) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff]
    refine le_bot_iff.mp fun φ hφ => ?_
    obtain ⟨v,rfl⟩ := (Module.evalEquiv k V).surjective φ
    have : v = 0 := h _ fun y => (Submodule.mem_dualAnnihilator _).mp hφ _
      (Submodule.subset_span (Set.mem_range_self _))
    rw [this, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨B,hf,hB,hi⟩ := exists_linearIndependent k (Set.range f)
  let b := Module.Basis.mk hi (by rw [Subtype.range_val,hB,hspan])
  have : ∀ i, b i ∈ Set.range f := fun i => by
    rw [show b i = i.val from Module.Basis.mk_apply ..]
    exact hf i.property
  choose p hp using this
  refine ⟨_, Module.Finite.finite_basis b, p, ?_⟩
  have e : ∀ v, b.constr k (LinearMap.pi (f ∘ p) v) = Module.evalEquiv k V v :=
    fun v => b.ext fun i => by
      rw [Module.Basis.constr_basis, LinearMap.pi_apply, Function.comp_apply, hp]; rfl
  exact ((b.constr k).bijective.of_comp_iff' (LinearMap.pi (f ∘ p))).mp
    ((congrArg Function.Bijective (funext e)).mpr (Module.evalEquiv k V).bijective)

abbrev Space (N : (Fiber X).Line) := S (snd X (star k)) N

def atPoint (N : (Fiber X).Line) (z : Point X) : Space N →ₗ[k] k :=
  (LinearEquiv.ofBijective _ scalar_bij).symm.toLinearMap.comp
    (S.pullLinear _ (sec_snd z) (single _))

theorem raw_atPoint {N : (Fiber X).Line} (z : Point X) (s : Space N) :
    Sp.raw (atPoint N z s) = (sec z (star k)).rawMap (S.raw s) := by
  have e : scalar k (atPoint N z s) = S.pullLinear _ (sec_snd z) (single _) s :=
    (LinearEquiv.ofBijective _ scalar_bij).apply_symm_apply _
  rw [← raw_scalar, e]
  rfl

theorem Evaluates.of_bijective {N : (Fiber X).Line}
    (h : Function.Bijective (LinearMap.pi (atPoint N ∘ y))) : Evaluates y N := by
  intro v _
  have hv' (i) : ∃ x, Sp.raw x = v i := Sp.exists_raw _
    (fun j _ => (Scheme.regAt_𝒪 _).mp (single_reg 1 (v i) j))
  choose c hc using hv'
  obtain ⟨s,hs⟩ := h.2 c
  refine ⟨S.raw s, ⟨s.reg, fun i => ?_⟩, ?_⟩
  · rw [← raw_atPoint, show atPoint N (y i) s = c i from congrFun hs i, hc]
  · rintro w ⟨hw,vw⟩
    have : S.mk w hw = s := by
      apply h.1; rw [hs]
      exact funext fun i => Sp.raw_injective (by
        rw [LinearMap.pi_apply, Function.comp_apply, raw_atPoint, S.raw_mk,vw,hc])
    exact congrArg S.raw this

variable [IsIntegral (Fiber X)] [IsAlgClosed k]
theorem atPoint_ext (N : (Fiber X).Line)
    (s : Space N) (h : ∀ z, atPoint N z s = 0) : s = 0 := by
  apply S.ext; rw [map_zero]
  by_contra hne
  obtain ⟨z,hz⟩ := sec_hits (TopologicalSpace.Opens.isOpen _)
    (unit_nonempty s.reg hne)
  have : IsUnit _ := ((sec z (star k)).isUnit_rawMap _ _).mpr
    (s.reg.mem_unitOpen.mp hz)
  rw [← raw_atPoint, h, map_zero] at this
  exact this.ne_zero rfl

theorem sample [QC.CohFinite.{0}] [IsProjective X.π] (N : (Fiber X).Line) :
    ∃ (ι : Type) (_ : Finite ι) (y : ι → Point X),
      Function.Bijective (LinearMap.pi (atPoint N ∘ y)) :=
  sample_linear _ (atPoint_ext N)

end Sample

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
