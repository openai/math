module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand.Extension

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.IdealBC
import Mathlib.LinearAlgebra.TensorProduct.Pi
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules

import OAI.NumberTheory.Langlands.FundamentalCurve.Game.DoubleOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance

/-! # The soft order modules

At any test, the module is given by a canonical presentation (bracket
module of the strand) involving only the values of the ideals there.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory Soft
open scoped NNReal

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {k : Type} [CommRing k] {D : Display k} {M : Marks X D}
  {T U V : D.Test} {a b : Pattern X}

/-- Height after subdividing in half n times. -/
def size (n : ℕ) : ℝ≥0 := (2 ^ n)⁻¹

theorem size_pos (n) : 0 < size n := by unfold size; positivity

theorem size_half (n) : size (n+1) + size (n+1) = size n := by
  unfold size
  rw [← two_mul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact two_ne_zero

namespace Law

variable (h : M.Law)

def strand (T : D.Test) (a : Pattern X) : Strand T.base.unop where
  val n := (M.ord (size n • a)).on T
  step n := by rw [← size_half n, Pattern.add_smul, h.add]; rfl
  directed n x y p q := by
    obtain ⟨_,u,p⟩ := h.envelope p
    obtain ⟨_,v,q⟩ := h.envelope q
    obtain ⟨_,w,r,s⟩ := u.inter v
    obtain ⟨_,z,k⟩ := h.sandwich T w
    exact ⟨_,z,k _ (h.anti r.le T p), k _ (h.anti s.le T q)⟩



theorem strand_apply (T a n) :
    h.strand T a n = (M.ord (size n • a)).on T := rfl

theorem strand0 (T a) : h.strand T a 0 = (M.ord a).on T := by
  rw [strand_apply, size, pow_zero, inv_one, one_smul]

theorem strand_add (T a b n) : h.strand T (a+b) n = h.strand T a n * h.strand T b n := by
  rw [strand_apply, smul_add, h.add]; rfl

theorem strand_anti (T) : Antitone (h.strand T) :=
  fun _ _ e _ => h.anti (Pattern.smul_mono le_rfl e) T

theorem base_change (a) (f : U ⟶ T) :
    Strand.Extension (h.strand T a) (h.strand U a) (coeff (baseMap f)) :=
  ⟨fun _ => (M.ord _).map f⟩

def res (a) (f : U ⟶ T) := (h.base_change a f).over.map

theorem agree {R S : Type} [CommRing R] [CommRing S]
    {A : Strand R} {B : Strand S} {f g} (p : A.Over B f) (q : A.Over B g) (v)
    (e : f = g) : p.map v = q.map v := by subst g; rfl

theorem res_id (a) (v) : h.res a (𝟙 T) v = v := by
  refine Eq.trans ?_ (Strand.Over.id v)
  unfold res
  apply agree; rw [baseMap_id]; rfl

theorem res_comp (a) (f : U ⟶ T) (g : V ⟶ U) (v) :
    h.res a (g ≫ f) v = h.res a g (h.res a f v) := by
  unfold res
  rw [Strand.Over.comp]
  apply agree; rw [baseMap_comp]; rfl



theorem range (T a) : (h.strand T a).aug.range = (M.ord a).on T := by
  rw [← h.strand0]
  refine Strand.range_aug fun x p => ?_
  rw [strand_apply, size, pow_zero, inv_one] at p
  obtain ⟨_,e,p⟩ := h.envelope p
  obtain ⟨t,ot,l⟩ := e.exists_gt_smul
  obtain ⟨m,r⟩ := exists_pow_lt_of_lt_one (tsub_pos_of_lt ot)
    (inv_lt_one_of_one_lt₀ one_lt_two)
  rw [inv_pow] at r
  have s : 1 + size m ≤ t := by
    rw [add_comm]; exact (le_tsub_iff_right ot.le).mp r.le
  have j := h.anti (Pattern.smul_mono s le_rfl) T (h.anti l.le T p)
  rw [Pattern.add_smul, one_smul, h.add] at j
  refine ⟨m+1,?_⟩
  rw [deg, pow_add, ← Strand.two_pow, pow_two, ← Strand.step, strand0]
  exact j

theorem full (r : M.Regular T) (a) : (h.strand T a).Full where
  regular _ := r _
  range := by rw [h.range, strand0]

theorem flat (c : M.Chart T) (U a) :
    Module.Flat U.base.unop (h.strand U a).Mod := by
  obtain ⟨f⟩ := c.reach U
  exact (h.base_change a f).flat (h.full c.regular a).regular.flat

theorem product (c : M.Chart T) (U a b) :
    Nonempty (Strand.Product (h.strand U a) (h.strand U b) (h.strand U (a+b))) := by
  obtain ⟨f⟩ := c.reach U
  have q := h.full c.regular
  obtain ⟨p⟩ := (q a).product (q b) (q (a+b)) (h.strand_add T a b)
  exact p.extend (h.base_change a f) (h.base_change b f) (h.base_change _ f)


theorem bigger {n x} (p : x ∈ h.strand T a n) :
    ∃ b, a.Envelope b ∧ x ∈ h.strand T b n := by
  rw [strand_apply] at p
  obtain ⟨c,e,p⟩ := h.envelope p
  have k := e.smul (inv_pos.mpr (size_pos n))
  rw [inv_smul_smul₀ (size_pos n).ne'] at k
  exact ⟨_,k, by rwa [strand_apply, smul_inv_smul₀ (size_pos n).ne']⟩

theorem envelope_union (T a) : Strand.Union
    (fun i : {b // Pattern.Envelope a b}ᵒᵈ => h.strand T i.ofDual.val)
    (h.strand T a) where
  le i := h.strand_anti T i.ofDual.property.le
  union p := by
    obtain ⟨_,e,p⟩ := h.bigger p
    exact ⟨OrderDual.toDual ⟨_,e⟩,p⟩
  dir i j := by
    obtain ⟨_,e,p,q⟩ := i.ofDual.property.inter j.ofDual.property
    exact ⟨OrderDual.toDual ⟨_,e⟩,p.le,q.le⟩
  mono _ _ e := h.strand_anti T e

theorem soft (T a) (s : ℝ≥0) : Strand.Union
    (fun t : (Set.Ioi s)ᵒᵈ => h.strand T (t.ofDual.val • a))
    (h.strand T (s • a)) where
  le t := h.strand_anti T (Pattern.smul_mono (le_of_lt t.ofDual.property) le_rfl)
  union p := by
    obtain ⟨_,e,p⟩ := h.bigger p
    obtain ⟨t,u,r⟩ := e.exists_gt_smul
    exact ⟨OrderDual.toDual ⟨_,u⟩, h.strand_anti T r.le _ p⟩
  dir i j := (le_total i j).elim (fun k => ⟨_,k,le_rfl⟩) (fun k => ⟨_,le_rfl,k⟩)
  mono _ _ e := h.strand_anti T (Pattern.smul_mono e le_rfl)


/-! ### Sheaf condition -/

@[implicit_reducible]
def modules (a : Pattern X) : D.Testᵒᵖ ⥤ Type where
  obj T := (h.strand T.unop a).Mod
  map f := ↾(h.res a f.unop)
  map_id _ := by ext v; exact h.res_id a v
  map_comp f g := by ext v; exact h.res_comp a _ _ _

open TensorProduct



local notation:max "R" T:max => (Opposite.unop (Display.Test.base T) : CommAlgCat _)
local notation:max "N" T:max => Strand.Mod (strand h T a)

theorem batches {ι : Type} [Finite ι] {Y : ι → D.Test} (f : ∀ i, Y i ⟶ T) (b : Pattern X) :
    letI := fun i => affAlg (baseMap (f i))
    ∃ e : ((∀ i, R (Y i)) ⊗[R T] (h.strand T b).Mod) ≃+
        (∀ i, (h.strand (Y i) b).Mod),
      ∀ t v i, e (t ⊗ₜ v) i = t i • h.res b (f i) v := by
  classical
  let := Fintype.ofFinite ι
  let := fun i => affAlg (baseMap (f i))
  choose d w using fun (i : ι) => Strand.Extension.baseChange
    («R» := R T) (S := R (Y i)) (h.base_change b (f i))
  refine ⟨(piLeft _ _ _).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => (d i).toAddEquiv), fun t v i => ?_⟩
  change d i (piLeft _ _ _ (t ⊗ₜ v) i) = _
  simp [w, res]
  rfl




private theorem desc {A L M B : Type}
    [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup B] [Module A B]
    [AddCommGroup M] [Module A M] [Module.Flat A M]
    (j : A →ₗ[A] L) (d : L →ₗ[A] B) (i : Function.Injective j) (e : Function.Exact j d)
    (v : L ⊗[A] M) (h : d.rTensor M v = 0) :
    ∃! x, j 1 ⊗ₜ x = v := by
  obtain ⟨y,rfl⟩ := (Module.Flat.rTensor_exact M e v).mp h
  let u := TensorProduct.lid A M
  obtain ⟨x,rfl⟩ := u.symm.surjective y
  refine ⟨x, by simp [u], fun x' p => u.symm.injective ?_⟩
  refine Module.Flat.rTensor_preserves_injective_linearMap j i ?_
  exact Eq.trans (show (j.rTensor M) (u.symm x') = j 1 ⊗ₜ x' by simp [u]) p

variable [IsSite D]

set_option maxHeartbeats 800000 in
theorem glue (flat : Module.Flat (R T) (N T)) (c : BasicCover T)
    {P : c.ι × c.ι → D.Test}
    (p : ∀ z, P z ⟶ c.Y z.1) (q : ∀ z, P z ⟶ c.Y z.2)
    (w : ∀ z, p z ≫ c.f z.1 = q z ≫ c.f z.2)
    (sq : ∀ z, IsPullback (baseMap (p z)) (baseMap (q z))
      (baseMap (c.f z.1)) (baseMap (c.f z.2)))
    (x : ∀ i, N (c.Y i))
    (matchValue : ∀ z, h.res a (p z) (x z.1) = h.res a (q z) (x z.2)) :
    ∃! y, ∀ i, h.res a (c.f i) y = x i := by
  let s z := p z ≫ c.f z.1
  let := fun i => affAlg (baseMap (c.f i))
  let := fun z => affAlg (baseMap (s z))
  let j : (R T) →ₗ[R T] ∀ i, R (c.Y i) := LinearMap.pi (fun i => Algebra.linearMap ..)
  let d : (∀ i, R (c.Y i)) →ₗ[R T] ∀ z, R (P z) :=
    { toFun := fun t z =>
        coeff (baseMap (p z)) (t z.1) - coeff (baseMap (q z)) (t z.2)
      map_add' := by
        intro x y; funext z
        simp only [Pi.add_apply, map_add, add_sub_add_comm]
      map_smul' := by
        intro r t; funext z
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        have k : algebraMap (R T) (R (P z)) r =
            coeff (baseMap (p z)) (coeff (baseMap (c.f z.1)) r) := by
          change coeff (baseMap (p z ≫ c.f z.1)) r = _
          rw [baseMap_comp]; rfl
        rw [k, mul_sub, coeff_square (sq z)]
        exact congrArg₂ (· - ·) (congrArg (· * _) (coeff_square (sq z) r)) rfl }
  have jt := c.covering.joint
  have fl := fun i => (c.vflat i).flat
  have inj : Function.Injective j := fun _ _ e => jt.eq_of_coeff fl (congrFun e)
  have ex : Function.Exact j d := by
    intro t
    constructor
    · intro e
      obtain ⟨r,u,_⟩ := jt.glue_coeff fl t (fun i i' =>
        ⟨_,_,_,sq (i,i'), sub_eq_zero.mp (congrFun e (i,i'))⟩)
      exact ⟨r,funext u⟩
    · rintro ⟨r,rfl⟩
      exact funext fun z => sub_eq_zero.mpr (coeff_square (sq z) r)
  obtain ⟨g,gg⟩ := h.batches c.f a
  obtain ⟨b,bb⟩ := h.batches s a
  have nat (v) (z) :
      b (d.rTensor (N T) v) z =
        h.res a (p z) (g v z.1) - h.res a (q z) (g v z.2) := by
    induction v with
    | add x y a b => simp only [map_add, Pi.add_apply, a, b, add_sub_add_comm]
    | tmul t v =>
      rw [LinearMap.rTensor_tmul, bb, gg, gg, map_smulₛₗ, map_smulₛₗ,
        ← h.res_comp, ← h.res_comp, ← w, ← sub_smul]
      rfl
  obtain ⟨v,rfl⟩ := g.surjective x
  obtain ⟨y,yv,u⟩ := desc j d inj ex v (by
    apply b.injective
    rw [map_zero]
    exact funext fun z => (nat v z).trans (sub_eq_zero.mpr (matchValue z)))
  have Nat' (y) (i) : g (j 1 ⊗ₜ y) i = h.res a (c.f i) y := by
    have k : j 1 i = 1 := map_one (coeff (baseMap (c.f i)))
    rw [gg, k, one_smul]
  refine ⟨y,fun i => by rw [← yv, Nat'], fun y' l => u _ (g.injective (funext fun i => ?_))⟩
  rw [Nat',l i]

theorem sheaf (chart : M.Chart T) (a) :
    Presheaf.IsSheaf D.J (h.modules a) := by
  rw [isSheaf_iff_basic]
  intro U c x hx
  choose P p q _ w sq using fun z : c.ι × c.ι =>
    (c.vflat z.2).exists_square (c.f z.1)
  exact h.glue (h.flat chart U a) c p q (fun z => (w z).w) sq x
    (fun z => hx _ _ _ _ _ (w z).w)

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Law

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context Soft Marks CategoryTheory
open scoped NNReal

variable {k : Type} {G H : Ground}

section

variable [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {D E : Display k} {M : Marks X D} {N : Marks Y E}

/-- Order tower. This invariant *alone* determines the module with augmentation.
When comparing towers we get all compatibilities (coherence, product,
transition) automatically by functoriality in the tower. -/
def Marks.string (M : Marks X D) (a : Pattern X) (n : ℕ) : D.Eqn :=
  M.ord (size n • a)

/-- Comparing modules on a common site. -/
theorem Marks.string_res
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    (f : DisplayMap E D) (h : M.Law) (k : N.Law) (a b)
    (e : ∀ n, (M.string a n).restrict f = N.string b n)
    (T : E.Test) : h.strand (f.obj T) a = k.strand T b :=
  Strand.ext (funext fun n => congrArg (fun I => I.on T) (e n))

theorem MatchOrder.smul {e c a b} (r : MatchOrder (X := X) (Y := Y) e c a b)
    (t : ℝ≥0) : MatchOrder e c (t • a) (t • b) where
  carrier := r.carrier
  height x := by rw [Pattern.smul_apply, Pattern.smul_apply, r.height, mul_left_comm]

end

section

variable [CommRing k] {l : Type} [CommRing l] {D : Display k} {E : Display l}
variable [G.Places] [H.Places]

theorem Readback.string {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}
    {w : UnaryWitness T S} {M N} (r : Readback w M N)
    {a b} (h : MatchOrder r.pt (r.factor ∘ G.place) a b) (n) :
    w.eqn (M.string a n) = N.string b n :=
  r.ord (h.smul _)

theorem Calibrated.string₂ {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep'}
    {w : CalibrationWitness F F' sep sep'} {M M' N N'}
    (r : Calibrated w M M' N N') {a b} (h : MatchOrder w.motion (fun _ => r.common) a b)
    (n) : w.eqn₂ (N.string a n) = N'.string b n :=
  r.ord₂ (h.smul _)

end

namespace Sites.Frame.PatternLaws

variable [CommRing k] [ContinuousConstSMul G.Z G.Pt]
  {F : Frame k G.Z} {sep} {M N} (h : F.PatternLaws sep M N)

include h

theorem string_turn (a z n) :
    (M.string a n).restrict (F.turnOne sep z) = M.string (a.turn z) n := by
  unfold string turnOne
  rw [h.turn, Pattern.turn, Pattern.twist_smul]
  rfl



theorem string_shift (b x y n) :
    (N.string b n).restrict (F.sub sep (pairShift x y)) = N.string (b.shift x y) n := by
  unfold string
  rw [h.shift, Pattern.shift, Pattern.twist_smul]
  rfl

theorem string_flip (b n) :
    (N.string b n).restrict (F.sub sep (pairSwap G.Z)) = N.string b.flip n := by
  unfold string
  rw [h.flip, Pattern.flip, Pattern.twist_smul]
  rfl

theorem string_transverse {b x y a}
    (av : x / y ∉ b.carrier) (q : G.Restriction x y b a) (n) :
    (N.string b n).restrict (F.restrictDiag sep x y) = M.string a n := by
  unfold string
  refine h.transverse av ?_
  refine ⟨q.carrier, fun z => ?_⟩
  rw [Pattern.smul_apply, ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
    q.height, Ground.D_smul]
  exact NNReal.coe_nonneg _

theorem string_parallel {b x y} (av : x / y ∈ b.carrier) (n) :
    (N.string b n).restrict (F.restrictDiag sep x y) = ⊥ :=
  h.parallel av

theorem zero {b x y} (av : x / y ∈ b.carrier) (T : (F.oneStage sep).Test) :
    Subsingleton (h.binary.toLaw.strand ((F.restrictDiag sep x y).obj T) b).Mod :=
  Strand.subsingleton fun n => congrArg (fun z => z.on T) (h.string_parallel av n)

end Sites.Frame.PatternLaws


namespace Game

variable [Field k] {g : Game G k} {A : Arena G} {s : Scores A g.R}

section

variable [ContinuousConstSMul G.Z G.Pt]

theorem SingleRules.string_turn (h : g.SingleRules s) (a z n) :
    ((g.single s).string a n).restrict (g.diagram.map (Context.shift _ z)) =
      (g.single s).string (a.turn z) n := by
  unfold string
  rw [h.single_turn, Pattern.turn, Pattern.twist_smul]
  rfl

end

variable (g) [g.GraphRules]
variable {p q : Setoid (Fin 2)} (u : two G.Z q ⟶ two G.Z p)

theorem string_keep (h : ∀ x y : G.Z, u.act ![x,y] = ![x,y]) (a n) :
    ((g.double p).string a n).restrict (g.diagram.map u) = (g.double q).string a n := by
  unfold string
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on, g.double_eval _ (g.plan _), g.double_on]
  exact (GraphRules.keep h _).map _

theorem string_shift (x y) (h : ∀ v w : G.Z, u.act ![v,w] = ![x*v,y*w]) (a n) :
    ((g.double p).string a n).restrict (g.diagram.map u) =
      (g.double q).string (a.shift x y) n := by
  unfold string
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on, g.double_eval _ (g.plan _), g.double_on,
    Pattern.shift, ← Pattern.twist_smul]
  exact (GraphRules.shift _ _ h _).map _


theorem string_flip (h : ∀ x y : G.Z, u.act ![x,y] = ![y,x]) (a n) :
    ((g.double p).string a n).restrict (g.diagram.map u) =
      (g.double q).string a.flip n := by
  unfold string
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on, g.double_eval _ (g.plan _), g.double_on,
    Pattern.flip, ← Pattern.twist_smul]
  exact (GraphRules.flip h _).map _

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
