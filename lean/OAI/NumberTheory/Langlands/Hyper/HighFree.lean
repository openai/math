module

public import OAI.NumberTheory.Langlands.Hyper.HighBase
public import OAI.NumberTheory.Langlands.Hyper.Fibers
import OAI.NumberTheory.Langlands.Hyper.HighSplit
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Split injections for families of probes, P3 §22 (Type 1) Same proof with larger spaces for
base and probe families, still fitting in Type 1.
-/

@[expose] public section

noncomputable section

/-! ## From Packets -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]

/-- A graded family of probes to the same label space. The testing index is
a graded vector space `F`; a probe `b q f` pairs each degree of the label generator
space `Q` with its own degree of test arguments. -/
structure Family₁ (k : Type) [Field k] (Q F : Type 1) (L : Type)
    [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
    [AddCommGroup L] [Module k L] where
  gr : Grade k Q
  args : Grade k F
  b : Q →ₗ[k] F →ₗ[k] L
  balance (t q f) : b (gr.scale t q) f = b q (args.scale t f)

namespace Family₁

variable
  {Q F : Type 1} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family₁ k Q F L) (T : Trial k C L)

lemma single_b {j q} (hq : P.gr.Homog j q) :
    P.args.Single j (P.b q) := by
  intro t f; rw [← P.balance,hq,map_smul]; rfl

lemma limited_b [CharZero k] (q) : P.args.Limited (P.b q) := by
  induction q using P.gr.induction with
  | homog _ _ hq => exact (P.single_b hq).limited
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

/-- Lifted generators. The grading on lifts uses *precomposition* by scaling on probes.
The finite-support condition gives finite sums across degrees; within an individual
degree there is no restriction apart from linearity. All constructions at presheaf level. -/
def packets (X) : Submodule k (Q × P.args.finDual (T.M.obj X)) where
  carrier := {x | ∀ f, T.p X (x.2.val f) = P.b x.1 f}
  zero_mem' f := by simp
  add_mem' := by
    intro x y hx hy f; simp [hx f,hy f]
  smul_mem' := by
    intro c x hx f; simp [hx f]

def packetGr [CharZero k] (X) : Grade k (P.packets T X) :=
  (P.gr.prod (P.args.finDualGr _)).sub _ (by
    intro t x hx f
    rw [Grade.prod_scale,P.balance]
    exact hx _)

variable {X Y Z : C}

/-- Label projection. -/
def label : P.packets T X →ₗ[k] Q :=
  (LinearMap.fst ..).comp (P.packets T X).subtype

/-- The probe lifts. -/
def valF : P.packets T X →ₗ[k] F →ₗ[k] T.M.obj X :=
  (P.args.finDual _).subtype.comp ((LinearMap.snd ..).comp (P.packets T X).subtype)

lemma limited_valF (x : P.packets T X) : P.args.Limited (P.valF T x) := x.val.2.prop

lemma lift (x : P.packets T X) (f) : T.p X (P.valF T x f) = P.b (P.label T x) f :=
  x.prop f

lemma packets_ext {x y : P.packets T X} (e : P.label T x = P.label T y)
    (h : ∀ f, P.valF T x f = P.valF T y f) : x = y :=
  Subtype.ext (Prod.ext e (Subtype.ext (LinearMap.ext h)))

section
variable {V : Type*} [AddCommGroup V] [Module k V]
  {σ : k →+* k}
  (q : V →ₛₗ[σ] Q)
  (v : V →ₛₗ[σ] F →ₗ[k] T.M.obj X)
  (lim : ∀ x, P.args.Limited (v x))
  (lifts : ∀ x f, T.p X (v x f) = P.b (q x) f)

include lim lifts in
/-- Packet constructor. -/
def build : V →ₛₗ[σ] P.packets T X where
  toFun x := ⟨(q x,⟨v x,lim x⟩),lifts x⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add q x y) (Subtype.ext (map_add v x y)))
  map_smul' c x := Subtype.ext (Prod.ext (map_smulₛₗ q c x) (Subtype.ext (map_smulₛₗ v c x)))

end

def res (u : X ⟶ Y) : P.packets T Y →ₗ[k] P.packets T X :=
  P.build T (P.label T) ((P.valF T).compr₂ (T.M.res u))
    (fun x => (P.limited_valF T x).post _)
    (fun x f => (T.natural u _).trans (P.lift T x f))

@[simp] lemma valF_res (u : X ⟶ Y) (x f) :
    P.valF T (P.res T u x) f = T.M.res u (P.valF T x f) := rfl

abbrev sys : Sys k C where
  obj X := P.packets T X
  res := P.res T
  res_id _ := LinearMap.ext fun _ => P.packets_ext T rfl fun _ => by simp
  res_comp u v _ := P.packets_ext T rfl fun _ => by simp

/-- Joint kernel over a given weight-zero submodule. -/
def ker (W : Submodule k L) : Submodule k Q where
  carrier := {q | ∀ f, P.b q f ∈ W}
  zero_mem' _ := by simp
  add_mem' := by
    intro x y hx hy f; rw [map_add,LinearMap.add_apply]; exact W.add_mem (hx f) (hy f)
  smul_mem' := by
    intro c x hx f; rw [map_smul,LinearMap.smul_apply]; exact W.smul_mem _ (hx f)

lemma ker_stable (W) : ∀ t, ∀ x ∈ P.ker W, P.gr.scale t x ∈ P.ker W :=
  fun _ _ h _ => by rw [P.balance]; exact h _

variable [CharZero k]

lemma label_degree (X) : (P.packetGr T X).Degree P.gr 0 (P.label T) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma label_scale (t) (x : P.packets T X) :
    P.label T ((P.packetGr T X).scale t x) = P.gr.scale t (P.label T x) := rfl

lemma valF_scale (t) (x : P.packets T X) (f) :
    P.valF T ((P.packetGr T X).scale t x) f = P.valF T x (P.args.scale t f) := rfl

lemma res_degree (u : X ⟶ Y) :
    (P.packetGr T Y).Degree (P.packetGr T X) 0 (P.res T u) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma packet_homog {i x} :
    (P.packetGr T X).Homog i x ↔
      P.gr.Homog i (P.label T x) ∧ P.args.Single i (P.valF T x) := by
  constructor
  · intro hx
    exact ⟨(P.label_degree T X).pres hx,
      fun t f => by rw [← P.valF_scale T, hx,map_smul]; rfl⟩
  · rintro ⟨hq,hv⟩ t
    refine P.packets_ext T (by rw [label_scale,map_smul,hq]) ?_
    intro f; rw [valF_scale,map_smul,hv]; rfl

end Family₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From Fibers -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]
  {J : GrothendieckTopology C}

namespace Family₁

variable {Q F : Type 1} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family₁ k Q F L) {T : Trial k C L}
  {X : C} [CharZero k]

lemma abundant (h : T.Abundant J) (X) :
    Loc J (X := X) fun Y _ => ∃ s : Q →ₗ[k] P.packets T Y,
      P.gr.Degree (P.packetGr T Y) 0 s ∧ ∀ q, P.label T (s q) = q := by
  refine (h X).mono fun Y _ hp => ?_
  obtain ⟨f,hf⟩ := (T.p Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨P.build T .id (P.b.compr₂ f) (fun q => (P.limited_b q).post f)
      (fun _ _ => LinearMap.congr_fun hf _),
    Grade.degree_zero_iff.mpr (fun t q => P.packets_ext T rfl (fun g =>
      congrArg f (P.balance t q g).symm)), fun _ => rfl⟩

lemma glue (h : T.Fibers J) {q i} (hq : P.gr.Homog i q)
    (S : Sieve X) (hs : S ∈ J X)
    (y : ∀ ⦃Y⦄ (u : Y ⟶ X), S u → P.packets T Y)
    (over : ∀ ⦃Y⦄ (u : Y ⟶ X) (g : S u), P.label T (y u g) = q)
    (deg : ∀ ⦃Y⦄ (u : Y ⟶ X) (g : S u), (P.packetGr T Y).Homog i (y u g))
    (comp : ∀ ⦃Y Z⦄ (u : Y ⟶ X) (g : S u) (v : Z ⟶ Y),
      P.res T v (y u g) = y (v ≫ u) (S.downward_closed g v)) :
    ∃! x, P.label T x = q ∧ (P.packetGr T X).Homog i x ∧
      ∀ ⦃Y⦄ (u : Y ⟶ X) g, P.res T u x = y u g := by
  choose z hz ez using fun f => (h.glue (P.b q f) S hs (fun _ u g => P.valF T (y u g) f)
    (fun _ u g => by rw [lift,over])
    (fun _ _ _ _ _ => by rw [← comp,valF_res])).exists
  let z' : F →ₗ[k] T.M.obj X := {
    toFun := z
    map_add' _ _ := h.sep (by simp [hz]) ⟨S,hs,fun _ u g => by simp [ez _ _ g]⟩
    map_smul' _ _ := h.sep (by simp [hz]) ⟨S,hs,fun _ u g => by simp [ez _ _ g]⟩
  }
  have gd : P.args.Single i z' := by
    intro t f
    change z _ = _ • z f
    refine h.sep (by rw [hz,map_smul,hz]; exact P.single_b hq t f) ⟨S,hs,fun _ u g => ?_⟩
    beta_reduce
    rw [ez _ _ g,map_smul,ez _ _ g]
    exact ((P.packet_homog T).mp (deg u g)).2 t f
  let x : P.packets T X := ⟨(q,⟨z',gd.limited⟩), hz⟩
  have ex {Y} (u : Y ⟶ X) g : P.res T u x = y u g :=
    P.packets_ext T (over u g).symm (fun f => ez f u g)
  refine ⟨x, ⟨rfl,(P.packet_homog T).mpr ⟨hq,gd⟩, @ex⟩, ?_⟩
  rintro x' ⟨hx,_,ex'⟩
  change P.label T x' = P.label T x at hx
  refine P.packets_ext T hx (fun f => h.sep (by rw [lift,lift,hx])
    ⟨S,hs,fun _ u g => ?_⟩)
  beta_reduce
  rw [← valF_res,← valF_res,ex' u g,ex u g]

end Family₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From Probes -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]
  {Q F : Type 1} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family₁ k Q F L) (T : Trial k C L)
  {J : GrothendieckTopology C}
  {B : Type 1} [Ring B] [Algebra k B] {a : DGA k B} (r : Attach a P.gr)

namespace Family₁

/-- Column disjointness, tested coordinatewise (no stalk of infinite products needed). -/
def perp {D : Columns J} (M : Perp D T.M) : Perp D (P.sys T) where
  rel i x y := ∀ f, M.rel i (P.valF T x f) (P.valF T y f)
  zero _ _ f := by simp [M.zero]
  symm h f := M.symm (h f)
  add h k f := by rw [map_add,LinearMap.add_apply]; exact M.add (h f) (k f)
  smul c h f := by rw [map_smul,LinearMap.smul_apply]; exact M.smul c (h f)
  refine h _ _ := forall_congr' fun _ => M.refine h _ _
  disjoint h k d _ _ _ := M.disjoint h k d _ _

variable [CharZero k]

/-- Generator system. -/
abbrev gens : Generators k C where
  toSys := P.sys T
  gr := P.packetGr T
  degree := P.res_degree T

/-- Extension directed by the label differential. -/
abbrev ext : Labelled₁ C r where
  gen := P.gens T
  q _ := P.label T
  degree := P.label_degree T
  natural _ _ := rfl

abbrev kernel (W : Submodule k L) : (P.ext T r).Kernel where
  K := P.ker W
  stable := P.ker_stable W

variable {T} {W : Submodule k L}

lemma detected (h : T.Detected J W) : (P.kernel T r W).Detected J :=
  let ⟨D,M,h⟩ := h
  ⟨D,P.perp T M,fun i x hx f => by
    change P.b (P.label T x) f ∈ W
    rw [← P.lift]
    exact h _ _ (hx f)⟩

omit [CharZero k] in
def atKer : P.ker W →ₗ[k] F →ₗ[k] W where
  toFun x := (P.b x.val).codRestrict W x.prop
  map_add' x y := LinearMap.ext fun f =>
    Subtype.ext (LinearMap.congr_fun (P.b.map_add x.val y.val) f)
  map_smul' c x := LinearMap.ext fun f =>
    Subtype.ext (LinearMap.congr_fun (P.b.map_smul c x.val) f)

variable (s : T.Solve W)

lemma limited_atKer (x : P.ker W) : P.args.Limited (P.atKer x) :=
  (P.limited_b x.val).imp fun _ h _ hi _ hx => Subtype.ext (h _ hi _ hx)

/-- Lift packet for label of weight zero. -/
def solve (X) : P.ker W →ₗ[k] P.packets T X :=
  P.build T (P.ker W).subtype (P.atKer.compr₂ (s.y X))
    (fun x => (P.limited_atKer x).post _)
    (fun _ _ => s.over X _)

lemma solve_natural {X Y : C} (u : X ⟶ Y) (x) :
    P.res T u (P.solve s Y x) = P.solve s X x :=
  P.packets_ext T rfl fun _ => s.natural u _

abbrev kerGr (W) := P.gr.sub (P.ker W) (P.ker_stable W)

lemma solve_degree (X) :
    (P.kerGr W).Degree (P.packetGr T X) 0 (P.solve s X) :=
  Grade.degree_zero_iff.mpr fun _ _ => P.packets_ext T rfl fun _ =>
    congrArg (s.y X) (Subtype.ext (P.balance ..).symm)

/-- Solver as a lift system. -/
def solver : (P.kernel T r W).Lift where
  y := P.solve s
  degree := P.solve_degree s
  natural := P.solve_natural s
  over _ _ := rfl

variable {s}

/-- The selected kernel has a splitting retraction, for *every* choice of global
linear graded lifts (`P.solver` exhibits one given linear lifts in the input).
The proof is the column disjointness theorem, applied probe-by-probe.
-/
theorem splitting (h : T.Detected J W)
    (hB : a.From 0) (hP : P.gr.From 1) :
    Nonempty ((P.kernel T r W).Splitting J) :=
  Labelled₁.Kernel.solve (P.detected r h) hB hP

end Family₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From Transverse -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {Q F : Type 1} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family₁ k Q F L}
  {A : Type 1} [Ring A] [Algebra k A] {a : Signed k A}
  (r : Attach a.dga P.gr) {W : Submodule k L}

namespace Family₁

/-- Base classes vanish on kernel differentials. -/
lemma base_d (s : T.Solve W) (J : GrothendieckTopology C)
    (q) (hq : q ∈ P.ker W) :
    (P.ext T r).base.cls J (r.d q) = 0 := by
  change (P.ext T r).base.cls J (r.d ((⟨q,hq⟩ : P.ker W).val)) = 0
  generalize (⟨q,hq⟩ : P.ker W) = x
  induction x using (P.kerGr W).induction with
  | homog i x hx =>
    have h : P.gr.Homog i x := fun _ => congrArg Subtype.val (hx _)
    refine ((P.ext T r).base.rep J (r.degree.homog h)).eq_zero
      (fun X => Free.gen _ _ (P.solve s X x)) ?_ ?_ ?_
    · intro X Y u
      rw [(P.ext T r).tower.res_gen, P.solve_natural]
    · intro X
      rw [add_sub_cancel_right]
      exact (Free.degree_gen _ _).pres ((P.solve_degree s X).pres hx)
    · intro X
      rw [((P.ext T r).tower.rel X).d_gen]; rfl
  | add _ _ hx hy => rw [Submodule.coe_add,map_add,map_add,hx,hy,add_zero]

end Family₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From ImageIdeal -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {Q F : Type 1} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {A : Type 1} [Ring A] [Algebra k A] {a : Signed k A}

/-- By the Leibniz rule, the constant term of d of any element
is in the ideal generated by d of generators. -/
lemma Attach.aug_d_mem₁ {g : Grade k Q} (r : Attach a.dga g)
    (I : Ideal A) [I.IsTwoSided] (h : ∀ q, r.d q ∈ I) (z) :
    Free.aug a g (r.dga.d z) ∈ I := by
  induction z using Free.induction a g with
  | base x => rw [r.d_base,Free.aug_base]; exact I.zero_mem
  | gen x => rw [r.d_gen,Free.aug_base]; exact h x
  | add _ _ hx hy => rw [map_add,map_add]; exact I.add_mem hx hy
  | mul _ _ hx hy =>
    rw [r.dga.leibniz,map_add,map_mul,map_mul]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)

/-- With zero differential in base, the kernel on the base is exactly
the two-sided ideal generated by d of kernel labels. -/
theorem Trial.Detected.base_kernel
    {W : Submodule k L} (hdet : T.Detected J W) (s : T.Solve W)
    (P : Family₁ k Q F L)
    (r : Attach a.dga P.gr) (ha : a.From 0) (hg : P.gr.From 1) (x : A) :
    (P.ext T r).base.cls J x = 0 ↔
      ∀ I : Ideal A, I.IsTwoSided → (∀ q ∈ P.ker W, r.d q ∈ I) → x ∈ I := by
  constructor
  · intro h I hI hd
    obtain ⟨p⟩ := P.splitting r hdet ha hg
    let d := (P.kernel T r W).rel
    let xz : a.dga.closed := ⟨x,rfl⟩
    let s := (P.ext T r).base
    have he (y : a.dga.closed) : s.onCoh J (a.dga.q y) = s.cls J y := by
      induction y using a.dga.Z.induction with
      | add _ _ e g => rw [map_add,map_add,e,g]; exact (map_add ..).symm
      | homog i y hy =>
        replace hy := (a.dga.homog_Z.mp hy)
        exact (s.rep_q J hy).eq (s.rep J hy) (fun _ => rfl)
    have z : d.embedding.onCoh (a.dga.q xz) = 0 := by
      change s.cls J xz = 0 at h
      rw [← p.base,he,h,map_zero]
    rw [DGA.Hom.onCoh_q,DGA.q_eq_zero] at z
    obtain ⟨y,e⟩ := z
    change d.dga.d y = Free.base _ _ x at e
    have := d.aug_d_mem₁ I (fun q => hd q q.prop) y
    rw [e,Free.aug_base] at this
    exact this
  · intro h
    exact h (RingHom.ker _) inferInstance (Family₁.base_d r s J)

end OAI.NumberTheory.Langlands.Hyper
