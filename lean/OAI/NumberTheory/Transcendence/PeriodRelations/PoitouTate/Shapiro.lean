module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.Relative
import Mathlib.Tactic.Abel


@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

-- API in topological groups; we routinely include these hypotheses.

open Topology Filter

variable {G H X : Type}

/-- Continuous discrete G-set; permutation represented as equivalences. -/
structure GSet (G X : Type) [Group G] [TopologicalSpace G] where
  act : G →* Equiv.Perm X
  stable : ∀ g x, ∀ᶠ h in 𝓝 g, act h x = act g x

variable [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
    [TopologicalSpace N] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
    {ρ : Action G M} {σ : Action G N}

namespace GSet
variable (s : GSet G X)

def op (g : G) (x : X) := s.act g x

instance : CoeFun (GSet G X) (fun _ => G → X → X) := ⟨op⟩

omit [IsTopologicalGroup G] in
@[simp] lemma one (x : X) : s 1 x = x := by simp [op]

omit [IsTopologicalGroup G] in
lemma mul (g h : G) (x : X) : s (g * h) x = s g (s h x) := by simp [op]

omit [IsTopologicalGroup G] in
@[simp] lemma cancel (g : G) (x : X) : s g (s g⁻¹ x) = x := by rw [← s.mul]; simp
omit [IsTopologicalGroup G] in
@[simp] lemma cancel' (g : G) (x : X) : s g⁻¹ (s g x) = x := by rw [← s.mul]; simp

def comp (u : H →* G) (hu : Continuous u) : GSet H X where
  act := s.act.comp u
  stable g x := hu.continuousAt.eventually (s.stable (u g) x)

def perm (ρ : Action G M) : Action G (X → M) where
  act g :=
    { toFun := fun f x => ρ g (f (s g⁻¹ x))
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  one _ := by ext; simp
  mul _ _ _ := by ext; simp [ρ.mul, s.mul]
  cont := continuous_pi fun x => ρ.continuous_act continuous_fst (by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (((continuous_apply (s t.1⁻¹ x)).comp continuous_snd).continuousAt).congr ?_
    filter_upwards [continuous_fst.inv.continuousAt.eventually (s.stable (t.1⁻¹) x)] with u hu
    exact congrArg u.2 hu.symm)

omit [IsTopologicalAddGroup M] in
@[simp] lemma perm_apply (g : G) (f : X → M) (x : X) :
    s.perm ρ g f x = ρ g (f (s g⁻¹ x)) := rfl

instance {R : Type*} [Semiring R] [Module R M] [ρ.Linear R] :
    (s.perm ρ).Linear R where
  smul := by intros; ext; simp [ρ.map_smul]

/-- A spot matching the stabilizer of a point. -/
structure Stab (v : Spot G) (x : X) : Prop where
  emb : IsEmbedding v.hom
  range : ∀ g, g ∈ Set.range v.hom ↔ s g x = x

variable {s} {v : Spot G} {x : X}

omit [IsTopologicalGroup G] in
lemma Stab.fix (h : s.Stab v x) (g : v.src) : s (v.hom g) x = x :=
  (h.range _).mp ⟨_,rfl⟩

def Stab.eval (h : s.Stab v x) (ρ : Action G M) : Pull (s.perm ρ) (v.loc ρ) where
  grp := v.hom
  add := {toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl}
  cont := v.cont
  continuous := continuous_apply _
  act := by intros; simp [← map_inv, h.fix]

omit [IsTopologicalAddGroup M] in
@[simp] lemma Stab.eval_grp (h : s.Stab v x) : (h.eval ρ).grp = v.hom := rfl
omit [IsTopologicalAddGroup M] in
@[simp] lemma Stab.eval_add (h : s.Stab v x) (f : X → M) :
    (h.eval ρ).add f = f x := rfl

variable {ι : Type}

/-- Orbit representatives with stabilizer spots. -/
structure Reps (s : GSet G X) (w : ι → Spot G) where
  pt : ι → X
  cover : ∀ x, ∃ i g, s g (pt i) = x
  uniq : ∀ i j g, s g (pt i) = pt j → i = j
  stab : ∀ i, s.Stab (w i) (pt i)

namespace Reps
variable {w : ι → Spot G} (r : s.Reps w)

def idx (x : X) := (r.cover x).choose

omit [IsTopologicalGroup G] in
lemma seek (x : X) : ∃ g, s g (r.pt (r.idx x)) = x ∧ (r.pt (r.idx x) = x → g = 1) := by
  by_cases h : r.pt (r.idx x) = x
  · exact ⟨1, by rwa [s.one], fun _ => rfl⟩
  · obtain ⟨g,hg⟩ := (r.cover x).choose_spec
    exact ⟨g,hg,fun e => (h e).elim⟩

def path (x : X) := (r.seek x).choose

omit [IsTopologicalGroup G] in
lemma go (x : X) : s (r.path x) (r.pt (r.idx x)) = x := (r.seek x).choose_spec.1

omit [IsTopologicalGroup G] in
lemma back (x : X) : s (r.path x)⁻¹ x = r.pt (r.idx x) := by
  exact (congrArg (s (r.path x)⁻¹) (r.go x).symm).trans (s.cancel' ..)

omit [IsTopologicalGroup G] in
@[simp] lemma idx_pt (i : ι) : r.idx (r.pt i) = i := r.uniq _ _ _ (r.go _)

omit [IsTopologicalGroup G] in
@[simp] lemma idx_move (g : G) (x : X) : r.idx (s g x) = r.idx x := by
  refine r.uniq _ _ ((r.path x)⁻¹ * g⁻¹ * r.path (s g x)) ?_
  rw [s.mul, r.go, s.mul, s.cancel', r.back]

omit [IsTopologicalGroup G] in
@[simp] lemma path_pt (i : ι) : r.path (r.pt i) = 1 :=
  (r.seek _).choose_spec.2 (by simp)

def d (x : X) (g : G) := (r.path x)⁻¹ * g * r.path (s g⁻¹ x)

omit [IsTopologicalGroup G] in
lemma d_path (x : X) (g : G) :
    r.path x * r.d x g = g * r.path (s g⁻¹ x) := by simp [d, mul_assoc]

omit [IsTopologicalGroup G] in
lemma d_mul (x : X) (g h : G) :
    r.d x (g*h) = r.d x g * r.d (s g⁻¹ x) h := by simp [d, s.mul, mul_assoc]

lemma continuous_d (x : X) : Continuous (r.d x) := by
  unfold d
  apply Continuous.mul (continuous_const.mul continuous_id)
  apply continuous_iff_continuousAt.mpr
  intro g
  exact continuousAt_const.congr (continuous_inv.continuousAt.eventually
    ((s.stable g⁻¹ x).mono fun _ h => congrArg r.path h.symm))

def delta (i : ι) (x : X) (g : G) := invFun (w i).hom (r.d x g)

variable {i : ι}

omit [IsTopologicalGroup G] in
lemma delta_spec (hx : r.idx x = i) (g : G) :
    (w i).hom (r.delta i x g) = r.d x g := by
  apply invFun_eq
  apply ((r.stab i).range _).mpr
  have a : s (r.path (s g⁻¹ x)) (r.pt i) = s g⁻¹ x := by
    rw [← hx, ← r.idx_move g⁻¹, r.go]
  rw [d, s.mul, a, s.mul, s.cancel, r.back, hx]

omit [IsTopologicalGroup G] in
lemma delta_mul (hx : r.idx x = i) (g h : G) :
    r.delta i x (g*h) = r.delta i x g * r.delta i (s g⁻¹ x) h := by
  apply (r.stab i).emb.injective
  rw [map_mul, r.delta_spec hx, r.delta_spec hx, r.delta_spec (by simpa), r.d_mul]

lemma continuous_delta (hx : r.idx x = i) : Continuous (r.delta i x) :=
  (r.stab i).emb.continuous_iff.mpr (by
    simp only [Function.comp_def, r.delta_spec hx]
    exact r.continuous_d x)

omit [IsTopologicalGroup G] in
lemma delta_pt (g : (w i).src) : r.delta i (r.pt i) ((w i).hom g) = g := by
  apply (r.stab i).emb.injective
  rw [r.delta_spec (r.idx_pt _), d, ← map_inv, (r.stab i).fix]
  simp

def eval0 (ρ : Action G M) : (s.perm ρ).invs →+ ∀ i, ((w i).loc ρ).invs where
  toFun x i := ((r.stab i).eval ρ).invs x
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp

@[simp] lemma eval0_apply (x : (s.perm ρ).invs) (i : ι) :
    r.eval0 ρ x i = ((r.stab i).eval ρ).invs x := rfl

def eval1 (ρ : Action G M) : H1 (s.perm ρ) →+ ∀ i, H1 ((w i).loc ρ) where
  toFun x i := ((r.stab i).eval ρ).h1 x
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp

@[simp] lemma eval1_apply (x : H1 (s.perm ρ)) (i : ι) :
    r.eval1 ρ x i = ((r.stab i).eval ρ).h1 x := rfl

def eval2 (ρ : Action G M) : H2 (s.perm ρ) →+ ∀ i, H2 ((w i).loc ρ) where
  toFun x i := ((r.stab i).eval ρ).h2 x
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp

@[simp] lemma eval2_apply (x : H2 (s.perm ρ)) (i : ι) :
    r.eval2 ρ x i = ((r.stab i).eval ρ).h2 x := rfl

def liftVal (ρ : Action G M) (a : ι → M) : X → M :=
  fun x => ρ (r.path x) (a (r.idx x))

omit [IsTopologicalAddGroup M] [IsTopologicalGroup G] in
lemma liftVal_pt (a : ι → M) (i : ι) : r.liftVal ρ a (r.pt i) = a i := by simp [liftVal]

omit [IsTopologicalAddGroup M] [IsTopologicalGroup G] in
lemma step (hx : r.idx x = i) (g : G) (a : M) :
    ρ g (ρ (r.path (s g⁻¹ x)) a) =
      ρ (r.path x) ((w i).loc ρ (r.delta i x g) a) := by
  rw [Action.comp_apply, r.delta_spec hx, ← ρ.mul, ← ρ.mul, r.d_path]

theorem bij_eval0 (ρ : Action G M) : Bijective (r.eval0 ρ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y h
    have hy := ((s.perm ρ).mem_invs _).mp y.property
    change (fun i => ((r.stab i).eval ρ).invs y) = 0 at h
    have e (i : ι) : y.val (r.pt i) = 0 := congrArg Subtype.val (congr_fun h i)
    ext x
    simpa [r.back, e] using congr_fun (hy (r.path x)).symm x
  · intro y
    let a := r.liftVal ρ (fun i => (y i).val)
    have ha (g : G) : (s.perm ρ) g a = a := by
      ext x
      rw [perm_apply]
      dsimp [a, liftVal]
      rw [idx_move, r.step (x := x) rfl]
      rw [(((w _).loc ρ).mem_invs _).mp (y (r.idx x)).property]
    exact ⟨⟨a, ((s.perm ρ).mem_invs _).mpr ha⟩, funext fun i =>
      Subtype.ext (r.liftVal_pt (ρ := ρ) (fun i => (y i).val) i)⟩

def liftC (ρ : Action G M) (b : ∀ i, C((w i).src,M)) : C(G, X → M) where
  toFun g x := ρ (r.path x) (b (r.idx x) (r.delta (r.idx x) x g))
  continuous_toFun := continuous_pi fun x => ρ.continuous_act continuous_const
    ((b (r.idx x)).continuous.comp (r.continuous_delta rfl))

omit [IsTopologicalAddGroup M] in
lemma liftC_pt (b : ∀ i, C((w i).src,M)) (g : (w i).src) :
    r.liftC ρ b ((w i).hom g) (r.pt i) = b i g := by
  simp [liftC]
  rw [r.idx_pt, r.delta_pt]

def liftZ1 (b : ∀ i, Z1 ((w i).loc ρ)) : Z1 (s.perm ρ) where
  toFun := r.liftC ρ fun i => (b i).toC
  cont := ContinuousMap.continuous _
  mul := by
    intro g h
    ext x
    simp only [liftC, ContinuousMap.coe_mk, Z1.toC_apply, Pi.add_apply, perm_apply]
    rw [r.delta_mul rfl, Z1.mul, map_add, r.idx_move, r.step (x := x) rfl]

theorem bij_eval1 (ρ : Action G M) : Bijective (r.eval1 ρ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z
    induction z using H1.induction with
    | cls z =>
      intro h
      choose b hb using fun i => ((((r.stab i).eval ρ).z1 z).cls_eq_zero).mp (congr_fun h i)
      refine (Z1.cls_eq_zero z).mpr ⟨fun x => r.liftVal ρ b x - z (r.path x) x, ?_⟩
      ext g x
      have hp := congrArg (fun k => z k x) (r.d_path x g)
      have he : ((w (r.idx x)).loc ρ) (r.delta (r.idx x) x g) (b (r.idx x)) - b (r.idx x)
          = z (r.d x g) (r.pt (r.idx x)) := by
        rw [← r.delta_spec (x := x) rfl g]
        exact Z1.ext_iff.mp (hb _) _

      simp only [z.mul, Pi.add_apply, perm_apply, r.back, ← he, map_sub] at hp
      simp only [Action.d_apply, perm_apply, Pi.sub_apply, liftVal, map_sub, r.idx_move]
      rw [r.step (x := x) rfl, eq_sub_of_add_eq' hp.symm]
      abel
  · intro y
    choose b hb using fun i => H1.surjective _ (y i)
    refine ⟨(r.liftZ1 b).cls, funext fun i => ?_⟩
    rw [eval1_apply, Pull.h1_cls, ← hb]
    exact congrArg Z1.cls (Z1.ext fun g => r.liftC_pt (ρ := ρ) (fun j => (b j).toC) g)

def liftZ2 (b : ∀ i, Z2 ((w i).loc ρ)) : Z2 (s.perm ρ) where
  toFun g h x := ρ (r.path x)
    (b (r.idx x) (r.delta (r.idx x) x g) (r.delta (r.idx x) (s g⁻¹ x) h))
  cont := continuous_pi fun x => ρ.continuous_act continuous_const ((b _).continuous
    ((r.continuous_delta rfl).comp continuous_fst) (by
      rw [continuous_iff_continuousAt]
      intro t
      apply ((r.continuous_delta (r.idx_move t.1⁻¹ x)).comp continuous_snd).continuousAt.congr
      filter_upwards [continuous_fst.inv.continuousAt.eventually (s.stable (t.1⁻¹) x)] with u hu
      change s u.1⁻¹ x = s t.1⁻¹ x at hu
      exact congrArg (fun y => r.delta (r.idx x) y u.2) hu.symm))
  coc := by
    intro g h k
    ext x
    simp only [Pi.add_apply, perm_apply]
    rw [r.idx_move, r.step (x := x) rfl, r.delta_mul (r.idx_move g⁻¹ x), ← map_add,
      Z2.coc, map_add, ← r.delta_mul rfl, mul_inv_rev, s.mul]

lemma eval2_lift (b : ∀ i, Z2 ((w i).loc ρ)) (i : ι) :
    ((r.stab i).eval ρ).z2 (r.liftZ2 b) = b i := by
  ext g h
  simp [liftZ2, ← map_inv, (r.stab i).fix]
  rw [r.idx_pt, r.delta_pt, r.delta_pt]

/-- Homotopy from a square with horizontal edges the chosen paths. -/
def homotopy (z : Z2 (s.perm ρ)) : C(G, X → M) where
  toFun g x := z g (r.path (s g⁻¹ x)) x - z (r.path x) (r.d x g) x
  continuous_toFun := continuous_pi fun x => Continuous.sub
    ((continuous_apply x).comp (z.continuous continuous_id (by
      rw [continuous_iff_continuousAt]
      intro t
      exact continuousAt_const.congr (continuous_inv.continuousAt.eventually
        ((s.stable t⁻¹ x).mono fun _ h => congrArg r.path h.symm)))))
    ((continuous_apply x).comp (z.continuous continuous_const (r.continuous_d x)))

lemma homotopy_eq (z : Z2 (s.perm ρ)) (g h : G) (x : X) :
    (s.perm ρ).d2 (r.homotopy z) g h x =
    z g h x - ρ (r.path x) (z (r.d x g) (r.d (s g⁻¹ x) h) (r.pt (r.idx x))) := by
  have a := congr_fun (z.coc g h (r.path (s h⁻¹ (s g⁻¹ x)))) x
  have b := congr_fun (z.coc g (r.path (s g⁻¹ x)) (r.d (s g⁻¹ x) h)) x
  have c := congr_fun (z.coc (r.path x) (r.d x g) (r.d (s g⁻¹ x) h)) x

  simp only [Pi.add_apply, perm_apply, r.back, r.d_path] at a b c
  simp only [Action.d2_apply, Pi.add_apply, Pi.sub_apply, perm_apply, homotopy,
    ContinuousMap.coe_mk, map_sub, mul_inv_rev, s.mul, d_mul]
  rw [eq_sub_iff_add_eq.mpr a, eq_sub_iff_add_eq.mpr b, eq_sub_iff_add_eq.mpr c]
  abel

theorem bij_eval2 (ρ : Action G M) : Bijective (r.eval2 ρ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z
    induction z using H2.induction with
    | cls z =>
      intro h
      choose b hb using fun i => ((((r.stab i).eval ρ).z2 z).cls_eq_zero).mp (congr_fun h i)
      refine z.cls_eq_zero.mpr ⟨r.homotopy z + r.liftC ρ b, ?_⟩
      rw [map_add]
      ext g h x
      simp only [Z2.add_apply, Pi.add_apply, homotopy_eq]
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
      have e := Z2.ext_iff.mp (hb (r.idx x)) (r.delta _ x g) (r.delta _ (s g⁻¹ x) h)
      rw [Action.d2_apply, Pull.z2_apply, Stab.eval_grp, Stab.eval_add,
        r.delta_spec rfl, r.delta_spec (r.idx_move _ _)] at e
      simp only [Action.d2_apply, Pi.add_apply, Pi.sub_apply, perm_apply, liftC,
        ContinuousMap.coe_mk]
      rw [← e, map_add, map_sub, idx_move, r.step (x := x) rfl, r.delta_mul rfl]
  · intro y
    choose b hb using fun i => H2.surjective _ (y i)
    exact ⟨(r.liftZ2 b).cls, funext fun i => by
      rw [eval2_apply, Pull.h2_cls, eval2_lift]
      exact hb _⟩

end Reps

structure Orbit (s : GSet G X) (v : Spot G) (x : X) : Prop extends s.Stab v x where
  trans : ∀ y, ∃ g, s g x = y

namespace Orbit
variable (h : s.Orbit v x)

def reps : s.Reps (fun _ : Unit => v) where
  pt _ := x
  cover y := ⟨(), h.trans y⟩
  uniq _ _ _ _ := Subsingleton.elim ..
  stab _ := h.toStab

lemma bij_invs (ρ : Action G M) : Bijective (h.toStab.eval ρ).invs :=
  (Equiv.funUnique Unit _).bijective.comp (h.reps.bij_eval0 ρ)

lemma bij_h1 (ρ : Action G M) : Bijective (h.toStab.eval ρ).h1 :=
  (Equiv.funUnique Unit _).bijective.comp (h.reps.bij_eval1 ρ)

lemma bij_h2 (ρ : Action G M) : Bijective (h.toStab.eval ρ).h2 :=
  (Equiv.funUnique Unit _).bijective.comp (h.reps.bij_eval2 ρ)

end Orbit

variable (s)

def diag (ρ : Action G M) : Arrow ρ (s.perm ρ) where
  toFun a _ := a
  map_zero' := rfl
  map_add' _ _ := rfl
  cont := continuous_pi fun _ => continuous_id
  comm _ _ := rfl

def total (ρ : Action G M) [Fintype X] : Arrow (s.perm ρ) ρ where
  toFun a := ∑ x, a x
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]
  cont := continuous_finsetSum _ (fun x _ => continuous_apply x)
  comm g a := by
    simp [← map_sum]
    exact congrArg _ (Equiv.sum_comp (s.act g⁻¹) a)

omit [IsTopologicalAddGroup M] in
@[simp] lemma diag_apply (a : M) (x : X) : s.diag ρ a x = a := rfl

@[simp] lemma total_apply [Fintype X] (a : X → M) : s.total ρ a = ∑ x, a x := rfl

lemma kill1 [Finite X] (h : s.Orbit v x) (z : H1 ρ) (hz : v.h1 z = 0) :
    Nat.card X • z = 0 := by
  let := Fintype.ofFinite X
  have hd : (s.diag ρ).h1 z = 0 := by
    apply (h.bij_h1 ρ).injective
    rw [map_zero]
    induction z using H1.induction; exact hz
  suffices (s.total ρ).h1 ((s.diag ρ).h1 z) = Nat.card X • z by rw [← this, hd, map_zero]
  clear hd hz
  induction z using H1.induction
  simp only [Arrow.h1_cls]
  apply congrArg
  ext; simp [Nat.card_eq_fintype_card]

lemma kill2 [Finite X] (h : s.Orbit v x) (z : H2 ρ) (hz : v.h2 z = 0) :
    Nat.card X • z = 0 := by
  let := Fintype.ofFinite X
  have hd : (s.diag ρ).h2 z = 0 := by
    apply (h.bij_h2 ρ).injective
    rw [map_zero]
    induction z using H2.induction; exact hz
  suffices (s.total ρ).h2 ((s.diag ρ).h2 z) = Nat.card X • z by rw [← this, hd, map_zero]
  clear hd hz
  induction z using H2.induction
  simp only [Arrow.h2_cls]
  apply congrArg
  ext; simp [Nat.card_eq_fintype_card]

def coset (U : Subgroup G) (hu : IsOpen (U : Set G)) : GSet G (G ⧸ U) where
  act := MulAction.toPermHom ..
  stable g x := by
    let := QuotientGroup.discreteTopology hu
    have h : ContinuousAt (fun y => y • x) g := (continuous_id.smul continuous_const).continuousAt
    exact h.eventually (show ∀ᶠ z in 𝓝 (g • x), z = g • x by simp [nhds_discrete])

lemma orbit_coset (U : Subgroup G) (hu : IsOpen (U : Set G)) (v : Spot G)
    (he : IsEmbedding v.hom) (hr : v.hom.range = U) :
    (coset U hu).Orbit v ((1 : G) : G ⧸ U) where
  emb := he
  range g := by
    change g ∈ v.hom.range ↔ ((g*1 : G) : G ⧸ U) = _
    rw [hr, eq_comm (a := ((g*1 : G) : G ⧸ U)), QuotientGroup.eq]
    simp
  trans y := QuotientGroup.induction_on y fun y =>
    ⟨y, congrArg QuotientGroup.mk (mul_one y)⟩

end GSet

namespace Spot

def subgroup (U : Subgroup G) : Spot G where
  src := U
  hom := U.subtype
  cont := continuous_subtype_val

lemma orbit_subgroup (U : Subgroup G) (hu : IsOpen (U : Set G)) :
    (GSet.coset U hu).Orbit (subgroup U) ((1 : G) : G ⧸ U) :=
  GSet.orbit_coset _ _ _ IsEmbedding.subtypeVal U.range_subtype

end Spot

/-! ## Mackey squares -/

namespace GSet

variable {u : Spot G} {x : X}

/-- Local decomposition data. The extension u has spots w over v,
these match orbits under v. -/
structure Branch (s : GSet G X) (u : Spot G) (x : X) (v : Spot G) (w : Spot u.src) where
  hom : w.src →* v.src
  cont : Continuous hom
  k : G
  sq : ∀ g, k⁻¹ * v.hom (hom g) * k = u.hom (w.hom g)

variable {v : Spot G} {w : Spot u.src}

namespace Branch
variable {s : GSet G X}
variable (b : Branch s u x v w)

abbrev spot : Spot v.src where
  src := w.src
  hom := b.hom
  cont := b.cont

def adjust (ρ : Action G M) :
    Arrow (b.spot.loc (v.loc ρ)) (w.loc (u.loc ρ)) where
  __ := ρ b.k⁻¹
  cont := ρ.continuous_act continuous_const continuous_id
  comm g y := by
    change ρ b.k⁻¹ (ρ (v.hom (b.hom g)) y) = ρ _ (ρ b.k⁻¹ y)
    rw [← ρ.mul, ← ρ.mul, ← b.sq, mul_assoc _ b.k, mul_inv_cancel, mul_one]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma adjust_emb : IsEmbedding (b.adjust ρ) := by
  apply IsEmbedding.of_comp (b.adjust ρ).continuous
    (ρ.continuous_act (continuous_const (y := b.k)) continuous_id)
  have h : (ρ b.k) ∘ b.adjust ρ = id := funext (ρ.apply_inv b.k)
  change IsEmbedding (ρ b.k ∘ b.adjust ρ)
  rw [h]; exact IsEmbedding.id

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma adjust_surj : Surjective (b.adjust ρ) := (ρ.bij b.k⁻¹).surjective
end Branch

variable (s : GSet G X)

abbrev atSpot (v : Spot G) := s.comp v.hom v.cont

def changeSpot (v : Spot G) (ρ : Action G M) :
    Arrow (v.loc (s.perm ρ)) ((s.atSpot v).perm (v.loc ρ)) where
  __ := AddMonoidHom.id _
  cont := continuous_id
  comm g y := by
    ext i
    change ρ (v.hom g) (y (s (v.hom g)⁻¹ i)) = ρ _ (y (s (v.hom g⁻¹) i))
    rw [map_inv]

variable {s}

omit [IsTopologicalAddGroup M] in
lemma Branch.square (b : Branch s u x v w) (h : s.Stab u x)
    (hb : (s.atSpot v).Stab b.spot (s b.k x)) (ρ : Action G M) :
    (b.adjust ρ).pull.comp ((hb.eval _).comp ((s.changeSpot v ρ).pull.comp
      ((s.perm ρ).pull v.hom v.cont))) =
      ((u.loc ρ).pull w.hom w.cont).comp
        ((h.eval ρ).comp (Pull.twist (s.perm ρ) b.k⁻¹)) := by
  apply Pull.ext
  · intro g
    change v.hom (b.hom g) = (b.k⁻¹)⁻¹ * u.hom (w.hom g) * b.k⁻¹
    rw [← b.sq]; simp [mul_assoc]
  · intro f; simp; rfl

variable {I J : Type}

structure SplitSpot (s : GSet G X) (u : Spot G) (x : X)
    (v : Spot G) (w : I → Spot u.src) where
  piece : ∀ i, Branch s u x v (w i)
  stab : ∀ i, (s.atSpot v).Stab (piece i).spot (s (piece i).k x)
  cover : ∀ y, ∃ i g, s (v.hom g) (s (piece i).k x) = y
  uniq : ∀ i j g, s (v.hom g) (s (piece i).k x) = s (piece j).k x → i = j

structure Decomp (s : GSet G X) (u : Spot G) (x : X)
    (V : I → Spot G) (W : J → Spot u.src) where
  down : J → I
  split : ∀ i, SplitSpot s u x (V i) (fun j : {j // down j = i} => W j.val)

namespace SplitSpot
variable {w : I → Spot u.src} (d : SplitSpot s u x v w) (h : s.Stab u x)

def reps : (s.atSpot v).Reps (fun i => (d.piece i).spot) where
  pt i := s (d.piece i).k x
  cover := d.cover
  uniq := d.uniq
  stab := d.stab

def equiv0 (ρ : Action G M) :
    (v.loc (s.perm ρ)).invs ≃ (∀ i, ((w i).loc (u.loc ρ)).invs) :=
  (Equiv.ofBijective _ ((s.changeSpot v ρ).invs_bij IsEmbedding.id surjective_id)).trans
    ((Equiv.ofBijective _ (d.reps.bij_eval0 _)).trans (Equiv.piCongrRight fun i =>
      Equiv.ofBijective _ (((d.piece i).adjust ρ).invs_bij
        (d.piece i).adjust_emb (d.piece i).adjust_surj)))

def equiv1 (ρ : Action G M) :
    H1 (v.loc (s.perm ρ)) ≃ (∀ i, H1 ((w i).loc (u.loc ρ))) :=
  (Equiv.ofBijective _ ((s.changeSpot v ρ).h1_bij IsEmbedding.id surjective_id)).trans
    ((Equiv.ofBijective _ (d.reps.bij_eval1 _)).trans (Equiv.piCongrRight fun i =>
      Equiv.ofBijective _ (((d.piece i).adjust ρ).h1_bij
        (d.piece i).adjust_emb (d.piece i).adjust_surj)))

lemma square1 (z : H1 (s.perm ρ)) (i : I) :
    d.equiv1 ρ (v.h1 z) i = (w i).h1 ((h.eval ρ).h1 z) := by
  have e := congrArg (fun p => Pull.h1 p z)
    ((d.piece i).square h (d.stab i) ρ)
  simp [Pull.twist_h1] at e
  exact e

def equiv2 (ρ : Action G M) :
    H2 (v.loc (s.perm ρ)) ≃ (∀ i, H2 ((w i).loc (u.loc ρ))) :=
  (Equiv.ofBijective _ ((s.changeSpot v ρ).h2_bij IsEmbedding.id surjective_id)).trans
    ((Equiv.ofBijective _ (d.reps.bij_eval2 _)).trans (Equiv.piCongrRight fun i =>
      Equiv.ofBijective _ (((d.piece i).adjust ρ).h2_bij
        (d.piece i).adjust_emb (d.piece i).adjust_surj)))

lemma square2 (z : H2 (s.perm ρ)) (i : I) :
    d.equiv2 ρ (v.h2 z) i = (w i).h2 ((h.eval ρ).h2 z) := by
  have e := congrArg (fun p => Pull.h2 p z)
    ((d.piece i).square h (d.stab i) ρ)
  simp [Pull.twist_h2] at e
  exact e

end SplitSpot

def glue {Y : J → Type} (down : J → I) :
    (∀ i, ∀ j : {j // down j = i}, Y j.val) ≃ (∀ j, Y j) where
  toFun f j := f _ ⟨j,rfl⟩
  invFun f _ j := f j.val
  left_inv f := by
    funext i j
    rcases j with ⟨j,rfl⟩
    rfl
  right_inv _ := rfl

namespace Decomp
variable {V : I → Spot G} {W : J → Spot u.src}
  (d : Decomp s u x V W) (h : s.Stab u x)

def loc0 (ρ : Action G M) :
    (∀ i, ((V i).loc (s.perm ρ)).invs) ≃ (∀ j, ((W j).loc (u.loc ρ)).invs) :=
  (Equiv.piCongrRight fun i => (d.split i).equiv0 ρ).trans
    (glue (Y := fun j => ((W j).loc (u.loc ρ)).invs) d.down)

def loc1 (ρ : Action G M) :
    (∀ i, H1 ((V i).loc (s.perm ρ))) ≃ (∀ j, H1 ((W j).loc (u.loc ρ))) :=
  (Equiv.piCongrRight fun i => (d.split i).equiv1 ρ).trans
    (glue (Y := fun j => H1 ((W j).loc (u.loc ρ))) d.down)

lemma loc1_res (z : H1 (s.perm ρ)) :
    d.loc1 ρ (fun i => (V i).h1 z) =
      fun j => (W j).h1 ((h.eval ρ).h1 z) :=
  funext fun j => (d.split _).square1 h z ⟨j,rfl⟩

def loc2 (ρ : Action G M) :
    (∀ i, H2 ((V i).loc (s.perm ρ))) ≃ (∀ j, H2 ((W j).loc (u.loc ρ))) :=
  (Equiv.piCongrRight fun i => (d.split i).equiv2 ρ).trans
    (glue (Y := fun j => H2 ((W j).loc (u.loc ρ))) d.down)

lemma loc2_res (z : H2 (s.perm ρ)) :
    d.loc2 ρ (fun i => (V i).h2 z) =
      fun j => (W j).h2 ((h.eval ρ).h2 z) :=
  funext fun j => (d.split _).square2 h z ⟨j,rfl⟩

end Decomp

end GSet

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
