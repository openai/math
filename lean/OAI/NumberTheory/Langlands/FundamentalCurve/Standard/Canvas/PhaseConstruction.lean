module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Events.Signal.Signals
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Ceremony

/-!
# Construction of coherent phases from dial labs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Classical CategoryTheory Shape Filter Topology Set

variable {k : Type} [Field k]

namespace Canvas

variable (C : Canvas k)

/-- Pullback generically along a placement. -/
def climb {i j} (f : C.Arrow i j) (p : C.Plan f) (x) :=
  C.d.move (C.rm f p) (C.D.sc.tr (C.label f) x)

theorem climb_zero {i j} (f : C.Arrow i j) (p) :
    C.climb f p 0 = 0 := by
  unfold climb; rw [C.D.sc.tr_zero, map_zero]

theorem climb_mul {i j} (f : C.Arrow i j) (p)
    {x y} (hx : C.D.sc.rat x) (hy : C.D.sc.rat y) :
    C.climb f p (x*y) = C.climb f p x * C.climb f p y := by
  unfold climb; rw [C.D.sc.mul.tr _ hx hy,map_mul]

theorem climb_read {i j} (f : C.Arrow i j) (p x) :
    C.climb f p (C.read j x) = C.read i ((C.sub f).map p x) :=
  (C.read_map f p x).symm

/-- Pure-time propagation composes independent of deck tag. -/
theorem rotate_comp {i j l} (f : C.Arrow i j) (g : C.Arrow j l)
    (p : C.Plan f) (q : C.Plan g) (u : C.Dial) {d} (r : C.D.sc.rat (u d)) :
    C.rotate f p (C.rotate g q u) d =
      C.rotate (f ≫ g) (C.system.composePlan rfl p q) u d := by
  let t : ℝ := f.base.tag.toAdd
  let s : ℝ := g.base.tag.toAdd
  change
    C.d.move (C.rm f p) (C.D.sc.tr (time _ t)
      (C.d.move (C.rm g q) (C.profile (u d) s))) =
      C.d.move (C.rm f p * C.rm g q) (C.profile (u d) (s+t))
  have r' : C.D.sc.rat (C.profile (u d) s) := C.D.sc.rat_tr _ r
  rw [(C.D.sc.pres_move _).tr _ r',add_comm s t,C.profile_add r,C.d.move_mul]

namespace Lab

variable {C} {L : C.Lab} {R S T : Cof}

namespace Flag

/-- Observation of a flag placed in a middle stage. -/
def signal (a : L.Flag S T) (ha : S.val ⊆ T.val)
    (f : C.Arrow (mid R) (right S)) (p : C.Plan f) : L.toEvents.Signal (mid R) T where
  u := C.rotate f p a.u
  tests := (L.unary (L.advance a.stock ..) _).toTests
  obs m := by
    obtain ⟨x,_,e⟩ := a.mixed ha f p m
    exact ⟨_,e⟩

/-- Value of a mixed placement. -/
abbrev value (a : L.Flag S T) (ha : S.val ⊆ T.val)
    (f : C.Arrow (mid R) (right S)) (p : C.Plan f) :=
  (a.signal ha f p).value

theorem weaken_value {T' : Cof} (a : L.Flag S T) (ha : S.val ⊆ T.val) (inc : T.val ⊆ T'.val)
    (f : C.Arrow (mid R) (right S)) (p x) :
    (a.weaken (R := T') inc).value (ha.trans inc) f p x =
      C.D.circles.forward inc (a.value ha f p x) :=
  Events.Signal.forward _ inc _ (fun _ _ => rfl) _

theorem pull_value (h : C.Solid) (a : L.Flag S T) (ha : S.val ⊆ T.val)
    {U} (f : C.Arrow (mid R) (right U)) (g : C.Arrow (right U) (right S)) (p q x) :
    (a.pull h ha g q).value ((show U.val ⊆ S.val from g.base.base.ok).trans ha) f p x =
      a.value ha (f ≫ g) (C.system.composePlan rfl p q) x :=
  Events.Signal.same _ _ (fun _ m => C.rotate_comp _ _ _ _ _
    ((L.unary a.stock T).hard m).rat) _

theorem climb_slide {U} (a : L.Flag S T)
    (f : C.Arrow (mid R) (mid U)) (g : C.Arrow (mid U) (right S))
    (p q) {d} (m : L.reg T d) :
    C.climb f p (C.rotate g q a.u d) =
      C.rotate (f ≫ g) (C.system.composePlan rfl p q) a.u ((· * f.tag⁻¹) ⁻¹' d) := by
  have e : C.label f = (1,f.tag) * time C.G f.base.tag.toAdd :=
    Prod.ext (one_mul _).symm (mul_one _).symm
  have v := L.unary (L.advance a.stock g.base.tag.toAdd (C.rm g q)) T
  change L.toEvents.Unary _ _ (C.rotate g q a.u) at v
  rw [climb,e,C.D.sc.tr_mul _ _ (v.hard m).rat,v.cov m]
  exact C.rotate_comp _ _ _ _ _ (((L.unary a.stock T).hard (L.slide _ m)).rat)

theorem through {U} (a : L.Flag S T) (ha : S.val ⊆ T.val)
    (f : C.Arrow (mid R) (mid U)) (g : C.Arrow (mid U) (right S))
    (p q x) :
    a.value ha (f ≫ g) (C.system.composePlan rfl p q) x =
      a.value ha g q (C.image f p x) * C.proj T f.tag := by
  let A := a.signal ha g q
  let B := a.signal ha (f ≫ g) (C.system.composePlan rfl p q)
  suffices A.value (C.image f p x) = B.value x * (C.proj T f.tag)⁻¹ from
    ((congrArg (· * C.proj T f.tag) this).trans (inv_mul_cancel_right ..)).symm
  apply A.eq
  intro d m hx
  have e := congrArg (C.climb f p) (A.read m)
  rw [C.climb_read] at e
  have u := B.on_of_read x (L.slide _ m) (e.trans (a.climb_slide f g p q m)) hx
  refine map_mem_closure (f := fun v => v * (C.proj T f.tag)⁻¹) (by fun_prop)
    (B.here x _ (L.slide _ m) u) ?_
  rintro _ ⟨v,t,rfl⟩
  exact ⟨_, t, by simp⟩

end Flag

section

/-- Signal of the relative phase (scalar). -/
def relative (h : C.Solid) (ha : S.val ⊆ T.val)
    (a b : L.Flag S T) {w} (r : L.toEvents.Pair T a.i b.i a.u b.u w) : L.toEvents.Signal (right S) T where
  u := w
  tests := r.toTests
  obs m := by
    obtain ⟨x,_,e⟩ := L.write_ratio h ha a b r m
    exact ⟨_,e⟩

variable (h : C.Solid) (ha : S.val ⊆ T.val)
  (a b : L.Flag S T) {w} (r : L.toEvents.Pair T a.i b.i a.u b.u w)

theorem mixed_nonzero (f : C.Arrow (mid R) (right S)) (p x)
    {D E d} (m : L.reg T D) (n : L.reg T E) (e : L.reg T d)
    (A : (a.signal ha f p).On x D)
    (B : (b.signal ha f p).On x E)
    (W : (relative h ha a b r).On (C.image f p x) d) :
    a.u D * b.u E * w d ≠ 0 := by
  let X := (a.signal ha f p).elt D
  let Y := (b.signal ha f p).elt E
  let Z := (C.sub f).map p ((relative h ha a b r).elt d)
  have Xr : C.read (mid R) X = C.climb f p (a.u D) :=
    (a.signal ha f p).read m
  have Yr : C.read (mid R) Y = C.climb f p (b.u E) :=
    (b.signal ha f p).read n
  have Zr : C.read (mid R) Z = C.climb f p (w d) :=
    (C.climb_read ..).symm.trans (congrArg (C.climb f p) ((relative h ha a b r).read e))
  have nz : X * Y * Z ∉ x.asIdeal := by
    rw [x.isPrime.mul_mem_iff_mem_or_mem,x.isPrime.mul_mem_iff_mem_or_mem]
    exact not_or.mpr ⟨not_or.mpr ⟨A,B⟩,W⟩
  intro zero
  have ax := ((L.unary a.stock T).hard m).rat
  have by' := ((L.unary b.stock T).hard n).rat
  have wz := (h.hard (r.scalar e)).rat
  have : X*Y*Z = 0 := C.injective _ (by
    rw [map_zero,map_mul,map_mul,Xr,Yr,Zr, ← C.climb_mul _ _ ax by',
      ← C.climb_mul _ _ (C.D.sc.mul.rat ax by') wz, zero, C.climb_zero])
  rw [this] at nz
  exact nz x.asIdeal.zero_mem

theorem relative_value (f : C.Arrow (mid R) (right S)) (p x) :
    (relative h ha a b r).value (C.image f p x) =
      a.value ha f p x * (b.value ha f p x)⁻¹ := by
  apply (relative h ha a b r).eq
  intro d e W
  rw [mem_closure_iff_nhds]
  intro V hv
  obtain ⟨_,j,_,k,bx⟩ := mem_nhds_prod_iff.mp
    ((continuous_fst.mul continuous_snd.inv).continuousAt (x :=
      (a.value ha f p x,b.value ha f p x)) hv)
  obtain ⟨_,m,A,c⟩ := (a.signal ha f p).near x j
  obtain ⟨_,n,B,c'⟩ := (b.signal ha f p).near x k
  obtain ⟨y,hy,z,hz,t⟩ := r.ratio m n e (mixed_nonzero h ha a b r f p x m n e A B W)
  refine ⟨C.proj T (y*z⁻¹),?_,⟨_,t,rfl⟩⟩
  rw [map_mul,map_inv]
  exact @bx (C.proj T y,C.proj T z) ⟨c _ hy,c' _ hz⟩

end

open Cardinal in
/-- A comparison of flags, even if they happen to live on the same row. -/
theorem edge_exists (h : C.Solid) (ha : S.val ⊆ T.val) (a b : L.Flag S T) :
    ∃ m : C(C.Space (right S), C.GroupAt T),
      ∀ {R} (f : C.Arrow (mid R) (right S)) p x, m (C.image f p x) =
        a.value ha f p x * (b.value ha f p x)⁻¹ := by
  by_cases n : a.i ≠ b.i
  · obtain ⟨_,r⟩ := L.pair a.stock b.stock n T
    exact ⟨_,relative_value h ha a b r⟩
  obtain ⟨z,nz⟩ := L.fresh h S {a.i} (by
    rw [mk_singleton]; exact one_lt_aleph0.trans (aleph0_lt_continuum.trans C.pool.large))
  let c : L.Flag S T := z.weaken ha
  have i : a.i ≠ c.i := Ne.symm nz
  have j : b.i ≠ c.i := by rw [← not_not.mp n]; exact i
  obtain ⟨_,r⟩ := L.pair a.stock c.stock i T
  obtain ⟨_,s⟩ := L.pair c.stock b.stock j.symm T
  refine ⟨(relative h ha a c r).value * (relative h ha c b s).value,fun f p x => ?_⟩
  rw [ContinuousMap.mul_apply, relative_value, relative_value, mul_assoc, inv_mul_cancel_left]

/-- Continuous edge. -/
def edge (h : C.Solid) (ha : S.val ⊆ T.val) (a b : L.Flag S T) :=
  (edge_exists h ha a b).choose

theorem edge_value (h : C.Solid) (ha : S.val ⊆ T.val) (a b : L.Flag S T)
    (f : C.Arrow (mid R) (right S)) (p x) :
    edge h ha a b (C.image f p x) =
      a.value ha f p x * (b.value ha f p x)⁻¹ :=
  (edge_exists h ..).choose_spec ..

end Lab

/-- A choice of lab and flags. -/
structure Baton (C : Canvas k) where
  solid : C.Solid
  lab : C.Lab
  anchor (S) : lab.Flag S S

/-- A single reference carrier across all stages. -/
def Baton.Single {C : Canvas k} (b : C.Baton) : Prop :=
  ∃ i u, ∀ S, (b.anchor S).i = i ∧ (b.anchor S).u = u

section
variable {C} (L : C.Lab) (h : C.Solid)

open Cardinal in
include h in
theorem Lab.anchor_exists :
    ∃ a : ∀ S, L.Flag S S, ∃ i u, ∀ S, (a S).i = i ∧ (a S).u = u := by
  obtain ⟨i, u, _, a, e⟩ := L.flags h ∅ (by
    rw [mk_eq_zero _]; exact zero_lt_one.trans
      (one_lt_aleph0.trans (aleph0_lt_continuum.trans C.pool.large)))
  exact ⟨a, i, u, e⟩

def Lab.baton : C.Baton := ⟨h, L, (L.anchor_exists h).choose⟩

theorem Lab.single : (L.baton h).Single := (L.anchor_exists h).choose_spec

end

namespace Baton

variable {C} (b : C.Baton)

set_option backward.isDefEq.respectTransparency.types false in
def phases : C.Phases where
  unary {_ T} f p := (b.anchor T).value (by rfl) f p
  ratio {S T} f p :=
    let h : S.val ⊆ T.val := f.base.base.ok
    Lab.edge b.solid h ((b.anchor T).pull b.solid (by rfl) f p) ((b.anchor S).weaken h)
  left f g p q x := (b.anchor _).through _ f g p q x
  right f g p q x := by
    rw [Lab.edge_value,Lab.Flag.pull_value b.solid _ _ _ _,Lab.Flag.weaken_value _ (by rfl)]
    exact (inv_mul_cancel_right ..).symm

end Baton
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
