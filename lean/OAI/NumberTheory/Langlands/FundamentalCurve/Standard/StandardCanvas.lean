module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.SpanData.Span
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.CurveTransport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.TransportOne.Arrive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo

/-!
# The span of standard stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow CategoryTheory Shape

variable {k : Type} [Field k]

/-- Data tying together all the stages. -/
structure Canvas (k : Type) [Field k] where
  Wire : Type
  pool : Pool Wire
  d : Model k pool
  G : Ground
  A : Arena G
  F : Ground
  B : Arena F
  E : Nat.Primes → Type
  M : Type
  D : SpanData A d
  X : StageData E B d
  Y : Stage (fun _ : M => d)
  includes : D.Includes X
  pose : G.Z → M
  unary : Y.Unary D.sc pose
  flow (z : G.Z) : Y.Subst Y
  flow_one : flow 1 = .refl Y
  flow_mul (z w) : (flow z).trans (flow w) = flow (w*z)
  flow_act (z w) : pose (z*w) = (flow z).index (pose w)
  flow_refl (z i) : (flow z).ident i = .refl d

section
variable {G : Ground} {A : Arena G} {E : Nat.Primes → Type} {W : Type} {P : Pool W} {d : Model k P}
variable (X : StageData E A d) {S T U : Retained}

namespace StageData

/-- Combined deletion and time action. -/
abbrev move (h : S ⊆ T) (t : Time) :=
  (X.delete h).trans (X.turn T t.toAdd)

theorem move_one : X.move (Set.Subset.refl S) 1 = .refl (X.stage S) :=
  X.turn_zero S

theorem move_mul (h : S ⊆ T) (g : T ⊆ U) (t u : Time) :
    (X.move h t).trans (X.move g u) = X.move (h.trans g) (u*t) := by
  rw [mul_comm u t]
  exact congrArg ((X.delete (h.trans g)).trans) (X.turn_add U t.toAdd u.toAdd).symm

end StageData
end

namespace Canvas

variable (C : Canvas k)

abbrev poses : Shape → Type
  | left => C.M
  | mid _ => C.G.Z
  | right S => Kept C.E S.val

abbrev models : (i : Shape) → C.poses i → Model k C.pool
  | left => fun _ => C.d
  | mid _ => fun _ => C.d
  | right S => C.X.scope.models S.val

abbrev stage : (i : Shape) → Stage (C.models i)
  | left => C.Y
  | mid S => C.D.stage S.val
  | right S => C.X.stage S.val

abbrev K := C.G.K
abbrev Arrow := Shape.Arrow C.K

abbrev sub : {i j : Shape} → C.Arrow i j → (C.stage i).Subst (C.stage j)
  | left,left,f => C.flow (f.base.tag,f.tag)
  | mid _,mid _,f => C.D.motion f.base.base.ok (f.base.tag,f.tag)
  | right _,right _,f => C.X.move f.base.base.ok f.base.tag
  | mid S,left,f => (SpanData.left C.unary S.val).trans (C.flow (f.base.tag,f.tag))
  | mid S,right _,f => (C.includes.right S.val).trans (C.X.move f.base.base.ok f.base.tag)
  | left,mid _,f | left,right _,f | right _,left,f | right _,mid _,f =>
      False.elim f.base.base.ok

theorem sub_id (i) : C.sub (i := i) (𝟙 _) = .refl (C.stage i) := by
  cases i
  · exact C.flow_one
  · exact C.D.motion_one
  · exact C.X.move_one

theorem sub_comp {i j l} (f : C.Arrow i j) (g : C.Arrow j l) :
    (C.sub f).trans (C.sub g) = C.sub (f ≫ g) := by
  cases i <;> cases j <;> cases l <;>
    try exact False.elim f.base.base.ok
  all_goals try exact False.elim g.base.base.ok
  · exact C.flow_mul (f.base.tag,f.tag) (g.base.tag,g.tag)
  · rename_i S
    exact congrArg ((SpanData.left C.unary S.val).trans)
      (C.flow_mul (f.base.tag,f.tag) (g.base.tag,g.tag))
  · rename_i S T
    let z : C.G.Z := (f.base.tag,f.tag)
    let w : C.G.Z := (g.base.tag,g.tag)
    exact (congrArg (fun a => a.trans (C.flow w))
      (SpanData.left_square C.unary (S := S.val) (T := T.val) f.base.base.ok z (C.flow z)
        (C.flow_act z) (fun _ => C.flow_refl ..))).trans
      (congrArg ((SpanData.left C.unary S.val).trans) (C.flow_mul z w))
  · exact C.D.motion_trans f.base.base.ok g.base.base.ok (f.base.tag,f.tag) (g.base.tag,g.tag)
  · rename_i S T U
    exact (congrArg (fun a => a.trans (C.X.move (S := T.val) (T := U.val) g.base.base.ok g.base.tag))
      (C.includes.right_square (S := S.val) (T := T.val) f.base.base.ok (f.base.tag,f.tag))).trans
      (congrArg ((C.includes.right S.val).trans) (C.X.move_mul (T := T.val) f.base.base.ok
        g.base.base.ok f.base.tag g.base.tag))
  · rename_i S T U
    exact congrArg ((C.includes.right S.val).trans) (C.X.move_mul (T := T.val) f.base.base.ok
      g.base.base.ok f.base.tag g.base.tag)
  · rename_i S T U
    exact C.X.move_mul (T := T.val) f.base.base.ok g.base.base.ok f.base.tag g.base.tag

open Sites

def system : Record.System C.pool.κ (Aff k) (Action C.K) where
  chart i := (C.stage i.obj.obj).recordChart
  map f := (C.sub f).recordMap
  map_id i := congrArg Stage.Subst.recordMap (C.sub_id _)
  comp := by
    intro i j l f g
    rw [← C.sub_comp]; exact Stage.recordMap_comp ..

/-- Diagram of underlying stages, with actions. -/
abbrev sheet := C.system.pseudo (Record.transport ..)

abbrev deck : (i : Timed) → Overlay.DeckAt C.sheet i
  | ⟨.left⟩ => Overlay.canonical ..
  | ⟨.mid _⟩ => Overlay.canonical ..
  | ⟨.right S⟩ =>
    have : Subsingleton ((vertical C.K).G ⟨.right S⟩) := inferInstanceAs (Subsingleton Unit)
    Overlay.same ..

/-- **The standard span**, as a single pseudofunctor (thus with
comparison isomorphisms witnessing all functorialities).
On left and middle nodes this takes the quotient by the abstract K action;
on right nodes it keeps the stage itself (quotient by the trivial group).
Includes all deletion comparisons, flow, and coherences. -/
abbrev span : Pseudo k Timed := Overlay.pseudo C.deck

instance (i) : IsPrest (C.span.obj i) :=
  inferInstanceAs (IsPrest (C.deck i).deck.quot)

abbrev read : (i : Shape) → (C.stage i).Chart →ₐ[k] C.d.R
  | left => C.Y.read (C.pose 1)
  | mid S => C.D.read S.val
  | right S => C.X.read S.val

theorem injective (i) : Function.Injective (C.read i) := by
  cases i
  · exact C.unary.injective
  · exact C.D.injective _
  · exact C.X.injective _

theorem rat (i) (x) : C.D.sc.rat (C.read i x) := by
  cases i
  · exact C.unary.rat x
  · exact (C.D.ok ..).rat
  · exact (C.includes.ok (C.X.ok ..)).rat

private theorem read_left (z x) :
    ((C.flow z).ident (C.pose 1)).equiv
      (C.Y.read ((C.flow z).index (C.pose 1)) x) =
        C.D.sc.tr z (C.read left x) := by
  rw [C.flow_refl, ← C.flow_act, mul_one]; exact C.unary.read_pose ..

private theorem read_right (S : Cof) (z : C.G.Z) (x) :
    (C.X.stage S.val).read (.gen (0 + z.1.toAdd)) x =
      C.D.sc.tr z (C.read (right S) x) := by
  rw [zero_add,C.X.read_gen]
  exact (C.includes.tr (C.X.ok _ x).rat z).symm

variable {i j : Shape}

def label (f : C.Arrow i j) : C.G.Z :=
  (f.base.tag, Shape.toK C.K j f.tag)

theorem read_map (f : C.Arrow i j) (p x) :
    C.read i ((C.sub f).map p x) =
      C.d.move ((C.sub f).wireMove p) (C.D.sc.tr (C.label f) (C.read j x)) := by
  cases i <;> cases j <;> try exact False.elim f.base.base.ok
  · exact congrArg (C.d.move _) (C.read_left (C.label f) x)
  · exact congrArg (C.d.move _) (C.read_left (C.label f) x)
  · exact C.D.motion_read f.base.base.ok (C.label f) p x
  · exact congrArg (C.d.move _) (C.read_right _ (C.label f) x)
  · exact congrArg (C.d.move _) (C.read_right _ (C.label f) x)

theorem map_injective (f : C.Arrow i j) (p) : Function.Injective ((C.sub f).map p) := by
  intro x y h
  have e := congrArg (C.read i) h
  rw [C.read_map,C.read_map] at e
  have b := congrArg (C.D.sc.tr (C.label f)⁻¹) (C.d.move_injective _ e)
  rw [← C.D.sc.tr_mul _ _ (C.rat j x),← C.D.sc.tr_mul _ _ (C.rat j y),
    mul_inv_cancel, C.D.sc.tr_one (C.rat j x), C.D.sc.tr_one (C.rat j y)] at b
  exact C.injective j b

end Canvas

open Sites

section
variable {D E : Display k} (F : DisplayMap D E)

/-- The density assertions of the span theorem, in patch and equation terms. -/
structure Dominates : Prop where
  patch (U : E.Patch) : U.restrict F = ⊥ → U = ⊥
  eqn (I : E.Eqn) : I.restrict F = ⊥ → I = ⊥

structure DominatesByChart where
  x : D.Test
  y : E.Test
  test : F.obj x ⟶ y
  injective : Function.Injective (coeff (baseMap test))
  reaches (z : E.Test) : Nonempty (z ⟶ y)

theorem DominatesByChart.dominates (h : DominatesByChart F) : Dominates F where
  patch U e := by
    have a : U.on (F.obj h.x) = ⊥ := congrArg (fun W => W.on h.x) e
    rw [← U.map h.test] at a
    have b : U.on h.y = ⊥ := by
      apply bot_unique
      intro p hp
      have dense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
        (coeff (baseMap h.test)).toRingHom).mpr
        (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp h.injective).le bot_le)
      obtain ⟨q,hq⟩ := dense.exists_mem_open (U.on h.y).isOpen ⟨p,hp⟩
      have av : q ∈ preimage (baseMap h.test) (U.on h.y) := hq
      rw [a] at av; exact av
    exact Display.Patch.ext fun z => (U.map (h.reaches z).some).symm.trans
      (by rw [b,preimage_bot]; rfl)
  eqn I e := by
    have a : I.on (F.obj h.x) = ⊥ := congrArg (fun W => W.on h.x) e
    rw [← I.map h.test,Ideal.map_eq_bot_iff_of_injective h.injective] at a
    exact Display.Eqn.ext fun z => (I.map (h.reaches z).some).symm.trans
      (by rw [a,Ideal.map_bot]; rfl)

end

namespace Canvas
variable (C : Canvas k) {i j : Timed}

abbrev chart (i) : (C.span.obj i).Test :=
  (C.deck i).deck.incl.obj (C.stage i.obj).origin

theorem reaches (z : (C.span.obj i).Test) : Nonempty (z ⟶ C.chart i) :=
  ⟨(C.deck i).deck.incl.map (Record.Chart.toChart ((C.deck i).deck.up z))⟩

abbrev trans {i j : Shape} (f : C.Arrow i j) :=
  (Record.transport ..).one (C.sub f).recordMap

abbrev baseSub (f : i ⟶ j) := C.trans ((vertical C.K).lift f)

abbrev land (f : i ⟶ j) (p : (C.sub ((vertical C.K).lift f)).Record) :
    (C.span.map f).obj (C.chart i) ⟶ C.chart j :=
  (C.deck j).deck.incl.map ((C.baseSub f).sub p)

def chartDominates (f : i ⟶ j) : DominatesByChart (C.span.map f) where
  x := C.chart i
  y := C.chart j
  test := C.land f (C.baseSub f).plan
  reaches := C.reaches
  injective := by
    unfold land
    erw [DisplayMap.base_map,Record.TransportOne.base_sub]
    exact C.map_injective _ _

theorem dominates (f : i ⟶ j) : Dominates (C.span.map f) :=
  DominatesByChart.dominates _ (C.chartDominates f)

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
