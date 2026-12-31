module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Ascent

/-!
# Wires for moving echoes

To show a finite reader along a minimally moving echo is good for
an action, produce it as a test of a varying map into an auxiliary
emitter. Ask that

* the auxiliary emitter family has harmonic rank;
* the graph is good for the action.

This is called a wire. The property is stable under **any**
finite joins (without requiring harmonic intermediate lengths).
And if the final length is harmonic we can pass the goodness to
the finite reader.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN

variable {Ω : Type} {G : Geo finiteKit} {H : Submodule ℝ (Ω → ℝ)}
    {A : ALab finiteKit}
    [EmErrorTheorem] [Control G] [Split G]

def BeamGood (j : JAction G H) (x : Ω → Em G A) :=
  j.good (fun s => (x s).state)

structure EvenLight (H : Submodule ℝ (Ω → ℝ)) (x : Ω → Em G A) : Prop where
  low (s) : 0 ≤ x s
  cap : ∃ t, 0 ≤ t ∧ ∀ s, x s ≤ Em.c G A t
  rank : (fun s => rk (x s)) ∈ H


/-- Join rule required from the action calculus. -/
def Joins (j : JAction G H) : Prop :=
  ∀ {A : ALab finiteKit} {x y : Ω → Em G A} (_ : EvenLight H x) (_ : EvenLight H y),
    BeamGood j x → BeamGood j y → (fun s => rk (x s ⊔ y s)) ∈ H →
    BeamGood j (fun s => x s ⊔ y s)

open ALab (ofFinite)

variable {R D X Y : Type} [AddCommGroup R] [AddCommGroup D] [Finite D]
    [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y]
def graph (f : D →+ X) (x : Em G (ofFinite X)) : Em G (ofFinite (D × X)) :=
  Feed.graph Feed.ok (.exact _ (Echo.labHom f)) x

def sample (f : D →+ X) (x : Em G (ofFinite X)) :=
  Feed.exactVal (Echo.labHom f) x

/-- A test with harmonic auxiliary length and action-good graphs. -/
def Wired (j : JAction G H) (F : Ω → Echo G R) :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Finite X) (x : Ω → Em G (ofFinite X))
    (f : Ω → R →+ X),
    EvenLight H x ∧ (∀ s, F s = Echo.test (f s) (x s)) ∧
    ∀ (D : Type) [AddCommGroup D] [Finite D] (p : R →+ D) (_ : Function.Surjective p)
      (g : Ω → D →+ X), (∀ s, (g s).comp p = f s) →
      BeamGood j (fun s => graph (g s) (x s))

variable {j : JAction G H} {x : Ω → Em G (ofFinite X)} {y : Ω → Em G (ofFinite Y)}

lemma EvenLight.pair' (hx : EvenLight H x) (hy : EvenLight H y) :
    EvenLight H (fun s => (x s).pair (y s)) where
  low s := (Em.pair_zero ..).ge.trans (Em.pair_mono (hx.low s) (hy.low s))
  cap := by
    obtain ⟨t,ht,k⟩ := hx.cap
    obtain ⟨u,_,l⟩ := hy.cap
    refine ⟨max t u, le_max_of_le_left ht, fun s => ?_⟩
    rw [← Em.pair_c]
    exact Em.pair_mono ((k s).trans (Em.c_le_c _ _ (le_max_left ..)))
      ((l s).trans (Em.c_le_c _ _ (le_max_right ..)))
  rank := by simp only [Em.rk_pair]; exact H.add_mem hx.rank hy.rank

lemma EvenLight.pair (hx : EvenLight H x) (hy : EvenLight H y) :
    EvenLight (A := ofFinite (X × Y)) H (fun s => (x s).pair (y s)) := hx.pair' hy

lemma EvenLight.graph' (hx : EvenLight H x) (f : Ω → D →+ X) :
    EvenLight H (fun s => graph (f s) (x s)) where
  low s := Feed.graph_nonneg Feed.ok (.exact _ (Echo.labHom (f s))) (hx.low s)
  cap :=
    let ⟨_,ht,h⟩ := hx.cap
    ⟨_,ht,fun s => Feed.graph_cap Feed.ok (.exact _ (Echo.labHom (f s))) ht (h s)⟩
  rank := by convert hx.rank using 1; exact funext fun s => Feed.rank_graph Feed.ok (.exact _ (Echo.labHom (f s))) (x s)

lemma EvenLight.sample' (hx : EvenLight H x) (f : D →+ X) (hf : Function.Surjective f) :
    EvenLight H (fun s => sample f (x s)) where
  low _ := Feed.nonneg ..
  cap :=
    let ⟨_,ht,h⟩ := hx.cap
    ⟨_,ht,fun s => Feed.cap _ _ ht (h s)⟩
  rank := (funext fun s => (Feed.quot_rank (Echo.flag f hf) (hx.low s)).2) ▸ hx.rank

lemma sample_iff (hx : ∀ s, 0 ≤ x s) (f : D →+ X) (hf : Function.Surjective f) :
    BeamGood j (fun s => sample f (x s)) ↔ BeamGood j x := by
  let F := Echo.flag f hf
  constructor
  · intro h
    refine j.left (y := fun _ => (0 : State G (ofFinite f.ker).lab))
      (j.congr (j.push F.coord h) (fun s => ?_))
    erw [Feed.split F (hx s), push_push_symm]
  · intro h
    exact j.congr (j.push F.coord.symm (j.tens h (j.zero _)))
      (fun s => (Feed.split F (hx s)).symm)
private def left : D × (X × Y) →+ D × X :=
  (.prod (.fst ..) ((AddMonoidHom.fst ..).comp (.snd ..)))
private def right : D × (X × Y) →+ D × Y :=
  (.prod (.fst ..) ((AddMonoidHom.snd ..).comp (.snd ..)))

lemma graph_pos (f : D →+ X) {x : Em G (ofFinite X)} (hx : 0 ≤ x) :
    0 ≤ graph f x :=
  Feed.graph_nonneg Feed.ok (.exact _ (Echo.labHom f)) hx

open Lab (Map) in
lemma graph_emit (f : D →+ X) (x : Em G (ofFinite X))
    {A : Lab finiteKit} {w : State G A} (hw : LowAll w 0)
    (k : Map A (ofFinite (D × X)).lab) :
    Emit (ofFinite (D × X)) k w (graph f x).state ↔
      Emit (ofFinite X) ⟨fun a => (k a).2 + f (k a).1, trivial⟩ w x.state :=
  (Feed.emit_graph Feed.ok (.exact _ (Echo.labHom f)) x
    ⟨fun a => (k a).1, trivial⟩ ⟨fun a => (k a).2, trivial⟩).trans
      (and_iff_right (hw _ _))

private lemma graph_pair' (g : D →+ X × Y)
    {x : Em G (ofFinite X)} {y : Em G (ofFinite Y)} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    graph g (x.pair y) =
      sample left (graph ((AddMonoidHom.fst ..).comp g) x) ⊔
      sample right (graph ((AddMonoidHom.snd ..).comp g) y) := by
  refine Feed.eq (graph_pos _ ((Em.pair_zero ..).ge.trans (Em.pair_mono hx hy)))
    (le_sup_of_le_left (Feed.nonneg ..)) ?_
  intro A w k hw
  erw [graph_emit _ _ hw,Em.emit_sup]
  unfold sample Feed.exactVal
  rw [Feed.emit_val_iff _ _ _ hw, Feed.emit_val_iff _ _ _ hw,
    graph_emit _ _ hw, graph_emit _ _ hw]
  exact Em.emit_pair_iff (x:=x) (y:=y) (z:=w) (f:=⟨fun a => (k a).2 + g (k a).1,trivial⟩)
lemma Joins.combine (h : Joins j) {x y z : Ω → Em G A} (hx : EvenLight H x)
    (hy : EvenLight H y) (gx : BeamGood j x) (gy : BeamGood j y)
    (hz : (fun s => rk (z s)) ∈ H) (e : ∀ s, z s = x s ⊔ y s) :
    BeamGood j z :=
  funext e ▸ h hx hy gx gy (by simpa only [e] using hz)

namespace Wired

variable {P Q : Ω → Echo G R}


set_option backward.isDefEq.respectTransparency.types false in
omit [EmErrorTheorem] [Control G] [Split G] in
private lemma test (f : R →+ X) (f' : R →+ Y)
    (x : Em G (ofFinite X)) (y : Em G (ofFinite Y)) :
    Echo.test f x ⊔ Echo.test f' y = Echo.test (f.prod f') (x.pair y) := by
    refine Echo.ext_low (fun _ a b l => ?_)
    simp only [Echo.reads_sup,Echo.reads_test, imp_iff_right l]
    exact (Em.emit_pair_iff (x:=x) (y:=y) (z:=a)
      (f:=⟨fun u => ((f).prod (f')) (b u), trivial⟩)).symm


private lemma combineSample (h : Joins j)
    (hx : EvenLight H x) (hy : EvenLight H y) (a : BeamGood j x) (b : BeamGood j y)
    {l : D →+ X} {r : D →+ Y} (hl : Function.Surjective l) (hr : Function.Surjective r)
    {z : Ω → Em G (ofFinite D)} (hz : EvenLight H z)
    (e : ∀ s, z s = sample l (x s) ⊔ sample r (y s)) :
    BeamGood j z :=
  Joins.combine h (hx.sample' l hl) (hy.sample' r hr)
    ((sample_iff hx.low l hl).mpr a) ((sample_iff hy.low r hr).mpr b) hz.rank e

private lemma both (h : Joins j) (hx : EvenLight H x) (hy : EvenLight H y)
    (g : Ω → D →+ X × Y)
    (u : BeamGood j (fun s => graph ((AddMonoidHom.fst ..).comp (g s)) (x s)))
    (v : BeamGood j (fun s => graph ((AddMonoidHom.snd ..).comp (g s)) (y s))) :
    BeamGood j (fun s => graph (g s) ((x s).pair (y s))) := by
  let i s := (AddMonoidHom.fst X Y).comp (g s)
  let k s := (AddMonoidHom.snd X Y).comp (g s)
  have sl : Function.Surjective (left (D := D) (X := X) (Y := Y)) :=
    fun z => ⟨(z.1,z.2,0),rfl⟩
  have sr : Function.Surjective (right (D := D) (X := X) (Y := Y)) :=
    fun z => ⟨(z.1,0,z.2),rfl⟩
  have a := hx.graph' i
  have b := hy.graph' k
  exact combineSample h a b u v sl sr ((hx.pair hy).graph' g)
    (fun s => graph_pair' (g s) (hx.low s) (hy.low s))

lemma sup (h : Joins j) (u : Wired j P) (v : Wired j Q) :
    Wired j (P ⊔ Q) := by
  obtain ⟨X,_,_,x,f,hx,ex,gx⟩ := u
  obtain ⟨Y,_,_,y,f',hy,ey,gy⟩ := v
  refine ⟨X × Y, inferInstance,inferInstance,
    fun s => (x s).pair (y s), fun s => (f s).prod (f' s), hx.pair hy, ?_, ?_⟩
  · intro s
    rw [Pi.sup_apply,ex,ey]
    exact test ..
  intro D _ _ p hp g hg
  let i s := (AddMonoidHom.fst X Y).comp (g s)
  let k s := (AddMonoidHom.snd X Y).comp (g s)
  refine both h hx hy g (gx D p hp i ?_) (gy D p hp k ?_)
  · intro s; dsimp only [i]; rw [AddMonoidHom.comp_assoc,hg]; rfl
  · intro s; dsimp only [k]; rw [AddMonoidHom.comp_assoc,hg]; rfl


lemma bot (j : JAction G H) :
    Wired j (⊥ : Ω → Echo G R) := by
  let e := Em.c G (ofFinite Unit) 0
  refine ⟨Unit, inferInstance, inferInstance, fun _ => e, fun _ => 0,
    ⟨fun _ => (Em.c_zero ..).ge, ⟨0, le_rfl, fun _ => le_rfl⟩, j.const_mem _⟩, ?_, ?_⟩
  · intro s
    exact (Echo.rep_bot (p := (0 : R →+ Unit)) (fun _ => ⟨0,rfl⟩)).eqn.symm
  · intro D _ _ _ _ g _
    have z s : graph (g s) e = graph (0 : D →+ Unit) e :=
      congrArg (graph · e) (AddMonoidHom.ext fun _ => rfl)
    simp only [z]
    exact j.const _

lemma sum (h : Joins j) {ι : Type*} (s : Finset ι) (f : ι → Ω → Echo G R)
    (w : ∀ i, Wired j (f i)) :
    Wired j (fun z => s.sup (fun i => f i z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact bot j
  | insert i s _ ih => simp only [Finset.sup_insert]; exact sup h (w i) ih

omit [EmErrorTheorem] in
private lemma cover [AddGroup.FG R] {p : R →+ D} (hp : Function.Surjective p)
    (f : Ω → R →+ X) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (r : R →+ T) (_ : Function.Surjective r)
      (v : T →+ D) (_ : Function.Surjective v) (_ : v.comp r = p)
      (g : Ω → T →+ X), ∀ s, (g s).comp r = f s := by
  have : Finite (R →+ X) := by
    obtain ⟨M,h,m⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG R)
    have := m.fintype
    exact Finite.of_injective (fun g (x : M) => g x)
      (fun _ _ e => AddMonoidHom.eq_of_eqOn_dense h (fun x hx => congrFun e ⟨x,hx⟩))
  let e : R →+ ((R →+ X) → X) :=
    { toFun := fun x g => g x
      map_zero' := funext fun g => map_zero g
      map_add' := fun _ _ => funext fun _ => map_add .. }
  let t := p.prod e
  let v : t.range →+ D := (AddMonoidHom.fst ..).comp t.range.subtype
  refine ⟨t.range,inferInstance,inferInstance,t.rangeRestrict,
    t.rangeRestrict_surjective,v,?_,rfl,fun s =>
      { toFun := fun x => x.val.2 (f s)
        map_zero' := rfl
        map_add' := fun _ _ => rfl },fun _ => rfl⟩
  intro d
  obtain ⟨x,rfl⟩ := hp d
  exact ⟨t.rangeRestrict x, rfl⟩

private lemma harvest (h : Joins j) (g : Ω → D →+ X)
    (hx : EvenLight H x) (w : BeamGood j (fun s => graph (g s) (x s)))
    (r : (fun s => rk (sample (g s) (x s))) ∈ H) :
    BeamGood j (fun s => sample (g s) (x s)) := by
  obtain ⟨t,ht,k⟩ := hx.cap
  let v := Em.c G (ofFinite X) t
  let u := Em.c G (ofFinite D) 0
  have vo : EvenLight H (fun _ => v) :=
    ⟨fun _ => (Em.c_zero ..).ge.trans (Em.c_le_c _ _ ht),
      ⟨_,ht,fun _ => le_rfl⟩,j.const_mem _⟩
  have uo : EvenLight H (fun _ => u) :=
    ⟨fun _ => (Em.c_zero ..).ge, ⟨0,le_rfl,fun _ => le_rfl⟩,j.const_mem _⟩
  have y : BeamGood (A := ofFinite (D × X)) j (fun s => (sample (g s) (x s)).pair v) := by
    refine h.combine (hx.graph' g) (uo.pair vo) w (j.const _) ?_ ?_
    · change (fun s => rk ((sample (g s) (x s)).pair v)) ∈ H
      simp only [Em.rk_pair]
      exact H.add_mem r (j.const_mem _)
    · exact fun s => (Feed.pad Feed.ok (.exact _ (Echo.labHom (g s))) (k s)).symm
  exact j.left (y := fun _ => v.state) y

attribute [local instance] Echo.sound

lemma smooth (h : Joins j) [AddGroup.FG R] (u : Wired j P)
    (l : (fun s => (P s).len) ∈ H) :
    Smooth j P := by
  intro D _ _ p kp
  by_cases hp : Function.Surjective p
  swap
  · exact j.congr (j.zero _) (fun s => (hp (kp s).rep.surj).elim)
  obtain ⟨X,_,_,x,f,hx,e,a⟩ := u
  obtain ⟨T,_,_,r,hr,v,hv,b,g,c⟩ := cover hp f
  have d (s) : (P s).Rep r (sample (g s) (x s)) := by
    rw [e, ← c]
    exact Echo.test_feed hr _ _
  apply (sample_iff (x := fun s => (P s).view p)
    (fun s => (kp s).rep.nonneg) v hv).mp
  have k : BeamGood j (fun s => sample (g s) (x s)) := by
    refine harvest h g hx (a T r hr g c) ?_
    simpa only [fun s => (d s).size.1] using l
  exact j.congr k (fun s =>
    congrArg Em.state ((d s).uniq ((kp s).rep.feed hr b)))

end Wired
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
