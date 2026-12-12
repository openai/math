module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Steps
public import OAI.Combinatorics.DirectedWalk
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.FiniteCover
import OAI.NumberTheory.Transcendence.Schanuel.Places.Height

/-!
# Construction of an itinerary

Choose waypoints continuously in the initial vertex, compatibly with Galois
action. Join them by travel steps and insert rank-one operations that realize
the desired permutation.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Filter Topology

variable {P : Pole} {ι : Type} {d : ℕ}

@[expose] public section

abbrev Tip (P : Pole) := Dot P × ℂ

def Vertex.tip (X : Vertex P ι) (k : Coord ι) : Tip P :=
  (X.site k, X.slope k)

theorem Vertex.cont_tip (k : Coord ι) :
    Continuous (fun X : Vertex P ι => X.tip k) :=
  ((continuous_apply k).comp continuous_fst).prodMk
    ((continuous_apply k).comp continuous_snd)

/-- A Galois-compatible rule for selecting a tip. -/
structure Atom (P : Pole) (ι : Type) where
  showTip : Vertex P ι → Tip P
  cont : Continuous showTip
  gal {σ X Y} (h : Vertex.Rel σ X Y) (hi : σ Complex.I = Complex.I) :
    Dot.Rel σ (showTip X).1 (showTip Y).1 ∧ σ (showTip X).2 = (showTip Y).2
  bound : ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r →
    μ.h (showTip X).1.z ≤ r ∧ μ.h (showTip X).2 ≤ r

noncomputable def Atom.slot (k : Coord ι) : Atom P ι where
  showTip X := X.tip k
  cont := Vertex.cont_tip k
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

noncomputable def Atom.wound (k : Coord ι) (g : Loop P) : Atom P ι where
  showTip X := ((X.site k).twist g, X.slope k)
  cont := ((Dot.continuous_twist _).comp (Vertex.cont_tip k).fst).prodMk
    (Vertex.cont_tip k).snd
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

/-- Waypoint: one rule for each target. -/
abbrev Port (P : Pole) (ι : Type) := ι → Atom P ι

namespace Port

noncomputable def read (m : Port P ι) : Coord ι → Atom P ι
  | (j,false) => .slot (j,false)
  | (j,true) => m j

noncomputable def post (m : Port P ι) (X : Vertex P ι) : Vertex P ι :=
  (fun k => ((m.read k).showTip X).1, fun k => ((m.read k).showTip X).2)

theorem tip_post (m : Port P ι) (X) (k) :
    (m.post X).tip k = (m.read k).showTip X := rfl

theorem cont (m : Port P ι) : Continuous m.post :=
  (continuous_pi fun k => (m.read k).cont.fst).prodMk
    (continuous_pi fun k => (m.read k).cont.snd)

theorem rel (m : Port P ι) {σ X Y} (h : Vertex.Rel σ X Y)
    (hi : σ Complex.I = Complex.I) :
    Vertex.Rel σ (m.post X) (m.post Y) :=
  ⟨fun k => ((m.read k).gal h hi).1, fun k => ((m.read k).gal h hi).2⟩

theorem height [Finite ι] (m : Port P ι) :
    ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r → (m.post X).HasHeight μ r := by
  filter_upwards [eventually_all.mpr (fun k => (m.read k).bound)]
    with r hr μ X hx k using hr k μ X hx

noncomputable def origin : Port P ι := fun j => .slot (j,true)

theorem post_origin (X : Vertex P ι) : origin.post X = X := by
  apply Prod.ext <;> funext ⟨j,b⟩ <;> cases b <;> rfl

noncomputable def fold (g : ι → Loop P) : Port P ι :=
  fun j => .wound (j,false) (g j)⁻¹

theorem folds (g : ι → Loop P) (X) :
    ((fold g).post X).site.Folds g := fun _ => rfl

theorem folds_eval (g : ι → Loop P) {X s} (h : ((fold g).post X).Sees s) :
    (((fold g).post X).eval s).Folds g :=
  fun j => Dot.go_twist _ (h.atDot (j,false))

end Port

/-! ## Valid legs -/

/-- Shortness conditions. -/
structure Stitch (h : ℝ) (t u : Tip P) : Prop where
  src : Meromorphic.Core P.line h t.1.z
  dst : Meromorphic.Core P.line h u.1.z
  slope : ‖t.2‖ ≤ Real.exp h
  slope' : ‖u.2‖ ≤ Real.exp h
  gap : dist u.1.z t.1.z ≤ Real.exp (-1000*h)
  sees : t.1.Sees u.1.z
  go : t.1.go u.1.z = u.1

def Short (t u : Tip P) : Prop :=
  ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ a in 𝓝 (t,u), Stitch h a.1 a.2

/-- Validity of a travel at X. -/
structure Travel (X : Vertex P ι) (m n : Port P ι) (j : ι) : Prop where
  same k : k ≠ (j,true) → m.read k = n.read k
  short : Short ((m.post X).tip (j,true)) ((n.post X).tip (j,true))

theorem Travel.replace {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y) :
    Replace j (m.post Y).site (n.post Y).site := by
  intro k hk
  change ((m.read k).showTip Y).1 = ((n.read k).showTip Y).1
  rw [T.same k hk]

theorem Travel.replace_eval {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y s) :
    Replace j ((m.post Y).eval s) ((n.post Y).eval s) := by
  intro k hk
  exact congrArg (fun w : Atom P ι =>
    (w.showTip Y).1.go ((w.showTip Y).1.z + s * (w.showTip Y).2)) (T.same k hk)

def Leg.Valid [Fintype ι] [DecidableEq ι] (X : Vertex P ι) : Leg (Port P ι) d ι → Prop
  | travel m n j => Travel X m n j
  | pull m _ v => ∃ g, m = Port.fold g ∧ v = bettiTensor ℤ d g
  | reflect _ => True

end

/-! ## Rich supply of tips -/

namespace Itinerary

/-- Constants usable in atom rules. -/
def flat : Subfield ℂ where
  carrier := {z | (∀ σ : Gal(ℂ/ℚ), σ Complex.I = Complex.I → σ z = z) ∧
    ∃ r : ℝ, ∀ μ : Places.Law, μ.h z ≤ r}
  zero_mem' := ⟨by simp, 0, by simp⟩
  one_mem' := ⟨by simp, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_add,hx σ h,hy σ h],
      Real.log 2 + (a+b), fun μ =>
        (μ.h_add _ _).trans (by gcongr; exacts [ha μ, hb μ])⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_mul,hx σ h,hy σ h],
      a+b, fun μ => (μ.h_mul _ _).trans (add_le_add (ha μ) (hb μ))⟩
  neg_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_neg,hx σ h],a,by simpa⟩
  inv_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_inv₀,hx σ h],a,by simpa⟩

theorem dense_flat : Dense (flat : Set ℂ) := by
  have hi : Complex.I ∈ flat := by
    refine ⟨fun _ => id, 0, fun μ => ?_⟩
    have e := μ.h_pow Complex.I 2
    rw [Complex.I_sq, μ.h_neg, μ.h_one] at e
    push_cast at e
    linarith
  have hr (x : ℝ) : (x : ℂ) ∈ flat.topologicalClosure :=
    Rat.denseRange_cast.induction_on x
      (flat.isClosed_topologicalClosure.preimage Complex.continuous_ofReal)
      (fun _ => by simp)
  intro z
  change z ∈ flat.topologicalClosure
  rw [← Complex.re_add_im z]
  exact add_mem (hr _) (mul_mem (hr _) (subset_closure hi))

theorem rich (X : Vertex P ι) : DenseRange (fun a : Atom P ι => a.showTip X) := by
  refine ((dense_flat.preimage Dot.lh.isOpenMap) |>.prod dense_flat).mono ?_
  rintro ⟨x,y⟩ ⟨⟨gx,a,ha⟩,⟨gy,b,hb⟩⟩
  refine ⟨⟨fun _ => (x,y), continuous_const,
    fun _ h => ⟨gx _ h,gy _ h⟩, ?_⟩,rfl⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b]
    with _ u v μ _ _ using ⟨(ha μ).trans u,(hb μ).trans v⟩

theorem short_self (t : Tip P) : Short t t := by
  obtain ⟨s,ch,hs,sub⟩ := exists_compact_subset (Curves.isOpen_U _) (mem_base t.1)
  obtain ⟨h, ⟨hh,hc⟩,hn⟩ :=
    (((eventually_ge_atTop (1:ℝ)).and (EllipticReturn.into_core ch sub)).and
      (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖t.2‖))).exists
  have cz : Continuous (fun a : Tip P => a.1.z) := Dot.continuous_z.comp continuous_fst
  have ht : ∀ᶠ a in 𝓝 t, Meromorphic.Core P.line h a.1.z ∧ ‖a.2‖ ≤ Real.exp h :=
    (cz.continuousAt.eventually (mem_of_superset (mem_interior_iff_mem_nhds.mp hs) hc)).and
      (continuous_snd.norm.continuousAt.eventually (ge_mem_nhds hn))
  obtain ⟨U,hU,htU,hi⟩ := Dot.lh.isLocallyInjective t.1
  have cg := (continuous_fst.fst.prodMk (cz.comp continuous_snd)).continuousAt (x := (t,t))
  refine ⟨h,hh,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ht, continuous_snd.continuousAt.eventually ht,
    ((cz.comp continuous_snd).dist (cz.comp continuous_fst)).continuousAt.eventually
      (ge_mem_nhds (show dist t.1.z t.1.z < Real.exp (-1000*h) by simp [Real.exp_pos])),
    cg.eventually (Dot.sees_open.eventually_mem t.1.sees_self),
    ((Dot.continuousAt_go t.1.sees_self).comp_of_eq cg rfl).eventually (hU.eventually_mem (by simpa)),
    continuous_snd.fst.continuousAt.eventually (hU.eventually_mem htU)] with a x y z w u v
  exact ⟨x.1,y.1,x.2,y.2,z,w,hi u v (Dot.z_go w)⟩

theorem locally_short (t : Tip P) :
    ∀ᶠ a in 𝓝 (t,t), Short a.1 a.2 :=
  let ⟨h,hh,hg⟩ := short_self t
  hg.eventually_nhds.mono fun _ k => ⟨h,hh,k⟩

theorem dense_induction {A T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : A → T} (hf : DenseRange f)
    (r : A → A → Prop) (tr : ∀ a b c, r a b → r b c → r a c)
    (near : ∀ x, ∃ s ∈ 𝓝 x, ∀ a b, f a ∈ s → f b ∈ s → r a b)
    (a b : A) : r a b := by
  let Q (x y : T) :=
    ∃ s ∈ 𝓝 x, ∃ t ∈ 𝓝 y, ∀ i j, f i ∈ s → f j ∈ t → r i j
  suffices Q (f a) (f b) from
    let ⟨_,h,_,k,u⟩ := this
    u _ _ (mem_of_mem_nhds h) (mem_of_mem_nhds k)
  apply PreconnectedSpace.induction₂' Q
  · intro x
    obtain ⟨s,hx,w⟩ := near x
    exact (eventually_eventually_nhds.mpr hx).mono fun y hy =>
      ⟨⟨s,hx,s,hy,w⟩,⟨s,hy,s,hx,w⟩⟩
  · constructor
    rintro x y z ⟨s,hx,t,hy,g⟩ ⟨t',hy',u,hz,h⟩
    obtain ⟨_,⟨ht,ht'⟩,k,rfl⟩ :=
      mem_closure_iff_nhds.mp (hf y) _ (inter_mem hy hy')
    exact ⟨s,hx,u,hz, fun i j hi hj => tr i k j (g _ _ hi ht) (h _ _ ht' hj)⟩

/-! ## Weaving -/

open Matrix
variable [Fintype ι] [DecidableEq ι] {X : Vertex P ι}

def Join (d : ℕ) (X : Vertex P ι) (m n : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :=
  ∃ l : List (Leg (Port P ι) d ι), OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l m n ∧
    (∀ j ∈ l, j.Valid X) ∧
    ∀ a L, (l.map (Leg.ideal a L)).prod = pinch a L M

theorem Join.refl (m) : Join d X m m 0 :=
  ⟨[], .nil, by simp, by simp [pinch_zero]⟩

theorem Join.add {m n o A B} (h : Join d X m n A) (g : Join d X n o B) :
    Join d X m o (A+B) := by
  obtain ⟨l,hl,vl,il⟩ := h
  obtain ⟨r,hr,vr,ir⟩ := g
  exact ⟨r ++ l, hr.append hl, fun j hj =>
    (List.mem_append.mp hj).elim (vr j) (vl j), fun a L => by
      rw [add_comm,List.map_append,List.prod_append,ir,il,pinch_add]⟩

theorem Join.trans {m n o} (h : Join d X m n 0) (g : Join d X n o 0) :
    Join d X m o 0 := by simpa using h.add g

open Function

theorem update_join (m : Port P ι) (j : ι) (a b) :
    Join d X (update m j a) (update m j b) 0 := by
  refine dense_induction (rich X)
    (fun a b => Join d X (update m j a) (update m j b) 0)
    (fun _ _ _ => Join.trans) (fun x => ?_) a b
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp (locally_short x)
  refine ⟨s ∩ t, inter_mem hs ht, fun u v hu hv =>
    ⟨[.travel (update m j u) (update m j v) j], OAI.Combinatorics.IsDirectedWalk.single,
      ?_, by simp [Leg.ideal,pinch_zero]⟩⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨?_,?_⟩
  · rintro ⟨k, _|_⟩ hk
    · rfl
    · have hne : k ≠ j := fun eq => hk (by rw [eq])
      simp [Port.read,hne]
  · simpa only [Port.tip_post, Port.read, update_self, Set.mem_ofPred_eq] using
      h (a := (u.showTip X,v.showTip X)) ⟨hu.1,hv.2⟩

theorem zero_join (m n : Port P ι) : Join d X m n 0 := by
  suffices ∀ (s : Finset ι) n, (∀ k ∉ s, m k = n k) → Join d X m n 0 from
    this .univ n (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n h
    rw [show n = m from (funext fun k => h k (by simp)).symm]
    exact .refl m
  | @insert j s _ ih =>
    intro n h
    apply (ih (update n j (m j)) ?_).trans
    · simpa using update_join (X := X) (d := d) n j (m j) (n j)
    · intro k hk
      by_cases e : k = j
      · subst k; simp
      simpa [e] using h k (by simp [e,hk])

theorem matrix_join (m : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :
    Join d X m m M := by
  let b := posMany ι ℤ d
  let u (w i) := b.repr (M i) w
  have e : ∑ w, vecMulVec (u w) (b w) = M := by
    ext i j
    simpa [Matrix.sum_apply, vecMulVec, u] using congrFun (b.sum_repr (M i)) j
  rw [← e]
  apply Finset.sum_induction _ (Join d X m m) (fun _ _ => Join.add) (.refl m)
  intro w _
  unfold b
  rw [posMany_eq ι P]
  generalize (fun i => P.basis.wordPath P.one P.one (w i).val) = g
  have h : Join d X (Port.fold g) (Port.fold g)
      (vecMulVec (u w) (bettiTensor ℤ d g)) := by
    refine ⟨[.pull (Port.fold g) (u w) (bettiTensor ℤ d g)], OAI.Combinatorics.IsDirectedWalk.single, ?_, ?_⟩
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨g,rfl,rfl⟩
    · simp [Leg.ideal,cable]
  simpa using ((zero_join m _).add h).add (zero_join _ m)

end Itinerary

variable [Fintype ι] [DecidableEq ι]

public structure Pattern (X : Vertex P ι) (l : List (Leg (Port P ι) d ι)) : Prop where
  walkValid : OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l Port.origin Port.origin
  valid : ∀ j ∈ l, j.Valid X
  ideal a L : (l.map (Leg.ideal a L)).prod = feedback a L (Ix d ι)

/-- The planned itinerary. -/
public theorem weave (d : ℕ) (X : Vertex P ι) : ∃ l, Pattern (d := d) X l := by
  obtain ⟨l,h,v,i⟩ := Itinerary.matrix_join (d := d) (X := X) Port.origin 1
  refine ⟨.reflect Port.origin :: l, OAI.Combinatorics.IsDirectedWalk.cons h, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | g
    · trivial
    · exact v j g
  · intro a L
    rw [List.map_cons,List.prod_cons,i,pinch_one]
    rfl

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
