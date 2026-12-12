module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Potentials for singular 1-cocycles

Glue actual cocycles from local potentials (arbitrary functions on
points) differing by locally constant functions, using subdivision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Potential

open Betti Filter Topology

abbrev One (X A : Type) [TopologicalSpace X] [AddCommGroup A] := (cochain A X).E 1

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A]

def pb (f : C(X,Y)) : One Y A →+ One X A :=
  (pull A f).f 1

lemma pb_cycle (f : C(X,Y)) {c : One Y A} (hc : (cochain A Y).Cycle c) :
    (cochain A X).Cycle (pb f c) := hc.map _

def d (p : X → A) : One X A :=
  (cochain A X).d (by decide) (evalZero.symm p)

lemma eval_d (p : X → A) {x y : X} (a : Path x y) :
    pathEval a (d p) = p y - p x := by simp [d]

lemma cycle_d (p : X → A) : (cochain A X).Cycle (d p) := Cx.cycle_d ..

lemma bdry_d (p : X → A) : (cochain A X).Bdry (d p) := ⟨_,rfl⟩

lemma pb_d (f : C(X,Y)) (p : Y → A) : pb f (d p) = d (p ∘ f) :=
  pathEval_ext fun _ _ a => by rw [pb,pathEval_pull,eval_d,eval_d]; rfl

lemma d_shift (p : X → A) (b : A) : d (fun x => p x + b) = d p :=
  pathEval_ext fun _ _ a => by rw [eval_d,eval_d,add_sub_add_right_eq_sub]

lemma diff [PathConnectedSpace X] {p q : X → A} (e : d p = d q) (x y : X) :
    p y - q y = p x - q x := by
  let a := PathConnectedSpace.somePath x y
  rw [sub_eq_sub_iff_sub_eq_sub, ← eval_d p a, ← eval_d q a,e]

lemma exists_potential [ContractibleSpace X] {c : One X A} (hc : (cochain A X).Cycle c) :
    ∃ p : X → A, c = d p := by
  obtain ⟨b,e⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _ hc).exists_d_eq
    (i:=0) (by decide)
  exact ⟨evalZero b,by rw [d,AddEquiv.symm_apply_apply,e]⟩

def On (c : One X A) (p : X → A) (U : Set X) : Prop :=
  ∀ ⦃x y⦄ (a : Path x y), (∀ t, a t ∈ U) → pathEval a c = p y - p x

def At (c : One X A) (p : X → A) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, On c p U

variable {c : One X A} {p q : X → A} {U : Set X} {x : X}

lemma On.mono (h : On c p U) {V} (hV : V ⊆ U) : On c p V :=
  fun _ _ a ha => h a fun t => hV (ha t)

lemma On.at' (h : On c p U) (hU : U ∈ 𝓝 x) : At c p x := ⟨_,hU,h⟩

lemma endpoints {y} {a : Path x y} (ha : ∀ t, a t ∈ U) : x ∈ U ∧ y ∈ U :=
  ⟨by simpa using ha 0, by simpa using ha 1⟩

lemma At.change (h : At c p x) (e : ∀ᶠ y in 𝓝 x, p y - q y = p x - q x) :
    At c q x := by
  obtain ⟨U,hU,h⟩ := h
  refine ⟨_,inter_mem hU e, fun y z a ha => ?_⟩
  obtain ⟨⟨_,ey⟩,_,ez⟩ := endpoints ha
  exact (h a fun t => (ha t).1).trans (sub_eq_sub_iff_sub_eq_sub.mpr (ez.trans ey.symm))

lemma At.pull (f : C(Y,X)) {y} (h : At c p (f y)) :
    At (pb f c) (p ∘ f) y :=
  let ⟨_,hU,h⟩ := h
  ⟨_, f.continuous.continuousAt.preimage_mem_nhds hU, fun _ _ a => h (a.map f.continuous)⟩

lemma At.diff [LocallyPathConnectedSpace X] (hp : At c p x) (hq : At c q x) :
    ∀ᶠ y in 𝓝 x, p y - q y = p x - q x := by
  obtain ⟨_,hU,hp⟩ := hp
  obtain ⟨_,hV,hq⟩ := hq
  obtain ⟨W,⟨hW,cW⟩,s⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp
    (inter_mem hU hV)
  filter_upwards [hW] with y hy
  obtain ⟨a,ha⟩ := cW.joinedIn x (mem_of_mem_nhds hW) y hy
  exact sub_eq_sub_iff_sub_eq_sub.mpr
    ((hp a fun t => (s (ha t)).1).symm.trans (hq a fun t => (s (ha t)).2))

lemma at_d (p : X → A) (x) : At (d p) p x :=
  ⟨_,univ_mem,fun _ _ a _ => eval_d p a⟩

lemma local_ex [StronglyLocallyContractibleSpace X] (hc : (cochain A X).Cycle c) (x : X) :
    ∃ p, At c p x := by
  obtain ⟨U,hU,cU⟩ := (contractible_basis x).ex_mem
  let f : C(U,X) := ⟨_,continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := exists_potential (pb_cycle f hc)
  let q := Function.extend Subtype.val p 0
  refine ⟨q,_,hU,fun y z a ha => ?_⟩
  let b : Path (⟨y,(endpoints ha).1⟩ : U) ⟨z,(endpoints ha).2⟩ :=
    ⟨⟨_,a.continuous.subtype_mk ha⟩,Subtype.ext a.source,Subtype.ext a.target⟩
  have h : q ∘ f = p := funext (Subtype.val_injective.extend_apply p 0)
  change pathEval b (pb f c) = _
  rw [hp,eval_d,← h]; rfl

lemma At.of_map [StronglyLocallyContractibleSpace X] [LocallyPathConnectedSpace Y]
    (hc : (cochain A X).Cycle c)
    (f : C(Y,X)) {y} (ef : map f (𝓝 y) = 𝓝 (f y))
    (h : At (pb f c) (p ∘ f) y) : At c p (f y) := by
  obtain ⟨q,hq⟩ := local_ex hc (f y)
  apply hq.change
  rw [← ef, eventually_map]; exact (hq.pull f).diff h

lemma on_iff :
    On c p U ↔ (Test.res (X:=Test.all X) U).f 1 (c - d p) = 0 := by
  rw [Test.res_zero_iff (i:=1) 1 rfl]
  constructor
  · intro h s hs
    change eval 1 (by decide) (c - d p) (s : C(simplex 1,X)) = 0
    rw [← edge_toPath s, ← pathEval_apply, map_sub, eval_d, h _ (fun t => hs _), sub_self]
  · intro h x y a ha
    rw [← eval_d p a, ← sub_eq_zero, ← map_sub]
    exact h (edge a) (fun t => ha _)

theorem eq_d (hc : (cochain A X).Cycle c) (hp : ∀ x, At c p x) : c = d p := by
  obtain ⟨b,hb,h⟩ := (Test.subdivides_all (Z:=X)).acyclic (i:=0) (j:=1) rfl (c - d p)
    (by
      intro x
      obtain ⟨U,hU,h⟩ := hp x
      exact ⟨_,isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
        on_iff.mp (h.mono interior_subset)⟩)
    (hc.sub (cycle_d p))
  rw [h.degree_zero,map_zero] at hb
  exact sub_eq_zero.mp hb.symm

lemma On.res_d (h : On c p U) :
    (Test.res (X:=Test.all X) U).f 2 ((cochain A X).d (by decide) c) = 0 := by
  have e := on_iff.mp h
  rw [map_sub, sub_eq_zero] at e
  rw [← Cx.Hom.comm, e, Cx.Hom.comm,(cycle_d p).d_zero,map_zero]

theorem glue {ι : Type*} (P : ι → X → A) (U : ι → Set X)
    (cover : ∀ x : X, ∃ i, U i ∈ 𝓝 x)
    (compat : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, P i y - P j y = P i x - P j x) :
    ∃ c, (cochain A X).Cycle c ∧ ∀ i, On c (P i) (U i) := by
  classical
  let c : One X A := ofPath fun x y a =>
    if h : ∃ i, ∀ t, a t ∈ U i then P h.choose y - P h.choose x else 0
  have hc (i) : On c (P i) (U i) := by
    intro x y a ha
    have h : ∃ i, ∀ t, a t ∈ U i := ⟨i,ha⟩
    dsimp only [c]; rw [pathEval_ofPath,dite_eq_left h,sub_eq_sub_iff_sub_eq_sub]
    refine (isPreconnected_range a.continuous).induction₂
      (fun x y => P h.choose y - P i y = P h.choose x - P i x) ?_
      (fun _ _ _ _ _ _ h h' => h'.trans h)
      (fun _ _ _ _ h => h.symm) ⟨0,a.source⟩ ⟨1,a.target⟩
    rintro _ ⟨t,rfl⟩
    exact (compat _ _ _ ⟨h.choose_spec t,ha t⟩).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,h⟩ := (Test.subdivides_all (Z:=X)).exact (i:=1) (j:=2) rfl
    ((cochain A X).d (by decide) c) (by
      intro x
      obtain ⟨i,hi⟩ := cover x
      exact ⟨_,isOpen_interior,mem_interior_iff_mem_nhds.mpr hi,
        ((hc i).mono interior_subset).res_d⟩)
    (Cx.cycle_d ..)
  refine ⟨c - b,?_,fun i => on_iff.mpr ?_⟩
  · unfold Cx.Cycle; rw [map_sub,sub_eq_zero]; exact hb.symm
  · rw [sub_right_comm, map_sub,on_iff.mp (hc i), h _ (hc i).res_d,sub_self]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Potential
