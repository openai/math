import Mathlib.Topology.Homeomorph.Lemmas

/-!
Compact graphs represent homeomorphisms between compact subsets of Hausdorff spaces. Compatible
graphs can be restricted, composed and pasted.
-/

namespace OAI.Topology

open Set Function _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z X' Y' ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {U U' U'' : Set X} {V V' V'' : Set Y} {W W' : Set Z} {R R' : Set X'} {S S' : Set Y'}

/-- The compact graph of a bijection between two subsets. In Hausdorff spaces it gives a
homeomorphism. -/
structure CompactGraph (U : Set X) (V : Set Y) where
  rel : X → Y → Prop
  compact : IsCompact {x : X × Y | rel x.1 x.2}
  dom {x} : (∃ y, rel x y) ↔ x ∈ U
  ran {y} : (∃ x, rel x y) ↔ y ∈ V
  eq_iff {x y x' y'} : rel x y → rel x' y' → (x = x' ↔ y = y')

namespace CompactGraph
variable (p : CompactGraph U V)

abbrev graph := {x : X × Y | p.rel x.1 x.2}

theorem mem_dom {x y} (u : p.rel x y) : x ∈ U := p.dom.mp ⟨_, u⟩

theorem mem_ran {x y} (u : p.rel x y) : y ∈ V := p.ran.mp ⟨_, u⟩

theorem right_unique {x y y'} (u : p.rel x y) (v : p.rel x y') : y = y' :=
  (p.eq_iff u v).mp rfl

theorem left_unique {x x' y} (u : p.rel x y) (v : p.rel x' y) : x = x' :=
  (p.eq_iff u v).mpr rfl

def cast (u : U = U') (v : V = V') : CompactGraph U' V' where
  rel := p.rel
  compact := p.compact
  dom := u ▸ p.dom
  ran := v ▸ p.ran
  eq_iff := p.eq_iff

def symm : CompactGraph V U where
  rel x y := p.rel y x
  compact := (Homeomorph.prodComm Y X).isCompact_preimage.mpr p.compact
  dom := p.ran
  ran := p.dom
  eq_iff h k := (p.eq_iff h k).symm

def trans [T2Space Y] (q : CompactGraph V W) : CompactGraph U W where
  rel x z := ∃ y, p.rel x y ∧ q.rel y z
  compact := by
    let E : Set ((X × Y) × (Y × Z)) := (p.graph ×ˢ q.graph) ∩ {r | r.1.2 = r.2.1}
    have h : IsCompact E := (p.compact.prod q.compact).inter_right
      (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd))
    let f (x : (X × Y) × (Y × Z)) : X × Z := (x.1.1, x.2.2)
    have e : {x : X × Z | ∃ y, p.rel x.1 y ∧ q.rel y x.2} = f '' E := by
      ext ⟨x, z⟩; constructor
      · rintro ⟨y, a, b⟩; exact ⟨((x, y), (y, z)), ⟨⟨a, b⟩, rfl⟩, rfl⟩
      rintro ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, ⟨⟨a, b⟩, r⟩, l⟩
      cases l; obtain rfl : y = u := r; exact ⟨y, a, b⟩
    rw [e]; exact h.image (by unfold f; fun_prop)
  dom := ⟨fun ⟨z, y, r, _⟩ => p.mem_dom r, fun h => by
    obtain ⟨y, v⟩ := p.dom.mpr h; obtain ⟨z, r⟩ := q.dom.mpr (p.mem_ran v); exact ⟨z, y, v, r⟩⟩
  ran := ⟨fun ⟨x, y, _, r⟩ => q.mem_ran r, fun h => by
    obtain ⟨y, v⟩ := q.ran.mpr h; obtain ⟨x, r⟩ := p.ran.mpr (q.mem_dom v); exact ⟨x, y, r, v⟩⟩
  eq_iff := fun ⟨_, a, b⟩ ⟨_, r, s⟩ => (p.eq_iff a r).trans (q.eq_iff b s)

def prod (q : CompactGraph R S) : CompactGraph (U ×ˢ R) (V ×ˢ S) where
  rel x y := p.rel x.1 y.1 ∧ q.rel x.2 y.2
  compact := by
    let f (x : (X × Y) × (X' × Y')) : (X × X') × Y × Y' :=
      ((x.1.1, x.2.1), (x.1.2, x.2.2))
    have m : {x : (X × X') × Y × Y' | p.rel x.1.1 x.2.1 ∧ q.rel x.1.2 x.2.2}
        = f '' (p.graph ×ˢ q.graph) := by
      ext ⟨⟨x, y⟩, ⟨a, b⟩⟩; constructor
      · rintro z; exact ⟨_, show ((x, a), (y, b)) ∈ p.graph ×ˢ q.graph from z, rfl⟩
      rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, m, e⟩; cases e; exact m
    rw [m]; exact (p.compact.prod q.compact).image (by unfold f; fun_prop)
  dom := ⟨fun ⟨y, m, r⟩ => ⟨p.mem_dom m, q.mem_dom r⟩, fun ⟨m, r⟩ => by
    obtain ⟨x, u⟩ := p.dom.mpr m; obtain ⟨y, v⟩ := q.dom.mpr r; exact ⟨(x, y), u, v⟩⟩
  ran := ⟨fun ⟨y, m, r⟩ => ⟨p.mem_ran m, q.mem_ran r⟩, fun ⟨m, r⟩ => by
    obtain ⟨x, u⟩ := p.ran.mpr m; obtain ⟨y, v⟩ := q.ran.mpr r; exact ⟨(x, y), u, v⟩⟩
  eq_iff u v := by rw [Prod.ext_iff, Prod.ext_iff, p.eq_iff u.1 v.1, q.eq_iff u.2 v.2]

def Matches (U' : Set X) (V' : Set Y) := ∀ ⦃x y⦄, p.rel x y → (x ∈ U' ↔ y ∈ V')

theorem matches_all : p.Matches U V := fun _ _ t => iff_of_true (p.mem_dom t) (p.mem_ran t)

theorem matches_symm (h : p.Matches U' V') : p.symm.Matches V' U' := fun _ _ t => (h t).symm

theorem matches_trans [T2Space Y] (q : CompactGraph V W) (h : p.Matches U' V')
    (k : q.Matches V' W') :
    (p.trans q).Matches U' W' := fun _ _ ⟨_, a, b⟩ => (h a).trans (k b)

theorem matches_prod (q : CompactGraph R S) (h : p.Matches U' V') (k : q.Matches R' S') :
    (p.prod q).Matches (U' ×ˢ R') (V' ×ˢ S') := fun _ _ ⟨a, b⟩ => and_congr (h a) (k b)

theorem matches_union (h : p.Matches U' V') (k : p.Matches U'' V'') :
    p.Matches (U' ∪ U'') (V' ∪ V'') := fun _ _ t => or_congr (h t) (k t)

theorem matches_inter (h : p.Matches U' V') (k : p.Matches U'' V'') :
    p.Matches (U' ∩ U'') (V' ∩ V'') := fun _ _ t => and_congr (h t) (k t)

theorem matches_compl (h : p.Matches U' V') :
    p.Matches (U'ᶜ) (V'ᶜ) := fun _ _ t => not_congr (h t)

def restrict (h : U' ⊆ U) (k : V' ⊆ V) (u : p.Matches U' V') (c : IsClosed U') :
    CompactGraph U' V' where
  rel x y := p.rel x y ∧ x ∈ U'
  compact := p.compact.inter_right (c.preimage continuous_fst)
  dom := ⟨fun ⟨_, _, r⟩ => r, fun d => by obtain ⟨y, a⟩ := p.dom.mpr (h d); exact ⟨y, a, d⟩⟩
  ran := ⟨fun ⟨_, a, b⟩ => (u a).mp b, fun d => by
    obtain ⟨y, a⟩ := p.ran.mpr (k d); exact ⟨y, a, (u a).mpr d⟩⟩
  eq_iff a b := p.eq_iff a.1 b.1

def Enlarges (q : CompactGraph U' V') : Prop := q.graph ⊆ p.graph

variable {p} in
theorem Enlarges.maps {q : CompactGraph U' V'} (e : p.Enlarges q) {x y} (h : q.rel x y) :
    p.rel x y :=
  e (show (x, y) ∈ q.graph from h)

variable {p} in
theorem Enlarges.trans {q : CompactGraph U' V'} {t : CompactGraph U'' V''} (e : p.Enlarges q)
    (h : q.Enlarges t) : p.Enlarges t := subset_trans h e

variable {p} in
theorem Enlarges.matches {q : CompactGraph U' V'} (e : p.Enlarges q) : p.Matches U' V' := by
  intro x y h; constructor
  · intro k; obtain ⟨z, b⟩ := q.dom.mpr k; exact p.right_unique (e.maps b) h ▸ q.mem_ran b
  intro k; obtain ⟨z, b⟩ := q.ran.mpr k; exact p.left_unique (e.maps b) h ▸ q.mem_dom b

theorem enlarges_restrict (h : U' ⊆ U) (k : V' ⊆ V) (u : p.Matches U' V') (c : IsClosed U') :
    p.Enlarges (p.restrict h k u c) := fun _ v => v.1

def Agrees (q : CompactGraph U' V') := ∀ ⦃x y x' y'⦄, p.rel x y → q.rel x' y' → (x = x' ↔ y = y')

def paste (q : CompactGraph U' V') (e : p.Agrees q) : CompactGraph (U ∪ U') (V ∪ V') where
  rel x y := p.rel x y ∨ q.rel x y
  compact := p.compact.union q.compact
  dom := exists_or.trans (or_congr p.dom q.dom)
  ran := exists_or.trans (or_congr p.ran q.ran)
  eq_iff h k := match h, k with
    | Or.inl a, Or.inl b => p.eq_iff a b
    | Or.inr a, Or.inr b => q.eq_iff a b
    | Or.inl a, Or.inr b => e a b
    | Or.inr a, Or.inl b => eq_comm.trans ((e b a).trans eq_comm)

variable {p} in
theorem Agrees.symm {q : CompactGraph U' V'} (e : p.Agrees q) : q.Agrees p :=
  fun _ _ _ _ a b => eq_comm.trans ((e b a).trans eq_comm)

/-- Graphs extending a common identification of their overlap agree and can be pasted. -/
theorem agrees_compare (q : CompactGraph U' V') (e : CompactGraph U'' V'') (a : p.Enlarges e)
    (b : q.Enlarges e) (c : U ∩ U' ⊆ U'') (d : V ∩ V' ⊆ V'') : p.Agrees q := by
  rintro x y z w h k; constructor <;> rintro rfl
  · obtain ⟨l, v⟩ := e.dom.mpr (c ⟨p.mem_dom h, q.mem_dom k⟩)
    exact (p.right_unique h (a.maps v)).trans (q.right_unique (b.maps v) k)
  obtain ⟨l, v⟩ := e.ran.mpr (d ⟨p.mem_ran h, q.mem_ran k⟩)
  exact (p.left_unique h (a.maps v)).trans (q.left_unique (b.maps v) k)

theorem enlarges_left (q : CompactGraph U' V') (e : p.Agrees q) : (p.paste q e).Enlarges p :=
  fun _ z => Or.inl z

theorem enlarges_right (q : CompactGraph U' V') (e : p.Agrees q) : (p.paste q e).Enlarges q :=
  fun _ z => Or.inr z

def empty (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    CompactGraph (∅ : Set X) (∅ : Set Y) where
  rel _ _ := False
  compact := by simp
  dom := by simp
  ran := by simp
  eq_iff h := False.elim h

def finiteUnion {A : ι → Set X} {B : ι → Set Y} {I : Set ι} (h : I.Finite)
    (m : ∀ i : ι, CompactGraph (A i) (B i)) (e : ∀ i ∈ I, ∀ j ∈ I, (m i).Agrees (m j)) :
    CompactGraph (⋃ i ∈ I, A i) (⋃ i ∈ I, B i) where
  rel x y := ∃ i ∈ I, (m i).rel x y
  compact := by
    have E : {r : X × Y | ∃ i ∈ I, (m i).rel r.1 r.2} = ⋃ i ∈ I, (m i).graph := by
      ext; simp [graph]
    rw [E]; exact h.isCompact_biUnion (fun i _ => (m i).compact)
  dom := by
    intro x; simp only [mem_iUnion]; constructor
    · rintro ⟨_, i, m', v⟩; exact ⟨i, m', (m i).mem_dom v⟩
    rintro ⟨i, g, k⟩; obtain ⟨y, v⟩ := (m i).dom.mpr k; exact ⟨y, i, g, v⟩
  ran := by
    intro y; simp only [mem_iUnion]; constructor
    · rintro ⟨_, i, m', v⟩; exact ⟨i, m', (m i).mem_ran v⟩
    rintro ⟨i, g, k⟩; obtain ⟨x, v⟩ := (m i).ran.mpr k; exact ⟨x, i, g, v⟩
  eq_iff := fun ⟨i, v, s⟩ ⟨j, w, k⟩ => e i v j w s k

def ofImages {E : Set Z} (c : IsCompact E) (f : Z → X) (g : Z → Y) (u : ContinuousOn f E)
    (v : ContinuousOn g E) (e : f '' E = U) (d : g '' E = V)
    (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y ↔ g x = g y) : CompactGraph U V where
  rel x y := ∃ a ∈ E, f a = x ∧ g a = y
  compact := by
    have a : {z : X × Y | ∃ a ∈ E, f a = z.1 ∧ g a = z.2} = (fun a => (f a, g a)) '' E := by
      ext ⟨x, y⟩; simp
    rw [a]; exact c.image_of_continuousOn (u.prodMk v)
  dom := by intro x; rw [← e]; simp [Set.mem_image]
  ran := by intro y; rw [← d]; simp [Set.mem_image]
  eq_iff a b := by rcases a with ⟨w,u,rfl,rfl⟩; rcases b with ⟨z,v,rfl,rfl⟩; exact h w u z v

def ofContinuousOn (h : IsCompact U) (f : X → Y) (c : ContinuousOn f U) (eq : f '' U = V)
    (inj : InjOn f U) : CompactGraph U V :=
  ofImages h id f continuous_id.continuousOn c (Set.image_id _) eq
    (fun _ a _ b => ⟨(congrArg f ·), inj a b⟩)

def refl (h : IsCompact U) : CompactGraph U U :=
  ofContinuousOn h id continuous_id.continuousOn (Set.image_id _) (injOn_id _)

theorem ofContinuousOn_rel {h : IsCompact U} {f : X → Y} {c : ContinuousOn f U} {eq : f '' U = V}
    {inj : InjOn f U} {x y} : (ofContinuousOn h f c eq inj).rel x y ↔ x ∈ U ∧ f x = y := by
  change (∃ z ∈ _, z = x ∧ _) ↔ _; simp

theorem refl_rel {h : IsCompact U} {x y} : (refl h).rel x y ↔ x ∈ U ∧ x = y := ofContinuousOn_rel

include p in
theorem dom_compact : IsCompact U := by
  have e : IsCompact (Prod.fst '' p.graph) := p.compact.image continuous_fst
  convert! e
  ext x; rw [← p.dom]; simp [graph, Set.mem_image]

include p in
theorem ran_compact : IsCompact V := p.symm.dom_compact

private def sourcePoint (x : p.graph) : U := ⟨x.val.1, p.mem_dom x.prop⟩

private def targetPoint (x : p.graph) : V := ⟨x.val.2, p.mem_ran x.prop⟩

private def sourceEquiv [T2Space X] : p.graph ≃ₜ U := by
  letI := isCompact_iff_compactSpace.mp p.compact
  have f : IsEmbedding p.sourcePoint := ((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun x => p.mem_dom x.prop)).isClosedEmbedding (by
      intro x y h
      have h : x.val.1 = y.val.1 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext h ((p.eq_iff x.prop y.prop).mp h))) |>.toIsEmbedding
  exact f.toHomeomorphOfSurjective (by
    intro x; obtain ⟨y, b⟩ := p.dom.mpr x.prop; exact ⟨⟨(x.val, y), b⟩, rfl⟩)

private def targetEquiv [T2Space Y] : p.graph ≃ₜ V := by
  letI := isCompact_iff_compactSpace.mp p.compact
  have f : IsEmbedding p.targetPoint := ((continuous_snd.comp continuous_subtype_val).subtype_mk
    (fun x => p.mem_ran x.prop)).isClosedEmbedding (by
      intro x y h
      have h : x.val.2 = y.val.2 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext ((p.eq_iff x.prop y.prop).mpr h) h)) |>.toIsEmbedding
  exact f.toHomeomorphOfSurjective (by
    intro y; obtain ⟨x, b⟩ := p.ran.mpr y.prop; exact ⟨⟨(x, y.val), b⟩, rfl⟩)

def map [T2Space X] [T2Space Y] : U ≃ₜ V := p.sourceEquiv.symm.trans p.targetEquiv

theorem rel_map [T2Space X] [T2Space Y] (x : U) : p.rel x.val (p.map x).val := by
  have Q := (p.sourceEquiv.symm x).prop
  change p.rel ((p.sourceEquiv (p.sourceEquiv.symm x)).val) _ at Q
  rw [Homeomorph.apply_symm_apply] at Q
  exact Q

theorem map_eq [T2Space X] [T2Space Y] {x : U} {y} (h : p.rel x.val y) :
    (p.map x).val = y := p.right_unique (p.rel_map x) h

variable {f : CompactGraph U V} {g : CompactGraph U' V'}

theorem enlarges_prod (a : f.Enlarges g) {j : CompactGraph R S} {k : CompactGraph R' S'}
    (b : j.Enlarges k) : (f.prod j).Enlarges (g.prod k) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  exact ⟨a.maps u, b.maps v⟩

theorem enlarges_refl {c : IsCompact U} {d : IsCompact U'} (h : U' ⊆ U) :
    (refl c).Enlarges (refl d) := by
  rintro ⟨x, y⟩ t
  exact (refl_rel (h := c)).mpr (((refl_rel (h := d)).mp t).imp_left fun v => h v)

theorem agrees_paste_left (e : f.Agrees g) {j : CompactGraph U'' V''}
    (a : f.Agrees j) (b : g.Agrees j) : (f.paste g e).Agrees j := by
  intro x y x' y' v q
  exact Or.elim v (fun t => a t q) (fun t => b t q)

theorem agrees_paste_right {j : CompactGraph U'' V''} (e : g.Agrees j)
    (a : f.Agrees g) (b : f.Agrees j) : f.Agrees (g.paste j e) :=
  (agrees_paste_left e a.symm b.symm).symm

/-- The graph of the inclusion of a compact set at a fixed height in a product. -/
def prodSingleton (q : IsCompact U) (y : Y) : CompactGraph U (U ×ˢ {y}) :=
  ofContinuousOn q (fun x => (x, y)) (Continuous.prodMk_left _).continuousOn
    (by ext ⟨x, z⟩; simp [eq_comm]) (isEmbedding_prodMkLeft y).injective.injOn

theorem matches_prodSingleton {A : Set X} (q : IsCompact U) (y : Y) :
    (prodSingleton q y).Matches A (A ×ˢ {y}) := by
  rintro x z h
  obtain ⟨-, rfl⟩ := ofContinuousOn_rel.mp (show (prodSingleton q y).rel _ _ from h)
  simp

open scoped Classical

variable [Nonempty Y] {x : X} {y : Y}

/-- Extend the map of the graph to the ambient space by an arbitrary value off its domain. -/
def ambientFun (p : CompactGraph U V) (x : X) : Y :=
  if h : x ∈ U then (p.dom.mpr h).choose else Classical.choice ‹_›

theorem rel_ambientFun (a : x ∈ U) : p.rel x (p.ambientFun x) := by
  rw [ambientFun, dite_eq_left a]
  exact (p.dom.mpr a).choose_spec

theorem ambientFun_eq (t : p.rel x y) : p.ambientFun x = y :=
  p.right_unique (p.rel_ambientFun (p.mem_dom t)) t

theorem mapsTo : MapsTo p.ambientFun U V :=
  fun _ a => p.mem_ran (p.rel_ambientFun a)

theorem continuousOn [T2Space X] [T2Space Y] : ContinuousOn p.ambientFun U := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp p.map.continuous).congr
    fun x => p.map_eq (x := x) (p.rel_ambientFun x.prop)

theorem injOn : InjOn p.ambientFun U :=
  fun _ a _ b => (p.eq_iff (p.rel_ambientFun a) (p.rel_ambientFun b)).mpr

theorem matches_image {A : Set X} (h : A ⊆ U) : p.Matches A (p.ambientFun '' A) :=
  fun _ _ t => (p.ambientFun_eq t) ▸ (p.injOn.mem_image_iff h (p.mem_dom t)).symm

end CompactGraph

end

end OAI.Topology
