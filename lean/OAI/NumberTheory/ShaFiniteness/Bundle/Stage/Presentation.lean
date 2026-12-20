module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Presenting a Stage

Use a family `T` of underlying groups, not literally closed under
product, subgroup etc. Instead give a `Presentation T`: closure
up to specified wires.

Construct a Stage with these objects only (up to iso), with precisely
the given cuts. Its marks are indices together with group equivalences.
As usual the maps will include at least the wires, possibly more.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {A : Type 2}

structure Presentation (T : A → Type 1) [∀ i, AddCommGroup (T i)] where
  adm (i) : AddSubgroup (T i) → Prop
  wt (i) : AddSubgroup (T i) → ℝ
  wire (i j) : AddSubgroup (T i →+ T j)
  id (i) : AddMonoidHom.id _ ∈ wire i i
  comp {i j k} {f g} : g ∈ wire j k → f ∈ wire i j → g.comp f ∈ wire i k
  adm_bot (i) : adm i ⊥
  adm_top (i) : adm i ⊤
  adm_inf {i U V} : adm i U → adm i V → adm i (U ⊓ V)
  adm_sup {i U V} : adm i U → adm i V → adm i (U ⊔ V)
  wt_bot (i) : wt i ⊥ = 0
  wt_mono {i U V} : adm i U → adm i V → U ≤ V → wt i U ≤ wt i V
  wt_val {i U V} : adm i U → adm i V → wt i (U ⊓ V) + wt i (U ⊔ V) = wt i U + wt i V
  adm_map {i j f U} : f ∈ wire i j → adm i U → adm j (U.map f)
  adm_comap {i j f V} : f ∈ wire i j → adm j V → adm i (V.comap f)
  wt_map {i j f U} : f ∈ wire i j → adm i U →
    wt j (U.map f) + wt i (U ⊓ f.ker) = wt i U

  has : Nonempty A
  sub {i U} : adm i U → ∃ j, ∃ f ∈ wire j i, Function.Injective f ∧ f.range = U
  quo {i U} : adm i U → ∃ j, ∃ f ∈ wire i j, Function.Surjective f ∧ f.ker = U
  prod (i j) : ∃ k, ∃ p ∈ wire k i, ∃ q ∈ wire k j, ∃ l ∈ wire i k, ∃ r ∈ wire j k,
    (∀ x y, p (l x + r y) = x ∧ q (l x + r y) = y) ∧ ∀ z, l (p z) + r (q z) = z

variable {T : A → Type 1} [∀ i, AddCommGroup (T i)]
  {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]

namespace Presentation

structure Mark (T : A → Type 1) [∀ i, AddCommGroup (T i)]
    (α : Type 1) [AddCommGroup α] where
  index : A
  e : T index ≃+ α

variable (P : Presentation T) (x : Mark T α) (y : Mark T β) (z : Mark T γ)

def Mark.pull (U : AddSubgroup α) : AddSubgroup (T x.index) :=
  U.comap x.e

def Mark.unwrap (f : α →+ β) : T x.index →+ T y.index :=
  (y.e.symm : _ →+ _).comp (f.comp x.e)

theorem Mark.unwrap_apply (f) (u) :
    x.unwrap y f u = y.e.symm (f (x.e u)) := rfl

theorem Mark.pull_bot : x.pull ⊥ = ⊥ := by
  rw [pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_bot]

theorem Mark.pull_sup (U V) : x.pull (U ⊔ V) = x.pull U ⊔ x.pull V := by
  simp [pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_sup]

theorem Mark.pull_map (f) (U) :
    y.pull (U.map f) = (x.pull U).map (x.unwrap y f) := by
  ext b
  rw [pull, AddSubgroup.mem_comap, AddSubgroup.mem_map, x.e.surjective.exists,
    AddSubgroup.mem_map]
  simp [pull, unwrap_apply, y.e.symm_apply_eq]

theorem Mark.pull_comap (f : α →+ β) (V) :
    x.pull (V.comap f) = (y.pull V).comap (x.unwrap y f) := by
  ext; simp [pull, unwrap_apply]

theorem Mark.pull_ker (f : α →+ β) :
    x.pull f.ker = (x.unwrap y f).ker := by
  ext; simp [pull, unwrap_apply]

theorem mem_of {f} (hf : f ∈ P.wire x.index y.index) {g}
    (h : ∀ a, g (x.e a) = y.e (f a)) :
    x.unwrap y g ∈ P.wire x.index y.index := by
  have : x.unwrap y g = f := by ext; simp [Mark.unwrap_apply, h]
  rwa [this]

def spool : AddSubgroup (α →+ β) where
  carrier := {f | x.unwrap y f ∈ P.wire x.index y.index}
  zero_mem' := P.mem_of x y ((P.wire ..).zero_mem) (by simp)
  add_mem' {f g} hf hg := by
    dsimp only [Set.mem_ofPred_eq] at *
    exact P.mem_of x y ((P.wire ..).add_mem hf hg) (by simp [Mark.unwrap_apply])
  neg_mem' {f} hf := by
    dsimp only [Set.mem_ofPred_eq] at *
    exact P.mem_of x y ((P.wire ..).neg_mem hf) (by simp [Mark.unwrap_apply])

theorem spool_comp {f g} (hg : g ∈ P.spool y z) (hf : f ∈ P.spool x y) :
    g.comp f ∈ P.spool x z := by
  change x.unwrap y f ∈ P.wire .. at hf
  change y.unwrap z g ∈ P.wire .. at hg
  exact P.mem_of x z (P.comp hg hf) (by simp [Mark.unwrap_apply])

theorem mark_sub (U) (h : P.adm x.index (x.pull U)) :
    ∃ w : Mark T U, U.subtype ∈ P.spool w x := by
  obtain ⟨j, f, hf, m, k⟩ := P.sub h
  let g : T j →+ α := (x.e : _ →+ _).comp f
  have mg : Function.Injective g := x.e.injective.comp m
  have rg : U = g.range := by
    ext a
    obtain ⟨a, rfl⟩ := x.e.surjective a
    change a ∈ x.pull U ↔ _
    simp [← k, g]
  subst U
  refine ⟨⟨j, AddMonoidHom.ofInjective mg⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro; rfl

theorem mark_quo (U) (h : P.adm x.index (x.pull U)) :
    ∃ w : Mark T (α ⧸ U), QuotientAddGroup.mk' U ∈ P.spool x w := by
  obtain ⟨j, f, hf, m, k⟩ := P.quo h
  let g : α →+ T j := f.comp x.e.symm
  have mg : Function.Surjective g := m.comp x.e.symm.surjective
  have kg : U = g.ker := by
    ext a
    obtain ⟨a, rfl⟩ := x.e.surjective a
    change a ∈ x.pull U ↔ _
    simp [← k, g]
  subst U
  let e := QuotientAddGroup.quotientKerEquivOfSurjective g mg
  refine ⟨⟨j, e.symm⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro u
  apply e.injective
  change g (x.e u) = e (e.symm (f u))
  simp [g]

theorem mark_prod :
    ∃ w : Mark T (α × β),
      AddMonoidHom.fst _ _ ∈ P.spool w x ∧ AddMonoidHom.snd _ _ ∈ P.spool w y ∧
      AddMonoidHom.inl _ _ ∈ P.spool x w ∧ AddMonoidHom.inr _ _ ∈ P.spool y w := by
  obtain ⟨k, p, hp, q, hq, l, hl, r, hr, s, t⟩ := P.prod x.index y.index
  let e : T k ≃+ T x.index × T y.index := {
    __ := p.prod q
    toFun := fun z => (p z, q z)
    invFun := fun a => l a.1 + r a.2
    left_inv z := t z
    right_inv := fun (a, b) => by dsimp; rw [(s a b).1, (s a b).2]
  }
  refine ⟨⟨k, e.trans (x.e.prodCongr y.e)⟩, ?_, ?_, ?_, ?_⟩
  · apply P.mem_of _ _ hp; intro; rfl
  · apply P.mem_of _ _ hq; intro; rfl
  · apply P.mem_of _ _ hl
    intro u
    change (x.e u, 0) = (x.e (p (l u)), y.e (q (l u)))
    have h := s u 0
    simp only [map_zero, add_zero] at h
    rw [h.1, h.2, map_zero]
  · apply P.mem_of _ _ hr
    intro u
    change (0, y.e u) = (x.e (p (r u)), y.e (q (r u)))
    have h := s 0 u
    simp only [map_zero, zero_add] at h
    rw [h.1, h.2, map_zero]

variable {ι : Type}

private theorem pi_aux (a : ι → A) (d : Finset ι) :
    ∃ k, ∃ f : ∀ i, T k →+ T (a i),
      (∀ i, f i ∈ P.wire k (a i)) ∧
      (∀ u v, (∀ i ∈ d, f i u = f i v) → u = v) ∧
      (∀ y : ∀ i, T (a i), ∃ u, ∀ i ∈ d, f i u = y i) := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := P.has
    obtain ⟨k, f, _, hf, e⟩ := P.sub (P.adm_bot j)
    have h u : f u = 0 :=
      AddSubgroup.mem_bot.mp (e ▸ (show f u ∈ f.range from ⟨_, rfl⟩))
    exact ⟨k, fun _ => 0, fun _ => (P.wire ..).zero_mem,
      fun u v _ => hf (by rw [h, h]), fun _ => ⟨0, by simp⟩⟩
  | insert i d hi ih =>
    obtain ⟨k, f, hf, inj, sur⟩ := ih
    obtain ⟨k', p, hp, q, hq, l, _, r, _, s, t⟩ := P.prod (a i) k
    let g : ∀ j, T k' →+ T (a j) :=
      Function.update (fun j => (f j).comp q) i p
    have gi : g i = p := Function.update_self ..
    have gd j (h : j ∈ d) : g j = (f j).comp q :=
      Function.update_of_ne (by rintro rfl; contradiction) ..

    refine ⟨k', g, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · rwa [e, gi]
      rw [show g j = (f j).comp q from Function.update_of_ne e ..]
      exact P.comp (hf _) hq
    · intro u v h
      have hp' := h i (by simp)
      rw [gi] at hp'
      have hq' : q u = q v :=
        inj _ _ fun j hj => by simpa [gd j hj] using h j (by simp [hj])
      rw [← t u, hp', hq', t]
    · intro y
      obtain ⟨v, hv⟩ := sur y
      refine ⟨l (y i) + r v, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [gi]; exact (s ..).1
      · rw [gd j h, AddMonoidHom.comp_apply, (s ..).2, hv j h]

theorem mark_pi [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (m : ∀ i, Mark T (α i)) :
    ∃ w : Mark T (∀ i, α i), ∀ i, Pi.evalAddMonoidHom α i ∈ P.spool w (m i) := by
  let := Fintype.ofFinite ι
  obtain ⟨k, f, hf, inj, sur⟩ := P.pi_aux (fun i => (m i).index) Finset.univ
  let g : T k →+ ∀ i, α i := {
    toFun := fun u i => (m i).e (f i u)
    map_zero' := funext fun i => by simp
    map_add' := fun _ _ => funext fun i => by simp
  }
  have gi : Function.Injective g :=
    fun _ _ h => inj _ _ fun i _ => (m i).e.injective (congrFun h i)
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := sur (fun i => (m i).e.symm (y i))
    exact ⟨v, funext fun i =>
      ((m i).e.eq_symm_apply).mp (hv _ (Finset.mem_univ i))⟩
  refine ⟨⟨k, AddEquiv.ofBijective g ⟨gi, gs⟩⟩, fun i => ?_⟩
  apply P.mem_of _ _ (hf i)
  intro; rfl

def stage : Stage where
  Mark := Mark T
  adm x U := P.adm x.index (x.pull U)
  wt x U := P.wt x.index (x.pull U)
  wire := P.spool
  mp x y := (P.mark_prod x y).choose
  mPi m := (P.mark_pi m).choose
  ms x U h := (P.mark_sub x U h).choose
  mq x U h := (P.mark_quo x U h).choose
  mt x e := ⟨_, x.e.trans e⟩
  adm_bot x := by rw [x.pull_bot]; exact P.adm_bot _
  adm_top _ := P.adm_top _
  adm_inf _ := P.adm_inf
  adm_sup x _ _ hu hv := by rw [x.pull_sup]; exact P.adm_sup hu hv
  wt_bot x := by rw [x.pull_bot, P.wt_bot]
  wt_mono _ _ _ hu hv h := P.wt_mono hu hv (AddSubgroup.comap_mono h)
  wt_val x _ _ hu hv := by rw [x.pull_sup]; exact P.wt_val hu hv
  adm_map {α β _ _ x y _ _} f u := by
    rw [y.pull_map (x := x)]
    exact P.adm_map f u
  adm_comap {α β _ _ x y _ _} f v := by
    rw [x.pull_comap y]
    exact P.adm_comap f v
  wt_map {α β _ _ x y f U} hf hu := by
    rw [Mark.pull_map x y]
    change _ + P.wt _ (x.pull U ⊓ x.pull f.ker) = _
    rw [x.pull_ker y]
    exact P.wt_map hf hu
  wid x := by apply P.mem_of _ _ (P.id _); intro; rfl
  wcomp := P.spool_comp _ _ _
  wpair {α β γ _ _ _ x y z f g} hf hg := by
    have h := (P.mark_prod y z).choose_spec.2.2
    rw [show f.prod g =
      (AddMonoidHom.inl β γ).comp f + (AddMonoidHom.inr β γ).comp g by ext <;> simp]
    exact (P.spool ..).add_mem (P.spool_comp _ _ _ h.1 hf) (P.spool_comp _ _ _ h.2 hg)
  wfst x y := (P.mark_prod x y).choose_spec.1
  wsnd x y := (P.mark_prod x y).choose_spec.2.1
  weval m := (P.mark_pi m).choose_spec
  wincl x U h := (P.mark_sub x U h).choose_spec
  wproj x U h := (P.mark_quo x U h).choose_spec
  wtrans x e := by apply P.mem_of x ⟨_, x.e.trans e⟩ (P.id _); intro; rfl

@[implicit_reducible] def obj (i : A) : P.stage.Obj :=
  ⟨T i, ⟨i, AddEquiv.refl _⟩⟩

theorem adm_obj (i) (U : AddSubgroup (T i)) :
    P.stage.adm (P.obj i).mark U ↔ P.adm i U := Iff.rfl

theorem wt_obj (i) (U : AddSubgroup (T i)) :
    P.stage.wt (P.obj i).mark U = P.wt i U := rfl

theorem hom {i j f} (h : f ∈ P.wire i j) : Obj.IsHom (P.obj i) (P.obj j) f :=
  Obj.IsHom.wire h

def tag (X : P.stage.Obj) : Mark T X := X.mark

def iso (X : P.stage.Obj) : P.obj (P.tag X).index ≅ₒ X :=
  have hf : (P.tag X).e.toAddMonoidHom ∈ P.stage.wire (P.obj _).mark X.mark :=
    P.mem_of (P.tag (P.obj (P.tag X).index)) (P.tag X) (P.id _) (fun _ => rfl)
  ⟨⟨_, Obj.IsHom.wire hf⟩, (P.tag X).e.injective, (P.tag X).e.surjective⟩

theorem cover (X : P.stage.Obj) : ∃ i, Nonempty (P.obj i ≅ₒ X) :=
  ⟨_, ⟨P.iso X⟩⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Presentation
