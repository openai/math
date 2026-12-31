module

public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-! # Still seeds in nested samples -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG Filter Supply

section

variable {I J : Type} {M : Machine J} {U : UFrame I} {S : I → Type}
    {p : ∀ i, S i → J} (c : Clippings U M p)
    {D : Type} [AddCommGroup D] (eff : D → Prop)

/-- Clip inventory restricted to still widths. -/
@[instance_reducible] def ice : Grove M :=
  ⟨c.flat,{a : c.Clip // c.Still a.grain a.width},fun a => a.val.grain⟩

def melt : c.ice.graph.Map c.grove.graph :=
  ⟨Subtype.val,fun e => e⟩

def thaw : (c.ice.seeds eff).Map (c.grove.seeds eff) :=
  c.melt.box (.id _)

/-- Without identity-composition on edges. -/
def eraseIce : c.ice.graph.Map c.flat.grove.graph :=
  c.melt.comp c.erase

def forgetIce : (c.ice.seeds eff).Map (c.flat.grove.seeds eff) :=
  c.eraseIce.box (.id _)

lemma thaw_forget : (c.thaw eff).comp (c.forget eff) = c.forgetIce eff := by
  unfold Graph.Map.comp forgetIce Graph.Map.box
  apply congrArg
  funext _ _ e; cases e <;> rfl

end

variable {J K : Type} {V : UFrame J} {M : Machine K}
    {T : J → Type} {p : ∀ j, T j → K}
    {I : Type} {W : UFrame I} {H : I → Type} {Z : ∀ i, UFrame (H i)}
    (c : Clippings V M p)

def bunch (p : ∀ j, T j → K) (r : Sigma H → J) (i)
    (s : Σ h, T (r ⟨i,h⟩)) : K :=
  p _ s.2

structure Nest (r : (W.bind Z).Reindex V) where
  mid (i) : Hedge (M.retake (bunch p r i))
  direct : c.Valid
  valid : (Clippings.mk (U := W) c.flat mid).Valid
  ae (i) (P : (Σ h, T (r ⟨i,h⟩)) → Prop) :
    (∀ᶠ s in (mid i).st.U.f, P s) ↔
      ∀ᶠ h in (Z i).f, ∀ᶠ t in (c.row (r ⟨i,h⟩)).st.U.f, P ⟨h,t⟩

namespace Nest
variable {c} {r : (W.bind Z).Reindex V}
    (n : c.Nest r)

def outer : Clippings W M (bunch p r) :=
  ⟨c.flat,n.mid⟩

theorem outer_valid : n.outer.Valid := n.valid

def inner (i) : Clippings (Z i) (M.retake (bunch p r i)) Sigma.mk :=
  ⟨n.mid i,fun h => c.row (r ⟨i,h⟩)⟩

theorem exists_width (v : n.outer.ice.V) :
    ∃ z, c.Still v.val.grain z := by
  have h : ∀ᶠ j in V.f, ∃ z, ∀ᶠ t in (c.row j).st.U.f,
      v.val.grain.year (p j t) = z := by
    rw [← r.eventually_iff,W.eventually_bind]
    exact v.property.mono fun i h =>
      ((n.ae i _).mp h).mono fun _ k => ⟨_,k⟩
  obtain ⟨s,hs,k⟩ := eventually_iff_exists_mem.mp h
  choose! z k using k
  exact ⟨z,(eventually_mem_set.mpr hs).mono fun j a => k j a⟩

def earlier : n.outer.ice.graph.Map c.grove.graph where
  obj v :=
    ⟨_,v.val.grown,(n.exists_width v).choose,
      n.direct.eligible v.val.grown (n.exists_width v).choose_spec⟩
  map f := f

variable {D : Type} [AddCommGroup D] (eff : D → Prop)

def early : (n.outer.ice.seeds eff).Map (c.grove.seeds eff) :=
  n.earlier.box (.id _)

theorem early_forget : (n.early eff).comp (c.forget eff) =
    n.outer.forgetIce eff := by
  unfold Graph.Map.comp forgetIce Graph.Map.box
  apply congrArg
  funext _ _ e; cases e <;> rfl

def extra (i) (v : n.outer.ice.V) :=
  ∀ᶠ h in (Z i).f, (c.clip (r ⟨i,h⟩)).ok (n.earlier.obj v)

theorem extra_ae (v) : ∀ᶠ i in W.f, n.extra i v :=
  (W.eventually_bind.mp <| r.tendsto.eventually
    (n.direct.clip.ok (n.earlier.obj v)))

def iceLift (i) : (n.outer.ice.seeds eff).Dap ((n.mid i).grove.seeds eff) :=
  (n.outer.lift eff i).pre (n.outer.thaw eff)

def lift (i) : (n.outer.ice.seeds eff).Dap ((n.inner i).grove.seeds eff) where
  ok v := (n.iceLift eff i).ok v ∧ n.extra i v.1
  has e := (n.iceLift eff i).has e
  obj v h := (⟨_,h.1,fun j => (n.earlier.obj v.1).width (r ⟨i,j⟩),h.2⟩,v.2)
  map
    | .horizontal _ _,h,_,_ => by
      apply Graph.BoxEdge.horizontal
      exact ⟨_,h⟩
    | .vertical _ e,_,_,_ => .vertical _ e

theorem iceLift_total : Graph.Dap.Total W.f (n.iceLift eff) :=
  (n.outer_valid.total eff).pre _

theorem lift_total : Graph.Dap.Total W.f (n.lift eff) :=
  ⟨fun v => ((n.iceLift_total eff).ok v).and (n.extra_ae v.1),
    fun e => (n.iceLift_total eff).has e⟩

variable {eff}

theorem map_forget (i) {v w} (e : (n.outer.ice.seeds eff).edge v w)
    (he a b) :
    ((n.inner i).forget eff).map ((n.lift eff i).map e he a b) =
      (n.iceLift eff i).map e he a.1 b.1 := by
  cases e <;> rfl

theorem has_map (i) (h) {v w} (e : (n.outer.ice.seeds eff).edge v w)
    (he a b)
    (f : (c.lift eff (r ⟨i,h⟩)).has ((n.early eff).map e)) :
    ((n.inner i).lift eff h).has ((n.lift eff i).map e he a b) := by
  cases e <;> exact f

theorem map_early (i) (h) {v w} (e : (n.outer.ice.seeds eff).edge v w)
    (he a b)
    (f : (c.lift eff (r ⟨i,h⟩)).has ((n.early eff).map e))
    (pv : (c.lift eff (r ⟨i,h⟩)).ok ((n.early eff).obj v))
    (pw : (c.lift eff (r ⟨i,h⟩)).ok ((n.early eff).obj w)) :
    ((n.inner i).lift eff h).map ((n.lift eff i).map e he a b)
      (n.has_map i h e he a b f) pv pw =
      (c.lift eff (r ⟨i,h⟩)).map ((n.early eff).map e) f pv pw := by
  cases e <;> rfl

open _root_.CategoryTheory Limits

theorem mid_glimmers {X : I → Type*} [∀ i, Category* (X i)] [∀ i, HasZeroObject (X i)]
    [∀ i, HasZeroMorphisms (X i)]
    (x : ∀ i, ((n.mid i).grove.seeds eff).Rep (X i)) :
    Glimmers W.f
      (fun i => ((n.outer.lift eff i).fill (x i)).pre (n.outer.thaw eff))
      (fun i => (n.lift eff i).fill ((x i).pre ((n.inner i).forget eff))) := by
  refine (n.lift_total eff).gloss ?_ (fun i => Graph.Dap.gloss _ _)
  intro i
  exact {
    iso v a := (n.outer.lift eff i).iso (x i) _ a.1
    nat e h a b := by
      dsimp only [Graph.Rep.pre]
      rw [n.map_forget]
      exact (n.outer.lift eff i).nat (x i) _ h a.1 b.1
  }

private theorem splice {C : Type*} [Category* C] {A A' B B' X X' Y Y' : C}
    {f : A ⟶ A'} {g : B ⟶ B'} {x : X ⟶ X'} {y : Y ⟶ Y'}
    {a : A ≅ Y} {a' : A' ≅ Y'} {b : B ≅ X} {b' : B' ≅ X'} {p : X ≅ Y} {p' : X' ≅ Y'}
    (e : f ≫ a'.hom = a.hom ≫ y)
    (h : g ≫ b'.hom = b.hom ≫ x)
    (k : x ≫ p'.hom = p.hom ≫ y) :
    f ≫ (a' ≪≫ (b' ≪≫ p').symm).hom = (a ≪≫ (b ≪≫ p).symm).hom ≫ g := by
  apply (cancel_mono ((b' ≪≫ p').hom)).mp
  have m : g ≫ (b' ≪≫ p').hom = (b ≪≫ p).hom ≫ y := by
    rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,h,Category.assoc,k,Category.assoc]
  rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,Category.assoc,
    Iso.inv_hom_id, Category.comp_id,e]
  rw [Category.assoc,m]
  simp

theorem early_glimmers {X : J → Type*} [∀ j, Category* (X j)] [∀ j, HasZeroObject (X j)]
    [∀ j, HasZeroMorphisms (X j)]
    (x : ∀ j, ((c.row j).grove.seeds eff).Rep (X j)) :
    Glimmers (W.bind Z).f
      (fun z => ((c.lift eff (r z)).fill (x (r z))).pre (n.early eff))
      (fun z => (n.lift eff z.1).fill (((n.inner z.1).lift eff z.2).fill (x (r z)))) := by
  have u := n.direct.total eff
  have k := n.lift_total eff
  have t := (W.bindFst Z).tendsto
  refine Glimmers.of_partial (fun z v =>
    (c.lift eff (r z)).ok ((n.early eff).obj v) ∧ (n.lift eff z.1).ok v)
      (fun v => (r.tendsto.eventually (u.ok _)).and (t.eventually (k.ok v)))
      (fun z v h => (c.lift eff (r z)).iso (x (r z)) _ h.1 ≪≫
        ((n.lift eff z.1).iso _ v h.2 ≪≫
          ((n.inner z.1).lift eff z.2).iso (x (r z)) ((n.lift eff z.1).obj v h.2) h.1).symm) ?_
  intro v w e
  refine ((r.tendsto.eventually (u.has ((n.early eff).map e))).and
    (t.eventually (k.has e))).mono ?_
  rintro ⟨i,h⟩ ⟨j,l⟩ a b
  refine splice ((c.lift eff (r ⟨i,h⟩)).nat _ _ j a.1 b.1)
    ((n.lift eff i).nat _ e l a.2 b.2) ?_
  rw [← n.map_early i h e l a.2 b.2 j a.1 b.1]
  exact ((n.inner i).lift eff h).nat (x _) _ (n.has_map i h e l a.2 b.2 j) a.1 b.1

end Nest
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
