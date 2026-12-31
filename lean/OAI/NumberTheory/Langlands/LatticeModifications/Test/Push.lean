module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.DG.Whisk

/-! # Relief action on testers and representations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Collapse

variable {ι κ : Type} (S : Test ι)

/-- Slightly more general than `Test.Morphism`: relations may land only
in the thick closure. -/
structure Up (T : Test κ) where
  f : S.Packet ⥤ T.Packet
  [add : f.Additive]
  preserves (X : S.Tw.Obj) : S.rel X → T.null ((cpx.map f).obj X)

attribute [instance] Up.add

/-- Packet relief. -/
structure Push where
  move : S.Up S
  s : 𝟭 S.Packet ⟶ move.f

variable {S} {T : Test κ}

def Up.Shift (f : S.Up S) (v : ι → ℚ) : Prop :=
  (∀ a, S.label (f.f.obj a) = S.label a - v) ∧
  (∀ a, S.rank (f.f.obj a) = S.rank a)

/-- Coherence laws needed to apply the action machinery.
Order convention: e then d on packets, d then e on tester representations.
`comm`: backing d through applying e to a representation.
E sends d(t) under e.pull: d-arrow upstairs is E.pull.X s_d. -/
structure Push.Law {D : Type} [AddCommMonoid D] (M : D → S.Push) : Prop where
  zero : IsIso (M 0).s
  add (d e : D) :
    ∃ i : (M (d+e)).move.f ≅ (M e).move.f ⋙ (M d).move.f,
    ∀ a, (M (d+e)).s.app a ≫ i.hom.app a =
      (M d).s.app a ≫ (M d).move.f.map ((M e).s.app a)
  comm (d e : D) :
    ∃ i : (M e).move.f ⋙ (M d).move.f ≅ (M d).move.f ⋙ (M e).move.f,
    ∀ a, (M d).s.app ((M e).move.f.obj a) ≫ i.hom.app a =
      (M e).move.f.map ((M d).s.app a)
  self (d : D) (a) :
    (M d).s.app ((M d).move.f.obj a) = (M d).move.f.map ((M d).s.app a)

/-! ## Promoting packet arrows

We name the operations *totally*, independently of theorem-building.
Law intended only as a seam. `Avatar` compares the enhancement on the tester
with the move on packets, in the whole packet representation category.
-/

abbrev Up.lin (f : S.Up T) :=
  (DG.lin.map f.f).enh

abbrev Up.Avatar (f : S.Up T) (F : Enh S.T T.T) :=
  F.comp S.embed ≅ T.embed.comp f.lin

def Up.lift (f : S.Up T) : Enh S.T T.T :=
  letI : Nonempty (Enh S.T T.T) :=
    ⟨(S.T ⇉ T.T).triCat.hasZero.zero.choose⟩
  Classical.epsilon (fun F => Nonempty (f.Avatar F))

/-- The specification of a move begun at the identity. -/
def Push.At (m : S.Push) (α : S.T.eta ⟶ m.move.lift) : Prop :=
  ∃ i : m.move.Avatar m.move.lift,
    ∃ s : (lin S.Packet).eta ⟶ m.move.lin,
    (∀ a : S.Packet, atV s a = (lin.ι _).map (m.s.app a)) ∧
    preMap S.embed α ≫ i.hom =
      eqToHom (by rw [DGCat.Obj.comp_eta, DGCat.Obj.eta_comp]) ≫ postMap S.embed s

def Push.core (m : S.Push) : Mark S.T where
  T := m.move.lift
  s := Classical.epsilon m.At

/-- Naming vertical arrows on the pullback of tester representations.
The same choice will transport chord-paths. -/
structure Reply (S : Test ι) (C : DGCat.{0}) where
  map : {F G : Enh S.T S.T} → (F ⟶ G) → ((F.pre C).enh ⟶ (G.pre C).enh)

-- Avoid unnecessary reductions through enhancements when comparing
-- instances with a common projection.
set_option backward.isDefEq.lazyProjDelta false

variable (C : DGCat.{0})
variable (S)

structure Reply.Good (r : Reply S C) : Prop where
  comp {F G H : Enh S.T S.T} (f : F ⟶ G) (g : G ⟶ H) :
    r.map (f ≫ g) = r.map f ≫ r.map g
  onV {F G : Enh S.T S.T} (f : F ⟶ G) (X) :
    atV (r.map f) X = postMap X f

def answer : Reply S C :=
  letI : Nonempty (Reply S C) := ⟨⟨fun _ => 0⟩⟩
  @Classical.epsilon (Reply S C) _ (Reply.Good S C)

variable {S}

def Push.mark (m : S.Push) : Mark (S.Rep C) where
  T := (m.core.T.pre C).enh
  s := by
    let u : (S.T ⇉ C).eta ⟶ (S.T.eta.pre C).enh :=
      eqToHom (by rw [DGCat.Obj.eta_pre, Strict.id_enh])
    have := u ≫ (S.answer C).map m.core.s
    exact this


/-- Transfer-spec class; expected theorem. -/
class PushLaw : Prop where
  avatar {ι κ : Type} {S : Test ι} {T : Test κ} (f : S.Up T) :
    Nonempty (f.Avatar f.lift)
  core {ι : Type} {S : Test ι} (m : S.Push) : m.At m.core.s
  reply {ι : Type} (S : Test ι) (C : DGCat.{0}) :
    Reply.Good S C (S.answer C)
  mark {ι : Type} {S : Test ι} {D : Type} [AddCommMonoid D] {M : D → S.Push} :
    Push.Law M → ∀ (C : DGCat.{0}), Mark.Law (fun d => (M d).mark C)
  /-- If the shift can be undone by a packet unit, it is pointwise iso to identity.
  Moreover, an arrow nullified by postcomposing such a unit goes to zero. -/
  undo {ι : Type} {S : Test ι} (m : S.Push) (η : m.move.f ⟶ 𝟭 S.Packet)
      (units : ∀ t, IsIso (S.gen.map (η.app t))) (C : DGCat.{0}) (X) :
    Nonempty ((m.mark C).obj X ≅ X) ∧
      ((∀ t, m.s.app t ≫ η.app t = 0) → (m.mark C).arrow X = 0)

variable [PushLaw]

theorem Push.Law.mark {D : Type} [AddCommMonoid D] {M : D → S.Push} (h : Push.Law M) :
    Mark.Law (fun d => (M d).mark C) :=
  PushLaw.mark h C


omit [PushLaw] in
theorem embed_map {a b : S.Packet} (x : a ⟶ b) :
    S.embed.h.map ((lin.ι _).map x) = S.gen.map x := by
  have := Functor.congr_hom S.embed_h x
  have hh : S.embed.h.map ((lin.ι _).map x) = 𝟙 _ ≫ S.gen.map x ≫ 𝟙 _ := this
  rw [Category.id_comp, Category.comp_id] at hh
  exact hh


omit [PushLaw] in
theorem atV_eqToHom {K : Shape} {D : DGCat.{0}} {F G : Diag K D} (e : F = G) (x) :
    atV (eqToHom e) x = eqToHom (by rw [e]) := by
  cases e
  exact atV_id _ _

@[instance_reducible] def Up.Avatar.onPackets
    {f : S.Up T} {F : Enh S.T T.T} (i : f.Avatar F) :
    S.gen ⋙ F.h ≅ f.f ⋙ T.gen :=
  NatIso.ofComponents (fun a => (vert (K := (DG.lin S.Packet).bar) _ a).h.mapIso i) (by
    intro a b x
    have h := (natH i.hom).naturality ((lin.ι _).map x)
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map,Strict.enh_h_map] at h
    change _ = _ ≫ T.embed.h.map ((lin.ι _).map (f.f.map x)) at h
    rw [embed_map,embed_map] at h
    exact h)

theorem Up.lift_gen (f : S.Up T) :
    Nonempty (S.gen ⋙ f.lift.h ≅ f.f ⋙ T.gen) :=
  (PushLaw.avatar f).map Avatar.onPackets

set_option backward.isDefEq.respectTransparency.types false in
theorem Push.core_on (m : S.Push) :
    ∃ i : S.gen ⋙ m.core.h ≅ m.move.f ⋙ S.gen,
      ∀ a, m.core.arrow (S.gen.obj a) ≫ i.hom.app a = S.gen.map (m.s.app a) := by
  obtain ⟨i,s,t,h⟩ := PushLaw.core m
  refine ⟨i.onPackets, fun a => ?_⟩
  have := congrArg (fun u => atV u a) h
  rw [atV_comp, atV_preMap, atV_comp, atV_postMap, atV_eqToHom, t] at this
  exact this.trans ((Category.id_comp _).trans (embed_map _))


theorem Push.arrow_mark (m : S.Push) (X : (S.Rep C).Obj) :
    (m.mark C).arrow X = eqToHom (DGCat.Obj.comp_eta X).symm ≫ postMap X m.core.s := by
  change atV (eqToHom _ ≫ (S.answer C).map m.core.s) _ = _
  rw [atV_comp, atV_eqToHom, (PushLaw.reply S C).onV]

omit [PushLaw] in
theorem atPacket_map {X Y : (S.Rep C).Obj} (f : X ⟶ Y) (a) :
    (S.atPacket C a).h.map f = atV f (S.gen.obj a) := rfl

theorem Push.recognizes (m : S.Push) (X : (S.Rep C).Obj) :
    ∃ i : S.gen ⋙ ((m.mark C).obj X).h ≅ m.move.f ⋙ S.gen ⋙ X.h, ∀ a,
      ((S.atPacket C a).h.map ((m.mark C).arrow X)) ≫ i.hom.app a =
        (S.gen ⋙ X.h).map (m.s.app a) := by
  obtain ⟨i, h⟩ := m.core_on
  let cmp : S.gen ⋙ (X.comp m.core.T).h ≅ m.move.f ⋙ S.gen ⋙ X.h :=
    NatIso.ofComponents (fun a => X.h.mapIso (i.app a)) (by
      intro a b f
      change (X.comp m.core.T).h.map _ ≫ _ = _
      rw [X.comp_h_map]
      have e := congrArg X.h.map (i.hom.naturality f)
      rw [X.h.map_comp, X.h.map_comp] at e
      exact e)
  refine ⟨cmp, fun a => ?_⟩
  have e0 : @Eq (X ⟶ X.comp m.core.T) ((m.mark C).arrow X)
      (eqToHom (DGCat.Obj.comp_eta X).symm ≫ postMap X m.core.s) := m.arrow_mark C X
  have e := congrArg (fun u : X ⟶ X.comp m.core.T => atV u (S.gen.obj a)) e0
  rw [atV_comp, atV_eqToHom, atV_postMap] at e
  have e' := congrArg X.h.map (h a)
  rw [X.h.map_comp] at e'
  have e2 : atV ((m.mark C).arrow X) (S.gen.obj a) = X.h.map (m.core.arrow (S.gen.obj a)) :=
    e.trans (Category.id_comp _)
  have e3 := congrArg (fun u : X.h.obj (S.gen.obj a) ⟶ X.h.obj (m.core.obj (S.gen.obj a)) =>
      u ≫ X.h.map (i.hom.app a)) e2
  rw [atPacket_map]
  exact e3.trans e'

end OAI.NumberTheory.Langlands.LatticeModifications.Test
