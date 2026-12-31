module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Garden
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Soil
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-! # Horizontal solvency: including decks and stripping guards -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open DG _root_.CategoryTheory Supply Filter

variable {I : Type} {M : Machine I}
  {C : Type} [Category.{0} C] [Preadditive C]

/-- Solvent on the full grove. -/
structure Solvent (H : Hedge M) (X : H.grove.graph.Rep C) : Prop
    extends H.Basic, H.Soil where
  plants : H.grove.Plants X
  turnip : ∃ T, H.grove.Cooperates X T ∧ T.Strong H H.guard False

variable {H : Hedge M} {X : H.grove.graph.Rep C}
  {A : Graph} {u : A.Map H.grove.graph} {P : Aglet I → Prop}

theorem Basic.plotter (h : H.Basic)
    (src : ∀ i, P (u.obj i).val.ag)
    (hits : ∀ i : H.Plot, P i.val.ag → ∃ j, u.obj j = i)
    (lf : ∀ {i j} (e : H.grove.edge (u.obj i) (u.obj j)),
      ∃ f, (u.map f).shoot.Same H.st.U e.shoot) :
    H.Plotter P H.guard u :=
  ⟨h,h.guard,⟨.of_forall fun _ _ _ _ _ => id⟩,src,hits,fun e _ => lf e⟩

theorem Solvent.shelters (h : H.Solvent X) (patch : H.Patch P)
    (π : H.Plotter P H.guard u) : H.Shelters X u :=
  let ⟨_,c,s⟩ := h.turnip
  π.shelters patch h.plants c s

section overlay

variable {R : M.Revision}

def deck (H : Hedge M) := fun i => (H.st.K i).tokens

/-- Same face and region, guard inherited both ways. -/
structure Like (H : Hedge M) (K : Hedge (M.revise R)) : Prop where
  face : H.st.F = K.st.F
  region : ∀ᶠ i in H.st.U.f, K.region i ≤ H.region i
  guard : ∀ᶠ i in H.st.U.f,
    Guard.Inherits (M := M.revise R) (R := M.R) K.guard H.guard i (H.deck i)

structure Retains (H : Hedge M) (K : Hedge (M.revise R))
    : Prop extends H.Like K where
  lane : ∃ l, Leading K.st.U K.st.K K.st.F l ∧
    ∀ᶠ i in K.st.U.f, (l i).tokens ⊆ H.deck i

variable {K : Hedge (M.revise R)}

theorem Includes.src (j : H.Includes K) {a} (h : H.Grown a) :
    K.Keeps H.deck H.roles a.ag := by
  unfold Keeps
  rw [← j.filter]
  exact h.usage.valid.and h.usage.roles

theorem Includes.hits (j : H.Includes K) {a} (h : K.Grown a)
    (p : K.Keeps H.deck H.roles a.ag) (eq : H.st.F = K.st.F) :
    H.Grown a := by
  constructor
  · rw [j.filter,eq]
    exact ⟨⟨p.mono (fun _ e => e.1),h.usage.fits⟩,h.usage.regular,
      p.mono (fun _ e => e.2),h.usage.spare⟩
  · rw [j.filter,eq]; exact h.width
  · rw [j.filter]; exact h.bound

theorem Includes.plotter (j : H.Includes K) (w : H.Like K) (h : K.Basic) :
    K.Plotter (K.Keeps H.deck H.roles) K.guard j.graph := by
  refine h.plotter (fun a => j.src a.property) ?_ ?_
  · rintro ⟨a,u⟩ p
    exact ⟨⟨_,j.hits u p w.face⟩,rfl⟩
  intro a b e
  let f := Shoot.clone (M := M.revise R) M.R e.shoot
  have t : ∀ᶠ i in H.st.U.f, (e.shoot.val i).Twin (f.val i) := by
    filter_upwards [a.property.usage.valid,b.property.usage.valid,j.covers] with i x y c
    exact Car.twin_clone _ (c.symm.obj ((Housed.deg y).sub (Housed.deg x)))
  have leg : H.Legal f := by
    refine ⟨?_,?_,?_⟩
    · rw [j.filter]
      exact e.legal.width
    · have z := e.legal.supports
      erw [← j.filter] at z
      filter_upwards [z,w.region,t] with i s l t
      exact t.subst (p := fun _ v => (M.bench i).s.Supports _ v) (s.mono l)
    · have z := e.legal.accepts
      erw [← j.filter] at z
      filter_upwards [a.property.usage.valid,b.property.usage.valid,w.guard,z] with i x y g v
      exact g ((Housed.deg y).sub (Housed.deg x)) (e.shoot.val i) v
  refine ⟨⟨_,leg⟩,?_⟩
  rw [← j.filter]
  exact t.mono fun _ t => t.symm.clone_eq


theorem Includes.shelters (j : H.Includes K) {X : K.grove.graph.Rep C}
    (r : H.Retains K) (role : HasRole H.st.U H.roles)
    (w : K.Solvent X) : K.Shelters X j.graph := by
  have s : K.Subsoil H.deck H.roles :=
    ⟨w.inflate,r.lane,by rwa [← j.filter],by rw [← j.filter]; exact j.roles⟩
  exact w.shelters s.patch (j.plotter r.toLike w.toBasic)

end overlay

/- Literal restriction. Also as a model for other literal inclusions. -/
section guards

variable {G : Guard M}

structure Strips (H : Hedge M) (X : H.grove.graph.Rep C) (G : Guard M) : Prop
    extends H.Basic, H.Soil where
  plants : H.grove.Plants X
  healthy : G.Healthy H.st.U
  narrow : G.Narrower H.guard H.st.U
  turnip : ∃ T, H.grove.Cooperates X T ∧ T.Strong H G True

def widen (k : G.Narrower H.guard H.st.U) :
    (H.withGuard G).grove.graph.Map H.grove.graph where
  obj a := ⟨a.val,⟨a.property.usage,a.property.width,a.property.bound⟩⟩
  map e := ⟨_, Legal.widen e.legal k⟩

theorem Strips.resolves (w : H.Strips X G)
    (hits : ∀ a, ∃ i, u.obj i = a)
    (lift : ∀ {i j} (e : H.grove.edge (u.obj i) (u.obj j)),
      permits H.st.U G e.shoot → ∃ f, (u.map f).shoot.Same H.st.U e.shoot) :
    X.Resolves u :=
  let π : H.Plotter (fun _ => True) G u :=
    ⟨w.toBasic,w.healthy,w.narrow,fun _ => trivial,fun a _ => hits a,lift⟩
  let ⟨_,c,s⟩ := w.turnip
  π.strips w.toSoil.patch w.plants c s

theorem Strips.widen_resolves (w : H.Strips X G) :
    X.Resolves (widen w.narrow) := by
  refine w.resolves ?_ ?_
  · rintro ⟨a,h⟩
    exact ⟨⟨a,withGuard_grown h⟩,rfl⟩
  · intro _ _ e k
    exact ⟨⟨e.shoot,e.legal.width,e.legal.supports,k⟩,Shoot.Same.refl ..⟩

end guards

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
