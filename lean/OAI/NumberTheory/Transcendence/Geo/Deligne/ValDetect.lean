module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.Geo.Deligne.RH
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend
public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocExact

/-!
# Detection on valuation points

Bounded-below Mayer–Vietoris cochain presheaves detect quasi-isomorphisms
on stalks.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

section Vanish

variable [RatioBlowup] {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
  {F : (SFT S)ᵒᵖ ⥤ Cx}

def DiesLocally (F : (SFT S)ᵒᵖ ⥤ Cx) (n : ℤ) : Prop :=
  ∀ (X : SFT S) (α : (F.obj (op X)).H n)
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {s : S.pt V} (x : X.pt s),
    ∃ (Y : SFT S) (f : Y ⟶ X) (y : Y.pt s),
      (F.map f.op).H n α = 0 ∧ f.pt y = x

lemma MV.vanish_step (hF : MV F) {n : ℤ} (h : DiesLocally F n)
    (prev : ∀ X, Subsingleton ((F.obj X).H (n-1))) (X) :
    Subsingleton ((F.obj X).H n) := by
  obtain ⟨X⟩ := X
  refine subsingleton_of_forall_eq 0 fun α => ?_
  have : AlgebraicGeometry.IsNoetherian X.X :=
    inferInstance
  suffices (F.map (𝟙 X).op).H n α = 0 by simpa using this
  refine rh_induction (X := X) (fun {_} f => (F.map f.op).H n α = 0)
    ?_ ?_ ?_ (fun x => h X α x)
  · intro _ _ f g e
    simp [e]
  · intro Y f e
    have := hF.empty e n
    exact Subsingleton.elim ..
  · intro Y Z W f i p exc hi hp
    have sq := SFT.isPullback_hom (IsPullback.of_hasPullback i p)
    apply (hF.square exc sq).joint_inj (sub_add_cancel n 1) (prev _)
    · simpa using hi
    · simpa using hp

lemma MV.vanish (hF : MV F) (hbb : Cx.BoundedBelowF F)
    (d : ℤ) (h : ∀ n, n ≤ d → DiesLocally F n)
    (n : ℤ) (hn : n ≤ d) (X) : Subsingleton ((F.obj X).H n) := by
  obtain ⟨b,hb⟩ := hbb
  induction k : (n-b+1).toNat generalizing n X with
  | zero =>
    have := hb X n (by omega)
    infer_instance
  | succ k ih =>
    exact hF.vanish_step (h n hn) (fun Y => ih (n-1) (by omega) Y (by omega)) X

end Vanish


lemma fiber_local (S : Site) {P : S.Objᵒᵖ ⥤ Cx} {Q : S.Objᵒᵖ ⥤ Cx}
    (u : Cx.NatX P Q) (hu : (S.assocMap P u).Qiso)
    {U} {p : S.pt} (x : S.ptOver U p) (n : ℤ) (α : (u.fiberX.obj (op U)).H n) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      (u.fiberX.map f.op).H n α = 0 := by
  obtain ⟨V,y,f,rfl,h⟩ := S.local_H_kernel (hu p n).1 x
    ((Cx.fiber.π (u.app (op U))).H n α)
    (((Cx.fiber.les _).mid n).apply_apply_eq_zero α)
  rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,
    ← Cx.fiber.π_map _ _ (u.naturality _).symm, Cx.Hom.comp_H] at h
  obtain ⟨β,e⟩ := ((Cx.fiber.les _).left (sub_add_cancel n 1)
    ((u.fiberX.map f.op).H n α)).mp h
  obtain ⟨W,z,g,rfl,hβ⟩ := S.local_H_image (hu p (n-1)).2 y β
  refine ⟨W,z,g ≫ f,S.map_comp ..,?_⟩
  rw [op_comp,u.fiberX.map_comp,Cx.comp_eq,Cx.Hom.comp_H,
    AddMonoidHom.comp_apply,← e]
  exact (Cx.fiber.naturality _ _ (u.naturality g.op).symm _ _).symm.trans
    (((Cx.fiber.les _).right _ _).mpr hβ)

attribute [local implicit_reducible] SnPair.openF


variable [RatioBlowup] [ValDensity] {K : Type} [Field K] [CharZero K]
  {F : (SchFT K)ᵒᵖ ⥤ Cx} {G : (SchFT K)ᵒᵖ ⥤ Cx}

/-- Bounded-below MV sheaves: valuation-local quasi-isomorphism implies
global quasi-isomorphism. -/
lemma MV.val_qiso (u : Cx.NatX F G) (hF : MV F) (hG : MV G)
    (hf : Cx.BoundedBelowF F) (hg : Cx.BoundedBelowF G)
    (hu : (assocMap (restrictMap u)).Qiso) :
    u.Qiso := by
  intro X
  refine Cx.fiber.acyclic_iff.mp fun i => (hF.fiber u hG).vanish (hf.fiberX u hg)
    i ?_ i le_rfl X
  intro n _ Y α V _ _ _ s
  obtain ⟨s,rfl⟩ : ∃ a, Sp.pt a = s := ⟨s.toRingHom,by simp⟩
  intro x
  let p := ValPt.of s
  obtain ⟨U,y,g,rfl⟩ := p.refines.exists_lift Y x
  obtain ⟨W,z,f,e,h⟩ := fiber_local (valSite K) (restrictMap u) hu (U := U)
    (p := p) y n ((u.fiberX.map g.op).H n α)
  refine ⟨W.U,f.U ≫ g,z,?_,(SFT.pt_comp _ _ _).trans (congrArg g.pt e)⟩
  rw [op_comp,u.fiberX.map_comp,Cx.comp_eq,Cx.Hom.comp_H]
  exact h

lemma MV.qiso_of_pairs (u : Cx.NatX F G) (hF : MV F) (hG : MV G)
    (hf : Cx.BoundedBelowF F) (hg : Cx.BoundedBelowF G)
    (hu : ∀ W : SNC K, (u.app (op W.U)).Qiso) :
    u.Qiso :=
  hF.val_qiso u hG hf hg ((valSite K).assocMap_qiso (fun W => hu W.unop))

end OAI.NumberTheory.Transcendence.Deligne
