module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap

/-!
# Labelled presentations lifting maps into deck quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k l : Type} [CommRing k] [CommRing l] {D : Display k} {E : Display l}
variable {G : Type} [Group G] {e : Retag k l} {S : Deck E G}

/-- Refine a labelled presentation to read deck labels. -/
structure Legend (P : Presentation D) (F : View e D S.quot) where
  lab {X : D.Test} : P.val X → G
  tag {X Y} {f : X ⟶ Y} {x y} : P.Matches f x y → lab y = S.tag (F.map f) * lab x
  rich {X} (g : G) : Locally X fun Y f => ∃ y : P.val Y, g = S.tag (F.map f) * lab y
  detects {X} {x y : P.val X} : lab x = lab y →
    Locally X fun _ f => P.rel _ (P.map f x) (P.map f y)


namespace Legend

variable {P : Presentation D} {F : View e D S.quot} (L : Legend P F)
variable {X Y Z : P.site.Test}

def index (X) := L.lab (P.label X)

theorem index_eq (f : X ⟶ Y) :
    L.index Y = S.tag (F.map (P.proj.map f)) * L.index X :=
  L.tag (P.proj_matches f)

abbrev obj (X : P.site.Test) :=
  (S.move (L.index X)⁻¹).obj (S.up (F.obj (P.proj.obj X)))

/-- Canonical isomorphism, from down-up to up-down. -/
def adjIso (X : P.site.Test) : S.incl.obj (L.obj X) ≅ F.obj (P.proj.obj X) :=
  (asIso (S.shift (L.index X)⁻¹ (S.up (F.obj (P.proj.obj X))))).symm

def adj (X : P.site.Test) : S.incl.obj (L.obj X) ⟶ F.obj (P.proj.obj X) :=
  (L.adjIso X).hom

instance (X) : IsIso (L.adj X) := by unfold adj; infer_instance

@[simp] theorem adj_tag (X) : S.tag (L.adj X) = L.index X := by
  simpa only [S.tag_shift,inv_inv] using! S.tag_inv (S.shift (L.index X)⁻¹ (S.up (F.obj (P.proj.obj X))))
@[simp] theorem adj_base (X) : baseMap (L.adj X) = 𝟙 _ := by
  simpa only [S.base_shift,IsIso.inv_id] using! baseMap_inv (S.shift (L.index X)⁻¹ (S.up (F.obj (P.proj.obj X))))

def map (f : X ⟶ Y) : L.obj X ⟶ L.obj Y :=
  S.ofTag (L.adj X ≫ F.map (P.proj.map f) ≫ inv (L.adj Y)) (by
    simp [L.index_eq f, mul_assoc])

@[reassoc] theorem comm (f : X ⟶ Y) :
    S.incl.map (L.map f) ≫ L.adj Y = L.adj X ≫ F.map (P.proj.map f) := by
  simp [map]


/-- The upstairs span leg. -/
abbrev route : View e P.site E where
  data X := (L.obj X).data
  map' := L.map
  id' X := S.incl_injective ((cancel_mono (L.adj X)).mp (by simp [L.comm]))
  comp' _ _ := S.incl_injective ((cancel_mono (L.adj _)).mp (by simp [L.comm, L.comm_assoc]))
  base' f := by simpa using congrArg baseMap (L.comm f)

variable [IsSite D] [IsSite E] [IsDenseView F]

instance : IsSiteView L.route where
  vflat {X Y f} h := by
    refine ⟨?_, by rw [View.base_map]; exact h.flat⟩
    apply S.cartesian_of_incl
    change Cartesian (S.incl.map (L.map f))
    refine Cartesian.of_comp (g := L.adj Y) ?_ (.of_iso _)
    rw [L.comm]
    exact (Cartesian.of_iso _).comp (F.vflat
      ⟨(P.cartesian_iff _).mp h.cartesian, h.flat⟩).cartesian


omit [IsSite E] in
private theorem factor (Y : E.Test) :
    Locally (S.incl.obj Y) (fun Z f => ∃ (X : P.site.Test)
      (i : Z ⟶ S.incl.obj (L.obj X)) (j : L.obj X ⟶ Y),
        i ≫ S.incl.map j = f) := by
  refine (F.hit _).bind ?_
  rintro Z f ⟨U,g,h,rfl⟩
  suffices Locally (F.obj U) (fun W b => ∃ (X : P.site.Test)
      (i : W ⟶ S.incl.obj (L.obj X)) (j : L.obj X ⟶ Y),
        i ≫ S.incl.map j = b ≫ h) by simpa using this.pull g
  refine F.mapLocally (L.rich (S.tag h)⁻¹) ?_
  rintro V a ⟨v,hv⟩ W i
  let X := P.test V v
  let k := L.adj X ≫ F.map a ≫ h
  have eq : S.tag k = 1 := by
    change S.tag (L.adj X ≫ _) = _
    rw [S.tag_comp, L.adj_tag]
    change S.tag (F.map a ≫ h) * L.lab v = _
    rw [S.tag_comp, mul_assoc, ← hv, mul_inv_cancel]
  refine ⟨X,i ≫ inv (L.adj X), S.ofTag k eq, ?_⟩
  rw [S.incl_ofTag,Category.assoc]
  dsimp only [k]
  rw [IsIso.inv_hom_id_assoc]
  exact (Category.assoc ..).symm


instance : IsDenseView L.route where
  cover Y := by
    refine ((L.factor Y).comap S.incl).mono ?_
    rintro Z f ⟨X,i,j,e⟩
    have ti : S.tag i = 1 := by simpa using congrArg S.tag e
    exact ⟨X,S.ofTag i ti, j, S.incl_injective (by rw [S.incl.map_comp, S.incl_ofTag, e])⟩
  full {X Y} f := by
    change L.obj X ⟶ L.obj Y at f
    let b := inv (L.adj X) ≫ S.incl.map f ≫ L.adj Y
    refine ((IsDenseView.full b).comap P.proj).bind ?_
    rintro Z g ⟨h,he⟩
    have tag : L.index Y = S.tag (F.map h) * L.index Z := by
      simp [he,b,mul_assoc, ← L.index_eq g]
    have eq : L.lab (P.label Z) = L.lab (P.map h (P.label Y)) :=
      mul_left_cancel (tag.symm.trans (L.tag (P.matches_map ..)))
    refine ((L.detects eq).comap P.proj).mono ?_
    intro W i rel
    have mat : P.Matches (P.proj.map i ≫ h) (P.label W) (P.label Y) := by
      rw [Presentation.Matches, P.map_comp]
      exact (P.equiv _).trans (P.proj_matches i) rel
    let j : W ⟶ Y := P.arr _ mat
    suffices L.map j = L.map (i ≫ g) ≫ f from ⟨j,this⟩
    apply S.incl_injective
    apply (cancel_mono (L.adj Y)).mp
    rw [L.comm, show P.proj.map j = P.proj.map i ≫ h from rfl]
    rw [F.map_comp, he, S.incl.map_comp]

    have h' := L.comm_assoc (i ≫ g) b
    simpa [b] using h'.symm
  faithful {X Y} f g eq := by
    change L.map f = L.map g at eq
    have e : F.map (P.proj.map f) = F.map (P.proj.map g) := by
      rw [← cancel_epi (L.adj X), ← L.comm, ← L.comm, eq]
    exact ((IsDenseView.faithful _ _ e).comap P.proj).mono fun _ _ h => P.hom_ext h

end Legend


namespace Legend
variable {P : Presentation D} {F : View e D S.quot}

/-- A motion turns backward indices by right multiplication by the inverse. -/
def Turns (L : Legend P F) (v : P.Hom P) (g : G) : Prop :=
  ∀ X, L.index (v.siteMap.obj X) = L.index X * g⁻¹

variable {L : Legend P F} {v : P.Hom P} {g : G}

def Turns.bridge (h : L.Turns v g) (X : P.site.Test) :
    (S.move g).obj (L.route.obj X) ⟶ L.route.obj (v.siteMap.obj X) :=
  S.ofTag (inv (S.shift g _) ≫ L.adj X ≫ inv (L.adj (v.siteMap.obj X))) (by
    simp only [S.tag_comp,S.tag_inv,S.tag_shift,L.adj_tag,h X]
    simp [mul_assoc])

@[reassoc] theorem Turns.bridge_comm (h : L.Turns v g) (X : P.site.Test) :
    S.shift g _ ≫ S.incl.map (h.bridge X) ≫ L.adj (v.siteMap.obj X) = L.adj X := by
  unfold Turns.bridge
  rw [S.incl_ofTag]
  simp

@[simp] theorem Turns.base_bridge (h : L.Turns v g) (X : P.site.Test) :
    baseMap (h.bridge X) = 𝟙 _ := by
  simpa using congrArg baseMap (h.bridge_comm X)


instance (h : L.Turns v g) (X) : IsIso (h.bridge X) := by
  suffices Cartesian (S.incl.map (h.bridge X)) from
    (S.cartesian_of_incl this).isIso (by rw [h.base_bridge]; infer_instance)
  unfold Turns.bridge
  rw [S.incl_ofTag]
  exact (Cartesian.of_iso _).comp ((Cartesian.of_iso _).comp (Cartesian.of_iso _))

@[reassoc] theorem Turns.bridge_nat (h : L.Turns v g) {X Y} (f : X ⟶ Y) :
    (S.move g).map (L.route.map f) ≫ h.bridge Y =
      h.bridge X ≫ L.route.map (v.siteMap.map f) := by
  apply S.incl_injective
  apply (cancel_mono (L.adj (v.siteMap.obj Y))).mp
  apply (cancel_epi (S.shift g _)).mp
  rw [S.incl.map_comp,S.incl.map_comp,Category.assoc, ← S.natural_assoc,
      h.bridge_comm, Category.assoc _ (S.incl.map (L.route.map _)) _]
  change S.incl.map (L.map f) ≫ _ = _ ≫ _ ≫ S.incl.map (L.map (v.siteMap.map f)) ≫ _
  rw [L.comm, L.comm]
  exact (h.bridge_comm_assoc X _).symm

end Legend

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
