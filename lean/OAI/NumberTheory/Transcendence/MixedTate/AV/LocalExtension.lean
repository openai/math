module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LocalTorsor
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exact
import OAI.NumberTheory.Transcendence.Geo.Spread.AGp

/-!
# Constructing algebraic groups using local-ring points

A local-point group whose sets of points are already represented
as a scheme of separated finite type underlies an actual `AGp`.
For a local-point short exact sequence with kernel and quotient
already `AGp`'s, it suffices for representability to exhibit sections
over an open cover. See `LocalGp.representable` and
`LocalExtension.representable`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}}

/-- A prospective additive commutative group on local points.
No need to check functoriality; this is automatic if representable. -/
structure LocalGp (S : Scheme.{0}) where
  pt {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : Type
  [grp {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : AddCommGroup (pt s)]
  map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (φ : R →+* R') : pt s →+ pt (s.map φ)

namespace LocalGp

attribute [instance] grp

/-- Model. -/
structure Model (F : LocalGp S) where
  group : AGp S
  coord {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : group.pt s ≃+ F.pt s
  coord_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (x : group.pt s) (φ : R →+* R') :
    coord (group.map φ rfl x) = F.map φ (coord x)

open SFT

variable [IsLocallyNoetherian S]

lemma representable (F : LocalGp S) (Y : SFT S)
    (coord : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}, Y.pt s ≃ F.pt s)
    (coord_map : ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} (y : Y.pt s) (φ : R →+* R'),
      coord (y.map φ) = F.map φ (coord y)) :
    Nonempty F.Model := by
  obtain ⟨e, he⟩ := exists_hom_of_localPt (D := base S)
    (fun _ => coord.symm 0) (by intros; apply coord.injective; simp [coord_map])
  obtain ⟨n, hn⟩ := exists_hom_of_localPt
    (fun y => coord.symm (-coord y)) (by intros; apply coord.injective; simp [coord_map])
  obtain ⟨a, ha⟩ := exists_hom_of_localPt
    (fun z => coord.symm (coord ((Y.fst Y).pt z) + coord ((Y.snd Y).pt z)))
    (by intros; apply coord.injective; simp [coord_map])
  have law : Laws e a n := by
    constructor <;> apply SFT.Hom.ext_local_pt <;> intros <;>
      apply coord.injective <;> simp [he, hn, ha, add_assoc]
    exact add_comm ..
  let E := law.obj
  let eq {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : E.pt s ≃+ F.pt s :=
    ⟨(E.rawEquiv _).trans coord, fun x y => by
      have eq (z w : Y.pt s) : coord (a.pt (SFT.pairPt z w)) = coord z + coord w := by
        simp [ha]
      exact eq (E.rawEquiv _ x) (E.rawEquiv _ y)⟩
  exact ⟨⟨E, eq, fun x φ => coord_map (E.rawEquiv _ x) φ⟩⟩

namespace Model

variable {F : LocalGp S} (M : F.Model) {G : AGp S}

lemma exists_to
    (v : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R), G.pt s →+ F.pt s)
    (h : ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} (φ : R →+* R') (x : G.pt s),
      v _ (G.map φ rfl x) = F.map φ (v _ x)) :
    ∃ f : G ⟶ M.group, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
      (x : G.pt s), M.coord (f.pt s x) = v s x := by
  obtain ⟨f, hf⟩ := exists_hom_of_local (fun s x => M.coord.symm (v s x))
    (by intros; apply M.coord.injective; simp [coord_map, h]) (by intros; simp)
  exact ⟨f, fun _ => by rw [hf, AddEquiv.apply_symm_apply]⟩

lemma exists_from
    (v : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R), F.pt s →+ G.pt s)
    (h : ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} (φ : R →+* R') (x : F.pt s),
      v _ (F.map φ x) = G.map φ rfl (v _ x)) :
    ∃ f : M.group ⟶ G, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
      (x : M.group.pt s), f.pt s x = v s (M.coord x) := by
  obtain ⟨f, hf⟩ := exists_hom_of_local (fun s x => v s (M.coord x))
    (by intros; simp [coord_map, h]) (by intros; simp)
  exact ⟨f, fun _ => hf _ _⟩

end Model
end LocalGp

/-- A prospective extension by `G`. -/
structure LocalExtension (G X : AGp S) extends LocalGp S where
  ι {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : G.pt s →+ pt s
  π {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : pt s →+ X.pt s
  ι_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (φ : R →+* R') (x : G.pt s) :
    ι _ (G.map φ rfl x) = map φ (ι s x)
  π_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (φ : R →+* R') (y : pt s) :
    π _ (map φ y) = X.map φ rfl (π s y)
  inj {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) :
    Function.Injective (ι s)
  exact {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) :
    Function.Exact (ι s) (π s)

namespace LocalExtension

variable {G X : AGp S} (F : LocalExtension G X)

lemma zero {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x : G.pt s) :
    F.π s (F.ι s x) = 0 := (F.exact s _).mpr ⟨_, rfl⟩

@[implicit_reducible]
def localTorsor : LocalTorsor G X.alg where
  pt := F.pt
  map φ := F.map φ
  proj y := X.rawEquiv _ (F.π _ y)
  proj_map _ _ := by simp [F.π_map, map_rawEquiv]
  act y x := y + F.ι _ x
  map_act _ _ _ := by simp [F.ι_map]
  act_zero _ := by simp
  act_act _ _ _ := by simp [add_assoc]
  proj_act _ _ := by simp [F.zero]
  inj _ _ _ e := F.inj _ (add_left_cancel e)
  transitive := by
    intro R _ _ s y y' e
    obtain ⟨x, hx⟩ := (F.exact s (y'-y)).mp (by
      rw [map_sub, (X.rawEquiv _).injective e, sub_self])
    exact ⟨x, by rw [hx, add_sub_cancel]⟩

/-- A model. -/
structure Model extends F.toLocalGp.Model where
  i : G ⟶ group
  p : group ⟶ X
  coord_i {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : G.pt s) :
    coord (i.pt s x) = F.ι s x
  p_pt {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : group.pt s) :
    p.pt s y = F.π s (coord y)
  seq : Extension i p

variable [IsLocallyNoetherian S]

abbrev HasSections := F.localTorsor.HasSections

lemma surj (h : F.HasSections) {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) :
    Function.Surjective (F.π s) := by
  intro x
  obtain ⟨y, hy⟩ := F.localTorsor.proj_surjective h (X.rawEquiv _ x)
  exact ⟨y, (X.rawEquiv _).injective hy⟩

lemma representable (h : F.HasSections) : Nonempty F.Model := by
  obtain ⟨Y⟩ := F.localTorsor.toLocalFamily.representable (F.localTorsor.covered h)
  obtain ⟨M⟩ := F.toLocalGp.representable Y.Y Y.coord Y.coord_map
  obtain ⟨i, hi⟩ := M.exists_to F.ι F.ι_map
  obtain ⟨p, hp⟩ := M.exists_from F.π F.π_map
  refine ⟨⟨M, i, p, hi, hp, .of_local ?_ ?_ ?_⟩⟩
  · intro R _ _ s x x' e
    exact F.inj s (by rw [← hi, e, hi])
  · intro R _ _ s y
    rw [hp, F.exact]
    simp only [Set.mem_range, ← hi, AddEquiv.apply_eq_iff_eq]
  · intro R _ _ s x
    obtain ⟨y, hy⟩ := F.surj h s x
    exact ⟨M.coord.symm y, by simp [hp, hy]⟩

end LocalExtension

end OAI.NumberTheory.Transcendence.AGp
