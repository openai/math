module

public import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Torsor

/-!
# Constructing a torsor on local points

Over a locally Noetherian base, describe the would-be torsor on **local**
points; if sections exist over an open cover (functorially on local points)
there is a model, an actual `Torsor`.

* `LocalTorsor.representable` constructs space + action.

As usual, we test against *all* maps, not just local ring homs.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {X Y : SFT S}

/-- Torsor axioms on local points, except existence of sections.
We don't need functoriality laws like identity; automatic once we have a model. -/
structure LocalTorsor (G : AGp S) (X : SFT S) extends X.LocalFamily where
  act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : pt s → G.pt s → pt s
  map_act {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (y : pt s) (g : G.pt s) (φ : R →+* R') :
    map φ (act y g) = act (map φ y) (G.map φ rfl g)
  act_zero {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : pt s) : act y 0 = y
  act_act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
    (y : pt s) (g g' : G.pt s) :
    act (act y g) g' = act y (g+g')
  proj_act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : pt s) (g : G.pt s) :
    proj (act y g) = proj y
  inj {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : pt s) :
    Function.Injective (act y)
  transitive {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
    {y y' : pt s} (e : proj y = proj y') : ∃ g : G.pt s, act y g = y'

namespace LocalTorsor

variable (F : LocalTorsor G X)

/-- A section after pullback. -/
structure Section (f : Y ⟶ X) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : Y.pt s → F.pt s
  val_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (y : Y.pt s) (φ : R →+* R') :
    val (y.map φ) = F.map φ (val y)
  proj_val {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : Y.pt s) :
    F.proj (val y) = f.pt y

def HasSections [IsLocallyNoetherian S] : Prop :=
  ∀ x : X.X, ∃ U, x ∈ U ∧ Nonempty (F.Section (X.openImm U))

/-- A torsor representing the functor. -/
structure Model where
  T : G.Torsor X
  coord {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : T.E.pt s ≃ F.pt s
  coord_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} (y : T.E.pt s) (φ : R →+* R') :
    coord (y.map φ) = F.map φ (coord y)
  proj_coord {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : T.E.pt s) :
    F.proj (coord y) = T.p.pt y
  coord_act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
    (y : T.E.pt s) (g : G.pt s) :
    coord (T.act y g) = F.act (coord y) g

variable [IsLocallyNoetherian S]

lemma chart {U : X.X.Opens} (a : F.Section (X.openImm U)) :
    Nonempty (F.toLocalFamily.Chart U) := by
  let Y := X.openSub U
  let fst := Y.fst G.alg
  let snd := Y.snd G.alg
  refine ⟨⟨Y.prod G.alg, fun y => F.act (a.val (fst.pt y)) (G.run snd y), ?_, ?_, ?_⟩⟩
  · intros; simp [a.val_map, F.map_act]
  · intro R _ _ s y z e
    have h₁ : fst.pt y = fst.pt z :=
      (X.openImm U).injective_pt (by simpa [F.proj_act, a.proj_val] using congrArg F.proj e)
    have h₂ : snd.pt y = snd.pt z :=
      (G.rawEquiv _).symm.injective (F.inj (a.val (fst.pt z)) (by simpa only [h₁] using! e))
    rw [← SFT.pairPt_fst_snd y, h₁, h₂, SFT.pairPt_fst_snd]
  · intro R _ _ s x
    rw [← SFT.mem_range_openImm]
    constructor
    · rintro ⟨y, rfl⟩
      simp [F.proj_act, a.proj_val]
    · rintro ⟨y, hy⟩
      obtain ⟨g, hg⟩ := F.transitive ((a.proj_val y).trans hy)
      exact ⟨SFT.pairPt y (G.rawEquiv _ g), by simpa [fst, snd, run] using! hg⟩

lemma covered (h : F.HasSections) : F.toLocalFamily.Covered := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := h x
  exact ⟨U, hx, F.chart a⟩

lemma proj_surjective (h : F.HasSections) {R : Type} [CommRing R] [IsLocalRing R]
    {s : S.pt R} : Function.Surjective (F.proj : F.pt s → _) := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := h x.val.support
  obtain ⟨y, rfl⟩ := (SFT.mem_range_openImm U x).mpr hx
  exact ⟨_, a.proj_val y⟩

omit [IsLocallyNoetherian S] in
private lemma ext_local {R : Type} [CommRing R] {s : S.pt R} {x y : X.pt s}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (φ : R →+* T),
      x.map φ = y.map φ) : x = y :=
  Subtype.ext (Scheme.pt.ext_local fun φ => congrArg Subtype.val (h φ))

set_option backward.isDefEq.respectTransparency false in
lemma representable (h : F.HasSections) : Nonempty F.Model := by
  obtain ⟨M⟩ := F.toLocalFamily.representable (F.covered h)
  obtain ⟨p, hp⟩ := SFT.exists_hom_of_localPt
    (fun y => F.proj (M.coord y)) (by intros; simp [M.coord_map, F.proj_map])
  let f := M.Y.fst G.alg
  let g := M.Y.snd G.alg
  obtain ⟨a, ha⟩ := SFT.exists_hom_of_localPt
    (fun z => M.coord.symm (F.act (M.coord (f.pt z)) (G.run g z))) (by
      intros; apply M.coord.injective
      simp [M.coord_map, F.map_act])
  let α {R : Type} [CommRing R] {s : S.pt R} (y : M.Y.pt s) (b : G.pt s) :=
    a.pt (SFT.pairPt y (G.rawEquiv _ b))
  have nat {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}
      (y : M.Y.pt s) (b : G.pt s) (φ : R →+* R') :
      (α y b).map φ = α (y.map φ) (G.map φ rfl b) := by
    dsimp only [α]; rw [← SFT.Hom.pt_map, SFT.map_pairPt, map_rawEquiv]
  have act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : M.Y.pt s) (b : G.pt s) :
      M.coord (α y b) = F.act (M.coord y) b := by simp [α, ha, f, g, run]
  have pb : IsPullback f a p p := by
    refine .of_sftLocalPt (SFT.Hom.ext_local_pt _ _ ?_) ?_ ?_
    · intros; simp [hp, ha, F.proj_act]
    · intro R _ _ s z z' e e'
      have g_eq : g.pt z = g.pt z' :=
        (G.rawEquiv _).symm.injective (F.inj (M.coord (f.pt z')) (by
          simpa only [ha, e, EmbeddingLike.apply_eq_iff_eq] using! e'))
      rw [← SFT.pairPt_fst_snd z, e, g_eq, SFT.pairPt_fst_snd]
    · intro R _ _ s y y' e
      rw [hp, hp] at e
      obtain ⟨b, hb⟩ := F.transitive e
      exact ⟨_, SFT.fst_pairPt .., M.coord.injective ((act y b).trans hb)⟩
  have pb' := SFT.isPullback_hom pb
  refine ⟨⟨⟨M.Y, p, α, nat, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    M.coord, M.coord_map, fun _ => (hp _).symm, act⟩⟩
  · intros; apply ext_local; intros
    apply M.coord.injective; simp [nat, act, F.act_zero]
  · intros; apply ext_local; intros
    apply M.coord.injective; simp [nat, act, F.act_act]
  · intros; dsimp only [α]; rw [← SFT.pt_comp, ← pb.w, SFT.pt_comp, SFT.fst_pairPt]
  · intro R _ s y b c e
    have hz : SFT.pairPt y (G.rawEquiv _ b) = SFT.pairPt y (G.rawEquiv _ c) := by
      apply Subtype.ext
      refine pb'.pt_ext ?_ (congrArg Subtype.val e)
      exact congrArg Subtype.val (show f.pt _ = f.pt _ by simp [f])
    exact (G.rawEquiv _).injective (by simpa [g] using congrArg g.pt hz)
  · intro R _ s y y' e
    let z : (M.Y.prod G.alg).pt s :=
      ⟨pb'.ptLift y.val y'.val (congrArg Subtype.val e),
        by rw [← f.pt_over, IsPullback.ptLift_fst, y.property]⟩
    have hf : f.pt z = y := Subtype.ext (by simp [z, SFT.pt_val])
    refine ⟨(G.rawEquiv _).symm (g.pt z), ?_⟩
    dsimp only [α]; rw [Equiv.apply_symm_apply]
    have eq : SFT.pairPt y (g.pt z) = z := by rw [← hf, SFT.pairPt_fst_snd]
    rw [eq]
    exact Subtype.ext (by simp [z, SFT.pt_val])
  · intro R _ _ s x
    obtain ⟨z, hz⟩ := F.proj_surjective h x
    exact ⟨M.coord.symm z, by simp [hp, hz]⟩

end LocalTorsor

end OAI.NumberTheory.Transcendence.AGp
