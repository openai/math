module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# Finite limits of commutative algebraic groups

Pullbacks are created on schemes, computed pointwise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K P : AGp S}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}

/-- Fiber product of point groups. -/
def pbPts (f : G ⟶ K) (g : H ⟶ K) (s : S.pt R) :
    AddSubgroup (G.pt s × H.pt s) where
  carrier := {x | f.pt s x.1 = g.pt s x.2}
  zero_mem' := by simp
  add_mem' := by simp; intros; simp_all
  neg_mem' := by simp

variable {f : G ⟶ K} {g : H ⟶ K} {a : P ⟶ G} {b : P ⟶ H}

/-- The underlying pullback of schemes has these points. -/
lemma square_pts {X : SFT S} {p : X ⟶ G.alg} {q : X ⟶ H.alg}
    (h : IsPullback p q f.alg g.alg) (s : S.pt R) :
    ∃ e : X.pt s ≃ pbPts f g s, ∀ x, (e x).val = (G.run p x, H.run q x) := by
  have h' := SFT.isPullback_hom h
  let c (x : X.pt s) : pbPts f g s :=
    ⟨(G.run p x, H.run q x), show f.pt _ _ = g.pt _ _ from by
      rw [← run_comp_alg, h.w, run_comp_alg]⟩
  refine ⟨Equiv.ofBijective c ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y e
    exact Subtype.ext <| h'.pt_ext (congrArg (fun z => z.val.1.val) e)
      (congrArg (fun z => z.val.2.val) e)
  · rintro ⟨⟨x,y⟩, e : f.pt _ _ = g.pt _ _⟩
    have e' : f.alg.hom.pt x.val = g.alg.hom.pt y.val := by rw [alg_val, alg_val, e]
    exact ⟨⟨h'.ptLift x.val y.val e', by rw [← p.over, Scheme.pt.pt_comp, h'.ptLift_fst, x.property]⟩,
      Subtype.ext <| Prod.ext (pt.ext (h'.ptLift_fst _ _ e')) (pt.ext (h'.ptLift_snd _ _ e'))⟩

/-- Pointwise pullback square. -/
structure PtPullback (a : P ⟶ G) (b : P ⟶ H) (f : G ⟶ K) (g : H ⟶ K) : Prop where
  comm : a ≫ f = b ≫ g
  ext {R : Type} [CommRing R] {s : S.pt R} {z z' : P.pt s} :
    a.pt s z = a.pt s z' → b.pt s z = b.pt s z' → z = z'
  surj {R : Type} [CommRing R] {s : S.pt R} (x : G.pt s) (y : H.pt s) :
    f.pt s x = g.pt s y → ∃ z, a.pt s z = x ∧ b.pt s z = y

lemma ptPullback_of_alg (h : IsPullback a.alg b.alg f.alg g.alg) :
    PtPullback a b f g where
  comm := alg_injective (by simp only [comp_alg, h.w])
  ext {R _ s z z'} h₁ h₂ := by
    obtain ⟨e,he⟩ := square_pts h s
    exact (P.rawEquiv s).injective (e.injective (Subtype.ext (by simp [he, h₁, h₂])))
  surj {R _ s} x y w := by
    obtain ⟨e,he⟩ := square_pts h s
    obtain ⟨z,hz⟩ := e.surjective ⟨⟨x,y⟩,w⟩
    use (P.rawEquiv s).symm z
    simpa [he] using congrArg Subtype.val hz

lemma PtPullback.isPullback (h : PtPullback a b f g) : IsPullback a b f g := by
  refine .mk' h.comm ?_ ?_
  · intro Q x y h₁ h₂
    exact Hom.ext fun _ z => h.ext (congr_pt h₁ z) (congr_pt h₂ z)
  · intro Q x y w
    choose l h₁ h₂ using fun {R : Type} [CommRing R] (s : S.pt R) (z : Q.pt s) =>
      h.surj (x.pt s z) (y.pt s z) (congr_pt w z)
    exact ⟨{ pt := fun s => .mk' (l s) (by intros; apply h.ext <;> simp [h₁, h₂])
             naturality := by intros; apply h.ext <;> simp [h₁, h₂] },
           Hom.ext h₁, Hom.ext h₂⟩

lemma isPullback_of_alg (h : IsPullback a.alg b.alg f.alg g.alg) :
    IsPullback a b f g := (ptPullback_of_alg h).isPullback

private lemma exists_square_aux {X : SFT S} {p : X ⟶ G.alg} {q : X ⟶ H.alg}
    (h : IsPullback p q f.alg g.alg) :
    ∃ (P : AGp S) (a : P ⟶ G) (b : P ⟶ H), IsPullback a.alg b.alg f.alg g.alg := by
  choose e he using fun {R : Type} [CommRing R] (s : S.pt R) => square_pts h s
  let r : Presentation X := {
    fiber := fun s => pbPts f g s
    grp := fun _ => inferInstance
    coord := e
    act := fun {R R' _ _ s s'} φ w => .mk' (fun z =>
      ⟨(G.map φ w z.val.1, H.map φ w z.val.2), by
        change f.pt _ (G.map φ w _) = g.pt _ (H.map φ w _)
        rw [f.naturality, g.naturality]; exact congrArg _ z.property⟩)
        (by intros; apply Subtype.ext; simp)
    naturality := by intros; apply Subtype.ext; simp [he, run_transferPt] }
  have hm {R : Type} [CommRing R] (s : S.pt R) (x y : r.obj.pt s) :
      act r.obj G p s (x+y) = act r.obj G p s x + act r.obj G p s y ∧
      act r.obj H q s (x+y) = act r.obj H q s x + act r.obj H q s y := by
    have w : (e s (r.obj.rawEquiv s (x + y))).val =
        (e s (r.obj.rawEquiv s x)).val + (e s (r.obj.rawEquiv s y)).val :=
      congrArg Subtype.val (map_add (r.equiv s) x y)
    have hp (z : r.obj.pt s) : (e s (r.obj.rawEquiv s z)).val.1 = act r.obj G p s z :=
      congrArg Prod.fst (he s (r.obj.rawEquiv s z))
    have hq (z : r.obj.pt s) : (e s (r.obj.rawEquiv s z)).val.2 = act r.obj H q s z :=
      congrArg Prod.snd (he s (r.obj.rawEquiv s z))
    exact ⟨(hp (x + y)).symm.trans ((congrArg Prod.fst w).trans (congrArg₂ (· + ·) (hp x) (hp y))),
      (hq (x + y)).symm.trans ((congrArg Prod.snd w).trans (congrArg₂ (· + ·) (hq x) (hq y)))⟩
  exact ⟨r.obj, ofAlg _ _ p (fun s x y => (hm s x y).1),
    ofAlg _ _ q (fun s x y => (hm s x y).2), by erw [ofAlg_alg, ofAlg_alg]; exact h⟩

private lemma exists_square (f : G ⟶ K) (g : H ⟶ K) :
    ∃ (P : AGp S) (a : P ⟶ G) (b : P ⟶ H), IsPullback a.alg b.alg f.alg g.alg :=
  exists_square_aux (IsPullback.of_hasPullback _ _)

def trivialIsTerminal (S : Scheme.{0}) : IsTerminal (trivialGp S) :=
  .ofUniqueHom (fun _ => 0) (fun _ _ => Subsingleton.elim ..)

instance : HasFiniteLimits (AGp S) := by
  have := (trivialIsTerminal S).hasTerminal
  have : ∀ {G H K : AGp S} {f : G ⟶ K} {g : H ⟶ K}, HasLimit (cospan f g) := by
    intro G H K f g
    obtain ⟨_, _, _, h⟩ := exists_square f g
    exact (isPullback_of_alg h).hasPullback
  have := hasPullbacks_of_hasLimit_cospan (AGp S)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

instance : PreservesFiniteLimits (toSFT S) := by
  have : PreservesLimitsOfShape WalkingCospan (toSFT S) := by
    apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
    intro G H K f g _
    obtain ⟨_, _, _, h⟩ := exists_square f g
    exact ⟨_, _, _, isPullback_of_alg h, h⟩
  have : PreservesLimit (Functor.empty.{0} (AGp S)) (toSFT S) :=
    preservesLimit_of_preserves_limit_cone (trivialIsTerminal S)
      ((isLimitMapConeEmptyConeEquiv _ _).symm (SFT.isTerminal S))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (toSFT S)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

lemma isPullback_alg (h : IsPullback a b f g) :
    IsPullback a.alg b.alg f.alg g.alg :=
  h.map (toSFT S)

lemma ptPullback (h : IsPullback a b f g) : PtPullback a b f g :=
  ptPullback_of_alg (isPullback_alg h)

/-- Lift a pair of points. -/
def pbPt (h : IsPullback a b f g) (x : G.pt s) (y : H.pt s)
    (w : f.pt s x = g.pt s y) : P.pt s :=
  ((ptPullback h).surj x y w).choose

@[simp] lemma fst_pbPt (h : IsPullback a b f g) (x : G.pt s) (y : H.pt s)
    (w : f.pt s x = g.pt s y) :
    a.pt s (pbPt h x y w) = x :=
  ((ptPullback h).surj x y w).choose_spec.1

@[simp] lemma snd_pbPt (h : IsPullback a b f g) (x : G.pt s) (y : H.pt s)
    (w : f.pt s x = g.pt s y) :
    b.pt s (pbPt h x y w) = y :=
  ((ptPullback h).surj x y w).choose_spec.2

def pbPtEquiv (h : IsPullback a b f g) (s : S.pt R) :
    P.pt s ≃+ pbPts f g s where
  toFun z := ⟨(a.pt s z, b.pt s z), congr_pt h.w z⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add ..) (map_add ..))
  invFun x := pbPt h _ _ x.property
  left_inv _ := (ptPullback h).ext (fst_pbPt ..) (snd_pbPt ..)
  right_inv _ := Subtype.ext (Prod.ext (fst_pbPt ..) (snd_pbPt ..))

@[simp] lemma pbPtEquiv_val (h : IsPullback a b f g) (z : P.pt s) :
    (pbPtEquiv h s z).val = (a.pt s z, b.pt s z) := rfl

instance (f : G ⟶ H) [Mono f] : Mono f.alg := (toSFT S).map_mono _

lemma mono_of_mono_alg (f : G ⟶ H) [h : Mono f.alg] : Mono f :=
  (toSFT S).mono_of_mono_map h

lemma pt_injective (f : G ⟶ H) [Mono f] (s : S.pt R) :
    Function.Injective (f.pt s) := by
  intro x y e
  apply pt.ext
  apply Scheme.pt.ext
  rw [← cancel_mono f.alg.hom]
  simpa only [← alg_val, Scheme.pt.hom_pt] using congrArg (fun z => z.val.hom) e

lemma mono_of_pt_injective (f : G ⟶ H)
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R), Function.Injective (f.pt s)) :
    Mono f :=
  ⟨fun _ _ e => Hom.ext fun s x => h s (congr_pt e x)⟩

end OAI.NumberTheory.Transcendence.AGp
