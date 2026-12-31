module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Quiet
public import OAI.NumberTheory.Langlands.CohomDance

/-!
# Twisted real lift criterion

End of P3 §21 (aside in conclusion of proof).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper CompactlySupported

variable {k : Type} [Field k] [Points k] {G : Ground}
  {H : Harmonic G.K} {A : Album k G H}
  {P : Permission G.Z} {Γ : Type} [Group Γ]
  (r : A.Dance P Γ)
  {V : Type} [AddCommGroup V] [Module ℝ V] (a : Γ →* Module.End ℝ V)
  {L : (P : Permission G.Z) → Sys ℝ (A.D P).Test} (c : A.Chord L)

/-- Equivariant coefficients Hom(V,-) (tensor dual of V in finite dimension,
with right action l ↦ l ∘ a g on that dual). -/
abbrev homV : Sys ℝ r.site.Test where
  obj X := V →ₗ[ℝ] (r.sys c).obj X
  res u := LinearMap.lcomp ℝ _ (a (r.deck.tag u)) |>.comp
    (LinearMap.compRight _ ((r.sys c).res u))
  res_id _ := by ext; simp [r.hop_id, c.up]
  res_comp u v x := by ext; simp [r.hop_comp, c.comp]

def evalV (v : V) : ((r.homV a c).pull r.incl.functor).Hom (L P) :=
  .mk (fun _ => LinearMap.applyₗ v) (fun u x => by
    change _ = (r.sys c).res (r.incl.map u) (x (a (r.deck.tag (r.deck.incl.map u)) v))
    erw [r.deck.tag_incl, map_one, r.res_incl]; rfl)

variable {M N : (P : Permission G.Z) → Sys ℝ (A.D P).Test}

def cueOf (d : A.Chord M) (b : A.Chord N)
    (e : Extn (A.D P).J (L P) (M P) (N P))
    (hi : ∀ {X Y : (A.D P).Test} (j : A.Hop X Y) (x),
      d.map j (e.i.app Y x) = e.i.app X (c.map j x))
    (hp : ∀ {X Y : (A.D P).Test} (j : A.Hop X Y) (x),
      b.map j (e.p.app Y x) = e.p.app X (d.map j x))
    (hs : ∀ X, Function.Surjective (e.p.app X)) :
    Extn r.site.J (r.homV a c) (r.homV a d) (r.homV a b) where
  i := .mk (fun X => LinearMap.compRight ℝ (e.i.app (r.up X)))
    (fun u x => LinearMap.ext fun _ => hi (r.hop u) _)
  p := .mk (fun X => LinearMap.compRight ℝ (e.p.app (r.up X)))
    (fun u x => LinearMap.ext fun _ => hp (r.hop u) _)
  inj _ _ _ h := LinearMap.ext fun v => e.inj _ (DFunLike.congr_fun h v)
  zero _ _ := LinearMap.ext fun _ => e.zero _ _
  exact X x hx := by
    obtain ⟨f,hf⟩ := (e.i.app (r.up X)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (e.inj _))
    refine ⟨f.comp x, LinearMap.ext fun v => ?_⟩
    obtain ⟨y,hy⟩ := e.exact _ _ (DFunLike.congr_fun hx v)
    change e.i.app _ (f (x v)) = _
    rw [← hy, ← LinearMap.comp_apply (f := f), hf]; rfl
  surj x := .all fun {Y} _ =>
    Module.projective_lifting_property (e.p.app (r.up Y)) _ (hs (r.up Y))

variable {d : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}
  (p : A.Powers d)

lemma raw_surj (p : A.Powers d) (X : (A.D P).Test) :
    Function.Surjective ((A.raw P).p X) := by
  obtain ⟨f⟩ := (p.sound P).chart.reaches X
  obtain ⟨g,hg⟩ := (p.sound P).split
  exact fun x => ⟨(A.bare P).mid.app X ((A.trial P).M.res f (g x)),
    ((A.bare P).proj _ _).trans (((A.trial P).natural f (g x)).trans (DFunLike.congr_fun hg x))⟩

variable [G.DivPull]

def title (A : Album k G H) :
    A.Chord (fun P => fixed ℝ _ (Tens P.n H × P.Dvs G.Pt)) where
  map j := ULift.moduleEquiv.symm.toLinearMap ∘ₗ relabel G H j.f ∘ₗ
    ULift.moduleEquiv.toLinearMap
  up _ _ := ULift.ext _ _ (relabel_id _)
  comp _ _ _ := ULift.ext _ _ (relabel_comp ..)

variable [HaveOmega k]

/-- Lift extension with coefficients on quotient site. -/
def cue (p : A.Powers d) :
    Extn r.site.J (r.homV a A.ker) (r.homV a A.loud) (r.homV a (title A)) :=
  r.cueOf a _ _ _ (A.raw_good P).extn loud_i (fun _ _ => rfl)
    (fun X y => let ⟨_,e⟩ := raw_surj p X y.down; ⟨_, congrArg ULift.up e⟩)

variable (x : V →ₗ[ℝ] Tens P.n H × P.Dvs G.Pt)
  (hx : ∀ g v, relabel G H (r.φ g) (x (a g v)) = x v)

omit [HaveOmega k] in
def offer (hx : ∀ g v, relabel G H (r.φ g) (x (a g v)) = x v) :
    (scalars _ _).Hom (r.homV a (title A)) :=
  .mk (fun _ => ULift.moduleEquiv.toLinearMap.smulRight
      (ULift.moduleEquiv.symm.toLinearMap.comp x))
    (fun u t => LinearMap.ext fun v => ULift.ext _ _ (by
      let g := r.deck.tag u
      change relabel G H (r.φ g) (t.down • x (a g v)) = t.down • x v
      rw [map_smul,hx]))

lemma cue_eval (v) :
    ExtOne.post (r.evalV a A.ker v) (ExtOne.restrict r.incl.lifts
      ((r.cue a p).boundary (r.offer a x hx))) = (A.raw_good P).boundary (x v) := by
  rw [Extn.restrict_boundary]
  exact Extn.natural _ (A.raw_good P).extn
    (r.evalV a A.ker v) (r.evalV a A.loud v) (r.evalV a (title A) v)
    (fun _ _ => rfl) (fun _ _ => rfl) _

set_option backward.isDefEq.respectTransparency.types false in
/-- Twisted real criterion for invariant inputs. -/
theorem cue_criterion :
    (r.cue a p).boundary (r.offer a x hx) = 0 ↔
      ∀ v, wtT H.quat (x v).1 = wtP H d P (x v).2 := by
  constructor
  · intro e v
    apply ((p.sound P).zero_iff ..).mp
    change (A.ready P).boundary (x v) = 0
    rw [← A.raw_boundary, ← r.cue_eval a p x hx, e, map_zero, map_zero]
    rfl
  · intro e
    let z := x.codRestrict (A.leaf P).domain fun v => ((p.sound P).domain ..).mpr (e v)
    let y (X) := ((A.bare P).mid.app X).comp ((A.ready P).solve.y X)
    let l : (scalars _ _).Hom (r.homV a A.loud) :=
      .mk (fun X => ULift.moduleEquiv.toLinearMap.smulRight ((y (r.up X)).comp z))
        (fun {X Y} u t => LinearMap.ext fun v => by
          let g := r.deck.tag u
          change A.loud.map (r.hop u) (t.down • y _ (z (a g v))) = t.down • y _ (z v)
          rw [map_smul]
          suffices A.loud.map (r.hop u) (y _ (z (a g v))) = y _ (z v) by rw [this]
          exact congrArg ((A.bare P).mid.app (r.up X)) ((mid_solve (r.hop u) (z (a g v))).trans
            (congrArg _ ((show _ = z v from Subtype.ext (hx g v))))))
    exact (r.cue a p).boundary_zero _ l fun X t =>
      LinearMap.ext fun v => ULift.ext _ _ (by
        change (A.raw P).p (r.up X) (t.down • y _ (z v)) = t.down • x v
        rw [map_smul]
        exact congrArg _ (((A.bare P).proj _ _).trans ((A.ready P).solve.over (r.up X) (z v))))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance
