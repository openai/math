module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sparking
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageAPI.Vchg
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Lighting the crown
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Wall Campaign

open FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
  {c : Census}

namespace Rise

lemma strings_surjective {z : g.Tags} (hc : ∀ i, (g.quake z i).Legal) (s) :
    Function.Surjective (strings (g := g) (z := z) s) := by
  intro x
  let label : (l.setting B).D := Classical.ofNonempty
  let e i := (Open.complete (hc i).orders).proj (s i)
  refine ⟨fun i => (e i).symm ⟨x i,label i⟩, funext fun i => ?_⟩
  exact congrArg Site.string ((e i).apply_symm_apply _)

def vote (g : Rise l B) (t) (u : g.Palette) : (g.shape t).Panel → ℝ :=
  -(g.shape t).signed (g.width _ (g.sumPair u))

private lemma vote_apply (t) (u : g.Palette) (i j) :
    g.vote t u ((g.panel t).symm (i,j)) =
      - S.clock.signed (g.sectionAt true i u) j +
      - S.clock.signed (g.sectionAt false i u) j := by
  have wide : g.width t (g.sumPair u) ((g.panel t).symm (i,j)) =
      u false (i,j) + u true (i,j) := by
    rw [width_apply, Equiv.apply_symm_apply]
    rfl
  cases j with
  | inl j =>
    exact (congrArg (fun x => - -x) wide).trans (by rw [add_comm, neg_add, neg_add]; rfl)
  | inr j =>
    exact (congrArg Neg.neg wide).trans (by rw [add_comm, neg_add]; rfl)

def sideWeight (g : Rise l B) (t : B → Bool) (u : g.Palette) (j : g.Panel) : ℝ :=
  if t j.1 then -u (!t j.1) j else u (!t j.1) j

lemma Guard.matchedAt [VoltageAPI]
    (G : g.Guard y Z) (v : Venue l y) (s x P a t)
    (legal : ∀ i, (v.quake (G.slot i)).Legal)
    (V : (g.scene t (G.tags v)).Strings → ℝ)
    (hv : ∀ z : g.Sites (G.tags v),
      V (strings t z) =
        ∑ j, g.sideWeight t (g.split (G.fresco s x P a)) j *
          (g.quake (G.tags v) j.1).vchg (z j.1) j.2) :
    (G.viewAt t).Matched v s x P a _ (g.vote t (g.split (G.fresco s x P a))) V := by
  induction G using Guard.casesRefl
  rename_i E h
  let g := Guard.via E h
  let G := Guard.refl E h
  let u := g.split (G.fresco s x P a)
  constructor
  · exact fun _ i j => vote_apply t u i j
  · intro _ z e he
    have eq : z = strings (g := g) (z := G.tags v) t e := funext he
    erw [eq,hv,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    change g.sideWeight t u (i,j) * (v.quake (G.slot i)).vchg (e i) j =
      - S.clock.signed (g.sectionAt (!t i) i u) j * _ * if t i then -1 else 1
    cases j with
    | inl j =>
      rw [ClockData.signed_inl, neg_neg,sideWeight]
      dsimp only
      split
      · rw [mul_neg_one, neg_mul]; rfl
      · rw [mul_one]; rfl
    | inr j => rw [(VoltageAPI.spec (legal i).orders _).aux, mul_zero, mul_zero, zero_mul]

end Rise

theorem Census.Shines.radiant [VoltageAPI]
    (h : c.Shines) (j : c.Sparking) : c.Radiant := by
  refine ⟨h,?_⟩
  intro F _ _ S p l B _ _ g D k y Z hk X hx G v s x P a fit legal
  have leg : ∀ i, (g.quake (G.tags v) i).Legal := by
    intro i
    rw [G.quake]
    exact legal i
  let u := g.split (G.fresco s x P a)
  let C := g.scene g.base (G.tags v)
  let := (l.setting B).action
  let d := (l.setting B).plaques.diagram Classical.ofNonempty
  let e := (k.dye X hx).right (u true)
  let V (b) (z : C.Strings) := X.M.read X.r D.stamp.t z b e
  have hv (b) (z : g.Sites (G.tags v)) : V b (Rise.strings _ z) = _ :=
    j.sparks hk fit leg X hx z b (u true)
  refine ⟨⟨1,g.vote g.base u,V d⟩,⟨one_pos,e,?_,?_⟩,G.matchedAt v s x P a _ legal _ (hv d)⟩
  · change X.farm.hrz (g.width _ (g.sumPair u)) + X.farm.cl e =
      X.farm.hrz (-(g.shape g.base).signed (g.vote g.base u)) + X.farm.cl e
    rw [Rise.vote, map_neg (g.shape g.base).signed, Shape.signed_signed, neg_neg]
  · intro b
    funext z
    obtain ⟨z,rfl⟩ := Rise.strings_surjective leg _ z
    exact (hv b z).trans (hv d z).symm

end OAI.NumberTheory.Langlands.LatticeModifications
