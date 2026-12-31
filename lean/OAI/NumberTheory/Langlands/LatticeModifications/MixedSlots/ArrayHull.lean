module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
import OAI.NumberTheory.Langlands.LatticeModifications.Stand.BoxShape
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.HullCross
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.HullUnit

/-!
# Array of box hulls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {f : Fleet R p}
  [Serre.Available.{0}] [VelocityKit.{0}]

open Trial Audition Capsule

lemma arrayHull (hf : f.Rigorous)
    (L : a.Lists) (n : w.B → ℕ) (r : w.B → ℝ)
    (hull : ∀ b, ∃ p, (∀ h, Set.Countable (p h)) ∧
      ∀ (x : Audition a f) (hx : x.Tuneful),
        Hull (x.block b) (block_valid hx b) a.viewport (L b) (n b) (r b) p)
    (s : Finset w.B) :
    ∃ p, (∀ h, Set.Countable (p h)) ∧
      ∀ (x : Audition a f) (hx : x.Tuneful),
        Hull (x.band s) (band_valid s hx) a.viewport (lists L s)
          (∑ b ∈ s, n b) (∏ b ∈ s, r b) p := by
  have := a.ci
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => {pick _}, fun _ => Set.countable_singleton _, fun x hx => ?_⟩
    rw [show lists L ∅ = Set.univ by ext; simp [lists], Finset.sum_empty, Finset.prod_empty]
    exact hull_pick _
      (fun _ => by rw [band_unit, Finset.prod_empty])
      (fun i _ _ => (x.vox i).weave.tuck_congr _ _ _ (by simp))
      (fun _ _ => by rw [rk_band _ hx, Finset.prod_empty])
  | @insert b s hb ih =>
    obtain ⟨p, cp, hp⟩ := hull b
    obtain ⟨q, cq, hq⟩ := ih
    refine ⟨fun h => Set.image2 (plug (a.update b)) (p h) (q h),
      fun h => (cp h).image2 (cq h) _, fun x hx => ?_⟩
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    obtain ⟨_, rect, pair⟩ := x.rectangle hf L hb
    exact Hull.cross rect (Eventually.of_forall pair) _ (hp x hx) (hq x hx)

/-- Physical box hypotheses: box licenses and block radio. -/
structure Boxing (w : Piece l) (f : Fleet R p) : Prop where
  license : ∃ T, f.BoxLaw.{0} T
  radio (b : w.B) : f.Radio.{0} ((w.key b).scope l)

omit [GenericKit] [Serre.Available] [VelocityKit] in
private lemma thick (a : Trial w) : a.viewport.Thick :=
  ⟨1, zero_lt_one, Eventually.of_forall fun _ => le_rfl⟩

/-- The block hulls come from the ordinary stand estimates. -/
lemma Boxing.blockHull (box : Boxing w f) (hf : f.Rigorous) {b : w.B} {Z}
    (N : Stand (a.r b).v Z) (good : N.Good a.U (a.r b).v0.tariff)
    (staff : N.Staffed (a.r b) (w.badges b) a.U) {z} (wing : z ∈ Crystal.wing N.cone) :
    ∃ p, (∀ h, Set.Countable (p h)) ∧
      ∀ (x : Audition a f) (hx : x.Tuneful),
        Hull (x.block b) (block_valid hx b) a.viewport
          (N.jobs (a.r b) (w.badges b) a.viewport.width z)
          (Fintype.card (((w.key b).setup S).Pegboard Z))
          ((a.r b).s0.sigma (w.badges b) * N.area / ∏ j, z j) p := by
  have := a.ci
  have h := a.valid_r b
  choose tests cnt sub broadcast using box.radio b ⊤ (thick a) h good staff wing
  refine ⟨fun h => socketsFor (tests h), fun h => sockets_countable (cnt h),
    fun x hx => ?_⟩
  have upper : ∀ v, N.Upper (a.r b) (w.badges b) a.viewport
      ((x.block b).book v a.viewport).book.surface := by
    obtain ⟨_, law⟩ := box.license
    obtain ⟨_, issues⟩ := law ((w.key b).scope l)
    choose q mem eq using fun i => hf.member (x.has i)
    have license := issues (a.r b) q a.viewport mem (thick a) ⊤
    unfold block
    rw [← funext eq]
    exact fun _ => license.upper h N good staff
  specialize upper (block_valid hx b)
  intro H
  exact ⟨_, upper.forms wing H,
    (upper.tail wing H).mono (le_of_eq (by unfold simplexVol cap; split <;> ring)),
    fun _ => broadcasts_chimes (sub H) (broadcast H _ x.has _) (upper.forms wing H)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
