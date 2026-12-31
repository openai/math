module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Rated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Equipped.TallyProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.PatternPanel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Loose
import OAI.NumberTheory.Langlands.FundamentalCurve.EngravesUnique
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagRatesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.OfferMove

/-! # Panel rating -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

variable {U X F m} {h : K.V n →ₗ[ℝ] Γₘ U.family.O}

omit [AddCommGroup P] [Module ℝ P] [Lattice P] in
theorem Inscribed.represents (a : Inscribed U X F m h) :
    F.Represents X m h := by
  intro v
  obtain ⟨x,hx,_,e⟩ := a v
  exact ⟨x,hx,e⟩

open Filter

omit [AddCommGroup P] [Module ℝ P] [Lattice P] in
/-- Predicate-valued fold extraction. -/
theorem Mobile.pick_hom (M : Mobile X F m (U.dec X))
    (Q : ∀ {g}, (U.dec X).Hom (U.dec X) g → Prop)
    (hq : ∀ᶠ q in F.folds (U.dec X), Q q.hom) :
    ∃ (f : X ⟶ X) (r : Shift K K b b), Q (U.family.hom f) ∧
      F.Maps F r (baseMap f).unop := by
  obtain ⟨q,f,r,h,e,_,_,_,a⟩ := M.pick hq
  refine ⟨f,r,?_,by rwa [e]⟩
  have hp : ∀ {g} (hg : (U.dec X).Hom (U.dec X) g), g = q.pull → Q hg := by
    rintro _ _ rfl; exact h
  exact hp _ e

namespace Equipped

variable [NeZero n]
variable (e : Equipped U.ord X F m (U.dec X)) (M : Mobile X F m (U.dec X))
include e M

omit [NeZero n] in
theorem pays (u : ℕ → (U.dec X).Merˣ) :
    ∃ f : X ⟶ X, (U.dec X).DOk ((U.family.hom f).dSeq (fun i => Trop.prin k (u i))) := by
  let z i := Trop.prin k (u i)
  have hp : ∃ ε : ℕ → ℝ, ∀ i, F.Cheap (U.dec X) (z i) (ε i) :=
    Classical.axiomOfChoice (fun i => Panel.cheap_prin_some e.valid.toValid (u i))
  obtain ⟨ε,hε⟩ := hp
  have hq : ∀ᶠ q in F.folds (U.dec X), (U.dec X).DOk (q.hom.dSeq z) := by
    filter_upwards [e.packed.cover hε] with q ⟨c,hc,h⟩
    refine ⟨ε,c,hc,fun i => ?_⟩
    rw [Deco.Hom.dSeq_apply, ← Trop.map_abs]
    exact h i
  obtain ⟨f,_,hf,_⟩ := M.pick_hom (fun a => (U.dec X).DOk (a.dSeq z)) hq
  exact ⟨f,hf⟩

variable [U.Good] [HaveOmega k] [Points.HeightAPI k] [Points.AccessAPI k]

/-- Weak and strong witness together; z itself represents the output if already written. -/
theorem ticket_sketch (a : Inscribed U X F m h) (patt : U.family.HasPatterns h)
    {r : Reach U.ord X (U.dec X)} {t p x z}
    (s : Sketch F m r t p x z) :
    ∃ δ, Ticket U X F ((U.family.pattern h t).app X) p δ ∧
      (F.Written (U.dec X) z → (U.dec X).dsym z = δ) := by
  let y := U.family.pattern h t
  have simple := Panel.hasSimple e.packed e.fresh e.valid
  let y₀ := (U.dec X).tsq (fun i => simple.inscribe Symbol.realize (x i))
  let Q {g} (hf : (U.dec X).Hom (U.dec X) g) : Prop :=
    hf.tmap y₀ = hf.tmap (y.app X) ∧
    (U.dec X).DOk (hf.dSeq z) ∧
    (F.Written (U.dec X) z → hf.dSeq z = z)
  have fix : ∀ᶠ q in F.folds (U.dec X), F.Written (U.dec X) z → q.hom.dSeq z = z := by
    by_cases w : F.Written (U.dec X) z
    · filter_upwards [w.eventually_fix] with q hq using fun _ => funext hq
    · exact Eventually.of_forall (fun _ hw => (w hw).elim)
  have hq : ∀ᶠ q in F.folds (U.dec X), Q q.hom :=
    (a.represents.fold_raw (Panel.rates e.packed e.fresh e.valid) simple patt x s.close).and
      (((s.moving e.fresh e.valid e.packed) : ∀ᶠ q in F.folds (U.dec X),
        (U.dec X).DOk (q.hom.dSeq z)).and fix)
  obtain ⟨f,_,⟨hy,o,hf⟩,map⟩ := M.pick_hom Q hq
  have tix := s.offer.ticket simple e.packed.pb f map o
  have he : (U.family.hom f).tmap y₀ = y.app X := hy.trans (y.natural f)
  exact ⟨_, he ▸ tix, fun w => congrArg _ (hf w).symm⟩

variable [IsOrderedAddMonoid P]

theorem ticketed (br : U.ord.Brackets) (reach : ∀ Y, Nonempty (Y ⟶ X))
    (a : Inscribed U X F m h) : Ticketed U X F m h := by
  have patt := a.represents.hasPatterns (Panel.rates e.packed e.fresh e.valid) M reach
  refine ⟨patt,?_,?_⟩
  · intro t p
    obtain ⟨x,z,s⟩ := exists_sketch br (setupReach U X) (fun v => by
      obtain ⟨_,hx,_⟩ := a v; exact ⟨_,hx⟩) e.valid e.fresh t p
    obtain ⟨_,tix,_⟩ := e.ticket_sketch M a patt s
    exact ⟨_,tix⟩
  · rintro t p _ ⟨_,_,hz,w,_,rfl⟩
    obtain ⟨_,s⟩ := hz.sketch
    obtain ⟨_,tix,he⟩ := e.ticket_sketch M a patt s
    rwa [he w]

variable [IsOrderedModule ℝ P]

theorem rated (br : U.ord.Brackets) : Rated U X F m where
  pb := e.packed.pb
  engraving := Panel.Engraves.unique (Panel.rates e.packed e.fresh e.valid) M.neBot
  well := e.talliesWell M
  ticket := e.ticketed M br
  pays := e.pays M

end Equipped
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
