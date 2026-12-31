module

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.LowShuttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Slice
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.PayProof

/-!
# Activate low switching
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply

section
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {s : Station I} {v : Viewer M} {Z : Type} {r : Recipe s.U v.lamp Z}
variable {vol : Qty → ℝ} {lo hi : Qty → Prop} {allow : Permit M}

lemma Plant.switching (p : Plant s v hi allow r vol) (bal : ∀ i, (v.lamp i).Balanced)
    {S T : Finset ℕ} (h : Tide.Switch s r hi False (Tandem s v.lamp S T)) :
    Tide.Switch s p.stretch lo True (Tandem s v.lamp S T) := by
  have g : Gentle s v :=
    ⟨fun n => n.room bal, fun n a b => (Tape.neutral_iff_meal bal a b _).mp n⟩
  intro x a b _ _ _ _ _ _ i _ ha hb w z
  refine p.shift (S:=S) (T:=T) g ?_ ha hb ?_ z
  · intro x a _ _ _ b _ _ _ j q ha hb u
    refine h q ha hb (Tide.Route.change ?_ u)
    rintro _ _ ha hb _ ⟨f, hf⟩
    exact .edge ha hb ⟨f, hf, False.elim⟩
  · refine Tide.Route.change ?_ w
    rintro _ _ ha hb _ ⟨f, hf, t⟩
    exact .edge ha hb ⟨f, t trivial, hf⟩

end

open Tide Stereo Emission Filter
open scoped Wage

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I Z : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {F : Face} {t : Twin}


omit [Serre.Available] in
public lemma ci (hx : Primed U p s F m) : U.CI := by
  obtain ⟨d, a⟩ := hx.age
  obtain ⟨b, hb⟩ := a.decks.nonempty
  exact (a.decks.valid.tempo b hb).ci

variable [GeneralizedBooleanAlgebra Z]

lemma realized {M : Machine I} {p : Lamps M} [U.CI]
    {r : Recipe U p Z} {q a} {μ : Z → ℝ} (h : Revenue (r.k q a) μ) (z) :
    Assembly z (r.k q a) μ (r.total z q a).β :=
  Recipe.total_assembly (U.ranked_climb _) h z

public lemma full {M : Machine I} {p : Lamps M} [U.CI]
    {w : Wage U p Z} {q a} {μ : Z → ℝ} (h : Revenue (w.recipe.k q a) μ) :
    w.Full q a :=
  ⟨μ, realized h⟩

variable {r : Recipe U (x.lamp m) Z} {σ τ : Strait t}

lemma floats (hx : Ready U p s t m) (k : Live (m.station U t.face) r σ.Wide) :
    Floats x t.face m σ.Wide r := by
  obtain ⟨fee, g, _⟩ := k
  have : U.CI := ci hx.xy
  refine ⟨⟨_,hx.xy.geo.worth⟩, g.sends, ?_⟩
  apply renewed
  · intro q a u d c h sw z
    have earn := g.earns h sw
    exact ⟨_, earn, realized earn z⟩
  · intro w n φ _ ticket q a u d c h sw fit
    exact ticket.2 d q 0 ⟨h, rfl⟩ c a ⟨⟨u, sw⟩, fit.1, fit.2⟩

lemma plant (hx : Ready U p s t m) (ss : σ.Sound) (k : Level σ m r) :
    Plant (m.station U t.face) (x.viewer m) σ.Wide (ray x U t.face m) r hx.xy.geo.vol := by
  obtain ⟨w, hw⟩ := ss.exists_wide
  have f := floats hx k.live
  refine ⟨hx.xy.geo.worth, f.sends, ?_,
    issues hx.xy hw.1 hw (fun h => h.add)⟩
  intro _ _ _ _ _ h sw w n φ valid g
  exact f.rule h sw valid ⟨valid, fun d => k.kept.both d _ _ _ _ g⟩

public lemma pack (hx : Ready U p s t m) (st : σ.Zone τ) (k : Level σ m r) :
    RidgeRel σ τ m r := by
  intro _ _ _ _ _ h sw _ _ _ v a high
  exact (plant hx st.lo k).rule h sw v a (st.covers _ high)

public lemma widen (hx : Ready U p s t m) (st : σ.Zone τ) (hot : Hot τ m r) (kept : Kept τ m r) :
    ∃ l, Meets (m.station U t.face) τ.Wide r l ∧
      Sends (m.station U t.face) σ.Wide l ∧
      Switching (m.station U t.face) t l σ.Wide ∧
      RidgeRel σ τ m l := by
  have p := plant hx st.hi ⟨hot.live, kept⟩
  refine ⟨p.stretch, fun h sw z => (p.stretch_high h sw z).symm,
    fun h a h' => p.stretch_sends h.1 a h'.1, p.switching hx.xy.age.choose_spec.lamp hot.wavy,
    fun h sw _ _ _ v => p.stretch_rule h.1 sw v⟩

omit [Serre.Available] in
lemma big {F : Face} {i : Col} (hi : i ∈ F) (c : ℝ) :
    ∃ w, F.Sunray w ∧ c < (w i : ℝ) := by
  obtain ⟨q,hq⟩ := exists_rat_gt (max c 0)
  let w : Qty := fun j => if j ∈ F then q else 0
  have h : max c 0 < (w i : ℝ) := by simpa [w,hi] using hq
  have qp : 0 < q := Rat.cast_pos.mp (max_lt_iff.mp hq).2
  refine ⟨w, ⟨(fun _ hj => ite_eq_right hj), fun j => ?_, ?_⟩, (max_lt_iff.mp h).1⟩
  · dsimp [w]; split <;> [exact qp.le; exact le_rfl]
  · intro e
    have := (max_lt_iff.mp h).2
    simp [e] at this

public lemma shuttle_solver : LowShuttle := by
  intro K _ I S x U p s t m J W N V π Z _ σ τ r r' hx hy st k k' sh cross
  have ne := hx.xy.age.choose_spec.nonempty
  have fl := floats hx k
  have rows := (hy.and k').mono fun j h => floats h.1 h.2
  obtain ⟨a,ha,hx⟩ := big st.hi.left τ.bound
  obtain ⟨b,hb,hy⟩ := big st.hi.right τ.bound
  have sa : t.face.supports a := ha.supports.mono Finset.subset_union_left
  have sb : t.face.supports b := hb.supports.mono Finset.subset_union_right
  let mid (q : Qty) := σ.Wide q ∧ τ.bound < (q (t.x, τ.x) : ℝ)
  have upper : SampleCross π x t.face m (Both W mid) r r' := by
    refine sample_ray π ne fl rows sh ?_ cross
    have step {q} (h : mid q) : τ.Wide (q+b) := by
      refine ⟨(h.1.add sb hb.nonneg).1,
        lt_of_lt_of_le h.2 (Rat.cast_le.mpr (le_add_of_nonneg_right (hb.nonneg _))),
        lt_of_lt_of_le hy (Rat.cast_le.mpr (le_add_of_nonneg_left (h.1.1.nonneg _)))⟩
    rintro q qs ⟨h, hs⟩
    exact ⟨b,.inr hb,sb,h.1,st.covers _ (step h),
      hs.mono (fun _ h => ⟨h.1.1,h.1,st.covers _ (step h)⟩),
      step h, hs.mono (fun _ h => step h)⟩
  change SampleCross π x t.face m (Tide.Both W σ.Wide) r r'
  refine sample_ray π ne fl rows sh ?_ upper
  have step {q} (h : σ.Wide q) : mid (q+a) :=
    ⟨h.add sa ha.nonneg,
      lt_of_lt_of_le hx (Rat.cast_le.mpr (le_add_of_nonneg_left (h.1.nonneg _)))⟩
  rintro q qs ⟨h, hs⟩
  exact ⟨a,.inl ha,sa,h,(step h).1,
    hs.mono (fun _ h => ⟨h.1,h,(step h).1⟩),
    step h,hs.mono (fun _ h => step h)⟩

lemma shuttles_side {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    {π : (W.bind V).Reindex U} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}
    (hx : Primed U p s F m)
    (hy : ∀ᶠ j in W.f, Primed (V j) (rowButtons π p j) s F (rowRecords π m j))
    (sub : F ⊆ t.face)
    (k : r.Lasts (m.station U t.face) (x.viewer m) σ.Wide (bareSky x U F m))
    (k' : ∀ᶠ j in W.f,
      let x' := rowYears π x j
      let m' := rowRecords π m j
      (r' j).Lasts (m'.station (V j) t.face) (x'.viewer m') σ.Wide (bareSky x' (V j) F m')) :
    Shuttles π x t.face m r r' σ.Wide F.Sunray := by
  intro w h A sp
  obtain ⟨φ,v,e,f,vs⟩ := row_scout (G:=t.face) π hx hy sp h
  refine ⟨_,φ,⟨expand v.2.1 sub, fun d => k d _ _ _ _ v⟩, e.before, f, ?_⟩
  filter_upwards [k', vs] with j k v
  exact ⟨expand v.2.1 sub, fun d => k d _ _ _ _ v⟩

public lemma low_sample : LowSample := by
  intro K _ I S x U p s t m J W N V π Z _ σ τ r r' hx hy st k k' cross
  refine shuttle_solver hx hy st k.live (k'.mono fun _ h => h.live) ?_ cross
  rintro w (p|p)
  · exact shuttles_side hx.l (hy.mono fun _ h => h.l) Finset.subset_union_left
      k.kept.left (k'.mono fun _ h => h.kept.left) w p
  · exact shuttles_side hx.r (hy.mono fun _ h => h.r) Finset.subset_union_right
      k.kept.right (k'.mono fun _ h => h.kept.right) w p

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
