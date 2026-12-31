module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Subtitles
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.UFrame.Reindex.RankedSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.ULPlan.Flatten
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Screening after splitting rows

Agreement for kernels on the voted Meal implies agreement in the
double category, with cells named consistently through morphisms.
Uses raw representatives of the total constructions, via heterogeneous equality,
so that one doesn't have to assume every row admissible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}]

section Raw

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  (P : ULPlan U C) {X Y : ∀ i, C i}

private theorem total_rep (ok : P.ok X) (i : I) :
    (P.totalObj X).rep i = X i := by
  rw [P.totalObj_eq X ok]
  rfl

private theorem copyRawMap
    (A B X Y : P.cat)
    (ax : A = X) (by' : B = Y) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    ∃ g, P.map A B g = (IsoA.ofEq ax).hom ≫ₐ P.map X Y f ≫ₐ (IsoA.ofEq by').inv ∧
      ∀ i, g i ≍ f i := by
  subst X Y
  refine ⟨f, ?_, fun _ => .refl _⟩
  change _ = aid A ≫ₐ _ ≫ₐ aid B
  simp

private theorem copyRawSub
    (A X : P.cat)
    (ax : A = X) (s : ∀ i, Sb (X.rep i)) :
    ∃ t, P.sub A t = (IsoA.ofEq ax).hom.pull (P.sub X s) ∧
      ∀ i, t i ≍ s i := by
  subst X
  refine ⟨s, ?_, fun _ => .refl _⟩
  change _ = (aid A).pull _
  simp

private theorem raw_map (f : ∀ i, Mor (X i) (Y i)) :
    ∃ g, P.map (P.totalObj X) (P.totalObj Y) g = P.totalMap X Y f ∧
      (P.ok X → P.ok Y → ∀ i, g i ≍ f i) := by
  unfold ULPlan.totalMap
  split
  · rename_i h
    obtain ⟨g, r, k⟩ := copyRawMap P _ _ _ _
      (P.totalObj_eq X h.1) (P.totalObj_eq Y h.2) f
    exact ⟨g, r, fun _ _ => k⟩
  · rename_i h
    exact ⟨fun _ => 0, P.map_zero .., fun hx hy => (h ⟨hx, hy⟩).elim⟩

private theorem raw_sub (T : Stereo.Table I) (s : T.Domain) :
    ∃ t, T.plan.sub T.total t = T.vote s ∧
      (T.Ok → ∀ i, t i ≍ s i) := by
  by_cases h : T.Ok
  · rw [T.vote_eq h]
    obtain ⟨t, r, k⟩ := copyRawSub T.plan _ _ (T.plan.totalObj_eq T.X h) s
    exact ⟨t, r, fun _ => k⟩
  · obtain ⟨t, r⟩ := T.plan.sub_surjective _ (T.vote s)
    exact ⟨t, r, fun k => (h k).elim⟩

end Raw

omit [Serre.Available] in
private lemma choose_labels {I J : Type} (f : J → I) (P : I → Type) [∀ i, Nonempty (P i)]
    (h : Function.Injective f) (s : ∀ j, P (f j)) :
    ∃ t : ∀ i, P i, ∀ j, t (f j) = s j := by
  have one i : ∃ k : P i, ∀ j, f j = i → k ≍ s j := by
    by_cases l : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := l
      exact ⟨s j, fun _ e => (h e) ▸ HEq.refl _⟩
    · exact ⟨Classical.ofNonempty, fun j e => (l ⟨j,e⟩).elim⟩
  choose t w using one
  exact ⟨t, fun j => eq_of_heq (w _ j rfl)⟩

lemma reindex_saturated {I J : Type} {U : UFrame I} {V : UFrame J}
    (r : V.Reindex U) (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    (h : Function.Injective r) : (r.ranked C).SaturatedEmbedding := by
  refine ⟨(r.ranked_scales C).exact, (r.ranked_scales C).faithful_one, ?_⟩
  intro X T
  obtain ⟨t, rfl⟩ := (V.ranked _).sub_surjective (r.ranked C X) T
  obtain ⟨s, hs⟩ := choose_labels r (fun i => Sb (X.rep i)) h t
  refine ⟨(U.ranked C).sub X s, ?_⟩
  rw [r.ranked_sub]
  exact congrArg ((V.ranked _).sub _) (funext hs)

omit [Serre.Available] in
private theorem pullback_complete
    {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
    [LengthComplete D] {F : AF C D} (h : F.Scales 1)
    (surj : ∀ X, Function.Surjective (F.sub (X := X))) :
    LengthComplete C := by
  refine ⟨?_⟩
  intro X s cauchy
  obtain ⟨T, hT⟩ := LengthComplete.complete (F X) (fun n => F.sub (s n)) (by
    simpa only [h.sbDist_eq] using cauchy)
  obtain ⟨S, rfl⟩ := surj X T
  exact ⟨S, by simpa only [h.sbDist_eq] using hT⟩

lemma glyph_iff_of_glyph
    {I : Type} {U : UFrame I} {C : Ac.{0}} {D : I → Ac.{0}}
    [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)]
    {p : Screen U C D} {X : C} {x : ∀ i, D i} {a : Title p X x}
    {S : Sb X} {s t : ∀ i, Sb (x i)} (h : a.Glyph S s) :
    a.Glyph S t ↔ Tendsto (fun i => dist (s i) (t i)) U.f (𝓝 0) := by
  unfold Title.Glyph at *
  rw [h, ← dist_eq_zero]
  simp only [Sb.dist_eq]
  have ht := (U.ranked_transfers D).sbDist a.aggregate s t
  constructor
  · intro e
    rwa [← e]
  · exact tendsto_nhds_unique ht

open Cuisine.Tide

variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type}
  {V : ∀ j, UFrame (N j)}
  (π : (W.bind V).Reindex U) (H : I → Heart)

local notation "C" => (fun i => Heart.C (H i))
local notation "D" => (fun j k => Heart.C (H (slice π j k)))

abbrev rowHeart (j : J) : Heart := Heart.step (V j) (fun k => H (slice π j k))

def theater : Screen W (Heart.step U H).C (fun j => (rowHeart π H j).C) :=
  ⟨π.rankedSplit C, π.rankedSplit_scales C⟩

theorem theater_saturated (h : Function.Injective π) :
    (theater π H).af.SaturatedEmbedding :=
  ((reindex_saturated π C h).of_iso (π.splitGlue C).symm).of_seq
    (W.rankedFlat_isEquiv V D).faithful

local notation "P" => Heart.plan U H
local notation "Q" => (fun j => UFrame.ranked (V j) (D j))
local notation "R" => Heart.plan W (rowHeart π H)

theorem theater_complete [U.CI] : LengthComplete (R).cat := by
  have : (W.bind V).CI := π.ci
  refine pullback_complete (W.rankedFlat_scales V D) ?_
  exact ULPlan.flatten_sub_surjective _ _ _ _

variable {X Y : ∀ i, (H i).C}

theorem sync (ok : (mesa U H X).Ok) :
    ∀ᶠ j in W.f, ∀ᶠ k in (V j).f, (mesa U H X).total.rep (slice π j k) =
      (island H π X j).total.rep k := by
  filter_upwards [island_ok π ok] with j h
  exact .of_forall fun k =>
    (total_rep P ok _).trans (total_rep (Q j) h _).symm

def card (ok : (mesa U H X).Ok) :
    Title (theater π H) (mesa U H X).total (fun j => (island H π X j).total) where
  ok := by
    have ht := island_len (π := π) ok
    exact ⟨_, ht.eventually (ge_mem_nhds (lt_add_one _))⟩
  iso := π.splitEq C _ _ (sync π H ok)

theorem card_map (f : ∀ i, Mor (X i) (Y i))
    (ok : (mesa U H X).Ok) (oy : (mesa U H Y).Ok) :
    (card π H ok).Line (card π H oy) ((P).totalMap X Y f)
      (fun j => (Q j).totalMap (island H π X j).X (island H π Y j).X
        (fun k => f (slice π j k))) := by
  obtain ⟨g, eg, cg⟩ := raw_map P f
  choose t et ct using fun j => raw_map (Q j)
    (X := (island H π X j).X) (Y := (island H π Y j).X) (fun k => f (slice π j k))
  rw [← eg, ← funext et, Title.Line, AF.atMor_eq_iff]
  refine π.splitEq_natural C _ _ (card π H ok).aggregate (card π H oy).aggregate
    (sync π H ok) (sync π H oy) g t ?_
  filter_upwards [island_ok π ok, island_ok π oy] with j hx hy
  exact .of_forall fun k => (cg ok oy _).trans (ct j hx hy k).symm

theorem card_vote (p : (mesa U H X).Domain) (ok : (mesa U H X).Ok) :
    (card π H ok).Glyph ((mesa U H X).vote p)
      (fun j => (island H π X j).vote (fun k => p (slice π j k))) := by
  obtain ⟨s, es, cs⟩ := raw_sub (mesa U H X) p
  choose t et ct using fun j => raw_sub (island H π X j) (fun k => p (slice π j k))
  rw [← es, ← funext et]
  refine π.splitEq_push C _ (card π H ok).aggregate (sync π H ok) s t ?_
  filter_upwards [island_ok π ok] with j hx
  exact .of_forall fun k => (cs ok _).trans (ct j hx k).symm

theorem card_glyph_iff (ok : (mesa U H X).Ok)
    (S : (mesa U H X).Result) (s : ∀ j, (island H π X j).Result) :
    (card π H ok).Glyph S s ↔ Settles H π X S s := by
  constructor
  · obtain ⟨p, rfl⟩ := (mesa U H X).surjective ok S
    intro hp
    exact ⟨p, rfl, (glyph_iff_of_glyph (card_vote π H p ok)).mp hp⟩
  · rintro ⟨p, rfl, hp⟩
    exact (glyph_iff_of_glyph (card_vote π H p ok)).mpr hp

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
