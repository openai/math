module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cover

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

universe w

variable {k : Type} [CommRing k] {D : Display k} {X : D.Test}
  (F : D.Testᵒᵖ ⥤ Type w) {ι : Type*} {U : ι → D.Test}

/-- Matching on overlaps. -/
def Matching (f : ∀ i, U i ⟶ X) (x : ∀ i, SAt F (U i)) : Prop :=
  ∀ (i j : ι) (Z : D.Test) (a : Z ⟶ U i) (b : Z ⟶ U j), a ≫ f i = b ≫ f j →
    rsec F a (x i) = rsec F b (x j)

/-- Sheaf condition for a family. -/
def Glues (f : ∀ i, U i ⟶ X) : Prop :=
  ∀ (x : ∀ i, SAt F (U i)), Matching F f x → ∃! s : SAt F X, ∀ i, rsec F (f i) s = x i

theorem matching_rsec (f : ∀ i, U i ⟶ X) (s : SAt F X) :
    Matching F f (fun i => rsec F (f i) s) := by
  intro i j Z a b h
  rw [← rsec_comp, ← rsec_comp, h]

variable {F} {f : ∀ i, U i ⟶ X} {x : ∀ i, SAt F (U i)}

theorem Matching.of_squares
    (h : ∀ i j, ∃ (P : D.Test) (p : P ⟶ U i) (q : P ⟶ U j),
      IsPullback p q (f i) (f j) ∧ rsec F p (x i) = rsec F q (x j)) :
    Matching F f x := by
  intro i j Z a b e
  obtain ⟨P, p, q, sq, h'⟩ := h i j
  obtain ⟨l, e₁, e₂⟩ := sq.exists_lift a b e
  rw [← e₁, ← e₂, rsec_comp, rsec_comp, h']

theorem Glues.ext (h : Glues F f) {s t : SAt F X}
    (e : ∀ i, rsec F (f i) s = rsec F (f i) t) : s = t :=
  (h _ (matching_rsec F f t)).unique e (fun _ => rfl)

theorem Covering.glues (hf : Covering f) (hF : Presheaf.IsSheaf D.J F) :
    Glues F f :=
  (Presieve.isSheafFor_arrows_iff F f).mp
    (((isSheaf_iff_isSheaf_of_type ..).mp hF).isSheafFor _ hf)

theorem Covering.ext (hf : Covering f) (hF : Presheaf.IsSheaf D.J F) {s t : SAt F X}
    (e : ∀ i, rsec F (f i) s = rsec F (f i) t) : s = t :=
  (hf.glues hF).ext e

theorem Locally.eq (hF : Presheaf.IsSheaf D.J F) {s t : SAt F X}
    (h : Locally X (fun _ g => rsec F g s = rsec F g t)) : s = t :=
  (((isSheaf_iff_isSheaf_of_type ..).mp hF) _ h).isSeparatedFor.ext
    (fun _ _ hg => holds hg)

theorem isSheaf_iff_basic [IsSite D] :
    Presheaf.IsSheaf D.J F ↔ ∀ ⦃X : D.Test⦄ (c : BasicCover X), Glues F c.f := by
  refine ⟨fun h _ c => c.covering.glues h, fun h => ?_⟩
  rw [isSheaf_iff_isSheaf_of_type, Display.J, Precoverage.isSheaf_toGrothendieck_iff]
  rintro X Y g _ ⟨c, rfl⟩
  change Presieve.IsSheafFor F ((Sieve.ofArrows c.Y c.f).pullback g).arrows
  rw [← Sieve.ofArrows_eq_pullback_of_isPullback _ (c.square g)]
  exact (Presieve.isSheafFor_iff_generate _).mp
    ((Presieve.isSheafFor_arrows_iff _ _).mpr (h (c.pull g)))

theorem exists_at_empty (hF : Presheaf.IsSheaf D.J F) (X : D.Test) [Subsingleton X.base.unop] :
    Nonempty (SAt F X) := by
  obtain ⟨s, _⟩ := (BasicCover.empty X).covering.glues hF (fun (i : Empty) => i.elim)
    (fun (i : Empty) => i.elim)
  exact ⟨s⟩

theorem subsingleton_at_empty (hF : Presheaf.IsSheaf D.J F)
    (X : D.Test) [Subsingleton X.base.unop] : Subsingleton (SAt F X) :=
  ⟨fun _ _ => Locally.eq hF .of_empty⟩

/-- Glue locally specified sections (without needing to choose a covering family). -/
theorem existsUnique_glue (hF : Presheaf.IsSheaf D.J F)
    (P : ∀ ⦃Y⦄, (Y ⟶ X) → SAt F Y → Prop)
    (hex : Locally X (fun _ g => ∃ t, P g t))
    (pull : ∀ ⦃Y⦄ (g : Y ⟶ X) (t : SAt F Y), P g t →
      ∀ ⦃Z⦄ (a : Z ⟶ Y), P (a ≫ g) (rsec F a t))
    (unique : ∀ ⦃Y⦄ (g : Y ⟶ X) (s t : SAt F Y), P g s → P g t → s = t) :
    ∃! s : SAt F X, ∀ ⦃Y⦄ (g : Y ⟶ X) (t : SAt F Y), P g t → rsec F g s = t := by
  let ι := Σ Y, Σ g : Y ⟶ X, {t // P g t}
  let p := fun i : ι => i.2.1
  have hp : Covering p := by
    refine D.J.superset_covering ?_ hex
    intro Y g hg
    obtain ⟨t, ht⟩ := Locally.holds hg
    exact Sieve.ofArrows_mk _ p ⟨Y, g, t, ht⟩
  have hm : Matching F p (fun i => i.2.2.1) :=
    fun i j _ a b e => unique _ _ _ (pull _ _ i.2.2.2 a)
      (e.symm ▸ pull _ _ j.2.2.2 b)
  obtain ⟨s, hs, u⟩ := hp.glues hF _ hm
  exact ⟨s, fun Y g t ht => hs ⟨Y, g, t, ht⟩, fun _ h => u _ (fun i => h _ _ i.2.2.2)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
