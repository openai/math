module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cover

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k] {D : Display k} {X Y : D.Test}

/-- Proof that a sieve contains a finite tree of basic covers. -/
inductive Built : {X : D.Test} → Sieve X → Prop where
| leaf {X : D.Test} {S : Sieve X} (h : S (𝟙 X)) : Built S
| node {X : D.Test} {S : Sieve X} (c : BasicCover X)
    (h : ∀ i, Built (S.pullback (c.f i))) : Built S

namespace Built
variable {S R : Sieve X}

theorem mem (h : Built S) : S ∈ D.J X := by
  induction h with
  | leaf h => exact (Covering.id _).sieve (fun _ => h)
  | node c _ ih => exact c.covering.trans ih

theorem bind (h : Built S) (h' : ∀ ⦃Y⦄ (f : Y ⟶ X), S f → Built (R.pullback f)) :
    Built R := by
  induction h with
  | leaf h => simpa using h' _ h
  | node c _ ih =>
    apply node c
    intro i
    apply ih
    intro Z f hf
    rw [← Sieve.pullback_comp]
    exact h' _ hf

variable [IsSite D]

theorem pull (h : Built S) (g : Y ⟶ X) : Built (S.pullback g) := by
  induction h generalizing Y with
  | @leaf X S h =>
    exact .leaf (by simpa using S.downward_closed h g)
  | node c _ ih =>
    apply node (c.pull g)
    intro i
    rw [← Sieve.pullback_comp, (c.square g i).w, Sieve.pullback_comp]
    exact ih i _

theorem of_mem (h : S ∈ D.J X) : Built S := by
  induction h with
  | of _ _ h =>
    obtain ⟨c, rfl⟩ := h
    refine .node c (fun i => .leaf ?_)
    rw [Sieve.pullback_apply, Category.id_comp]
    exact Sieve.ofArrows_mk _ _ _
  | top => exact .leaf trivial
  | pullback _ _ _ _ _ ih => exact ih.pull _
  | transitive _ _ _ _ _ ih ih' => exact ih.bind (fun _ _ h => ih' h)

end Built

variable [IsSite D]

theorem exists_vcover {S : Sieve X} (h : S ∈ D.J X) :
    ∃ c : VCover X, ∀ i, S (c.f i) := by
  replace h := Built.of_mem h
  induction h with
  | leaf h => exact ⟨.id _, fun _ => h⟩
  | node c _ ih =>
    choose d hd using ih
    exact ⟨c.vcover.bind d, fun t => hd t.1 t.2⟩

namespace Locally
variable {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

theorem vcover (h : Locally X P) : ∃ c : VCover X, ∀ i, P (c.f i) := by
  obtain ⟨c, hc⟩ := exists_vcover h
  exact ⟨c, fun i => holds (hc i)⟩

theorem vcover_strong (h : Locally X P) :
    ∃ c : VCover X, ∀ i ⦃Z⦄ (g : Z ⟶ c.Y i), P (g ≫ c.f i) :=
  exists_vcover h

/-- To conclude `Q (𝟙 X)` from the fact that `P` holds locally, suffice
(1) `P` implies `Q` along vertical flat arrows;
(2) along these arrows, `Q` descends along basic covers. -/
theorem induction (h : Locally X P) (Q : ∀ ⦃Y⦄, (Y ⟶ X) → Prop)
    (leaf : ∀ ⦃Y⦄ (f : Y ⟶ X), VFlat f → P f → Q f)
    (node : ∀ ⦃Y⦄ (f : Y ⟶ X), VFlat f → ∀ c : BasicCover Y,
      (∀ i, Q (c.f i ≫ f)) → Q f) : Q (𝟙 X) := by
  suffices ∀ {Y : D.Test} (S : Sieve Y), Built S → ∀ (f : Y ⟶ X), VFlat f →
      (∀ ⦃Z⦄ (g : Z ⟶ Y), S g → P (g ≫ f)) → Q f by
    exact this _ (.of_mem h) _ (.id _) (fun _ g hg => by simpa using holds hg)
  intro Y S hS
  induction hS with
  | leaf hS =>
    intro f hf H
    exact leaf f hf (by simpa using H _ hS)
  | node c _ ih =>
    intro f hf H
    exact node f hf c fun i =>
      ih i _ ((c.vflat i).comp hf) (fun _ g hg => by rw [← Category.assoc]; exact H _ hg)

theorem descend (h : Locally X P)
    (node : ∀ ⦃Y⦄ (f : Y ⟶ X), VFlat f → ∀ c : BasicCover Y,
      (∀ i, P (c.f i ≫ f)) → P f) : P (𝟙 X) :=
  h.induction P (fun _ _ _ => id) node

end Locally
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
