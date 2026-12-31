module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths

/-! # Truncated mosaic depth

Here at a specified standard vertex; globalize using marking shifts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)

def targets : Set C.Strings := {x | ∃ l g, (x c.i).lat = (c.mint C t h l g c.i).lat}

lemma mem_targets (l) (g) : c.mint C t h l g ∈ c.targets C t h := ⟨l,g,rfl⟩

lemma mem_targets_iff [NoAux S] (x : C.Strings) :
    x ∈ c.targets C t h ↔ ∃ l g, x = c.mint C t h l g := by
  refine ⟨?_, by rintro ⟨l,g,rfl⟩; exact c.mem_targets ..⟩
  rintro ⟨l,g,e⟩
  exact ⟨l,g,c.ext (Tags.String.ext e (funext fun i => (c.bare.false i).elim))⟩

/-- Tube through the given depth, inclusive. -/
def tube (d : ℝ) : Set C.Strings :=
  {x | ∃ y ∈ c.targets C t h, C.Near (.const d) x y}

lemma tube_anti : Antitone (c.tube C t h) := by
  rintro d e de x ⟨y,hy,near⟩
  exact ⟨y,hy, near.mono (Depths.const_mono de)⟩

lemma tube_subset (d) : c.targets C t h ⊆ c.tube C t h d :=
  fun x hx => ⟨x,hx,.refl _ _⟩

/-- Depth at the standard vertex, clipped. -/
def depth (D : ℝ) (x : C.Strings) : ℝ :=
  sSup {d | d ≤ D ∧ (d ≤ 0 ∨ x ∈ c.tube C t h d)}

variable {D d r : ℝ} {x y : C.Strings}


lemma le_depth (hd : d ≤ D) (hx : d ≤ 0 ∨ x ∈ c.tube C t h d) :
    d ≤ c.depth C t h D x :=
  le_csSup ⟨D,fun _ hz => hz.1⟩ ⟨hd,hx⟩

lemma depth_le_of (hr : ∀ d ≤ D, (d ≤ 0 ∨ x ∈ c.tube C t h d) → d ≤ r) :
    c.depth C t h D x ≤ r :=
  csSup_le ⟨min D 0,min_le_left ..,.inl (min_le_right ..)⟩ fun _ hz => hr _ hz.1 hz.2

lemma depth_le : c.depth C t h D x ≤ D :=
  c.depth_le_of C t h fun _ hd _ => hd

lemma depth_nonneg (hd : 0 ≤ D) : 0 ≤ c.depth C t h D x :=
  c.le_depth C t h hd (.inl le_rfl)

lemma depth_eq (hx : x ∈ c.tube C t h D) : c.depth C t h D x = D :=
  (c.depth_le C t h).antisymm (c.le_depth C t h le_rfl (.inr hx))

lemma mem_tube_of_lt_depth (hd : 0 ≤ d) (hx : d < c.depth C t h D x) :
    x ∈ c.tube C t h d := by
  by_contra h'
  apply hx.not_ge
  apply c.depth_le_of
  rintro e _ (he | he)
  · exact he.trans hd
  · exact le_of_not_ge fun le => h' (c.tube_anti C t h le he)


lemma depth_congr (hxy : C.Near (.const D) x y) :
    c.depth C t h D x = c.depth C t h D y := by
  wlog le : c.depth C t h D y ≤ c.depth C t h D x generalizing x y
  · exact (this hxy.symm (le_of_not_ge le)).symm
  refine le.antisymm' ?_
  apply c.depth_le_of
  intro d hd hx
  apply c.le_depth C t h hd
  exact hx.imp_right fun ⟨z,hz,hxz⟩ =>
    ⟨z,hz,(hxy.symm.mono (Depths.const_mono hd)).trans hxz⟩

lemma depth_mono (hd : d ≤ D) : c.depth C t h d x ≤ c.depth C t h D x :=
  c.depth_le_of C t h fun _ le hx => c.le_depth C t h (le.trans hd) hx

lemma depth_min (hd : d ≤ D) : c.depth C t h d x = min d (c.depth C t h D x) := by
  refine le_antisymm (le_min (c.depth_le C t h) (c.depth_mono C t h hd)) ?_
  by_contra! h'
  obtain ⟨r,le,hr⟩ := exists_between h'
  rw [lt_min_iff] at hr
  apply le.not_ge
  refine c.le_depth C t h hr.1.le ?_
  exact or_iff_not_imp_left.mpr fun pos => c.mem_tube_of_lt_depth C t h (le_of_not_ge pos) hr.2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
