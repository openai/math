module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Bits
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Penthouse

/-!
# Uniform invariant bits for dark inspectors
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open AG AG.Space

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
  [ClearSky R] [LocalMarkerAPI R.p R.k R.n R.E]

lemma dark (hO : O.Valid) (p : Reading D O) :
    ∃ (κ : Type) (_ : Finite κ) (f : κ → D.Stone → Bool),
      (∀ k, Continuous (f k) ∧ ∀ (j : R.JAllᵐᵒᵖ) d, f k (j • d) = f k d) ∧
      (∀ (u : Inspector S (baseAlg R.k)), Dark u →
        ∀ d e, (∀ k, f k d = f k e) → p.pick u d = p.pick u e) := by
  obtain ⟨A, _, x, hx⟩ := pack R.p S.affine_top
  obtain ⟨B, _, φ, -, hs, v, hv⟩ := S.inspect x
  obtain ⟨ι, _, f, hf, test⟩ := through hO p v
  obtain ⟨κ, _, w, hw, sep⟩ := bits hf R.JAllᵐᵒᵖ
  refine ⟨κ, inferInstance, w, hw, ?_⟩
  intro u hu
  obtain ⟨t, ht⟩ := hx u.x
  obtain ⟨K, _, _, _, g, e⟩ := extend R.p hs t
  let q := fromBase (CommAlgCat.of R.k K)
  have fog : Fog (u.map q).x := by
    intro C _ s i h
    exact ClearSky.fog hu (q ≫ s) i (by rw [Space.map_comp]; exact h)
  have same : u.map q = v.map g := fog.uniq (by
    rw [Inspector.map_x, Inspector.map_x, hv, ← Space.map_comp, e, Space.map_comp, ht])
  refine fun _ _ h => sep _ ?_ (test g same.symm) h
  intro j d
  have : u = j.unop • u := hu.uniq rfl
  exact (p.shift u d j.unop).symm.trans (congrArg (fun z => p.pick z d) this.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
