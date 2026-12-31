module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WardenActual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cameo

/-!
# When saturations preserve plaques, hue attainment varies locally constantly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Rain MulOpposite Filter _root_.Topology Set

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}
variable {c : Clasp S} {O : Screen D S}

namespace Clasp

lemma Cameo.steady (f : c.Cameo O) (w : Gust D c.U) (e : (O.level : ℕ∞) ≤ c.l) :
    c.Steady O e := by
  obtain ⟨α,k,lc,g⟩ := f
  let W (a : α) := haze c.U {x | k x = a}
  let matchesAt (δ δ' : D.Stone) := ∀ a ∈ range k, δ ∈ W a → δ' ∈ W a
  have trans {δ δ'} (h : matchesAt δ δ') :
      c.locus O e δ ⊆ c.locus O e δ' ∧
        ∀ B, c.stratum O e B δ ⊆ c.stratum O e B δ' := by
    have move {P y i x} (s : c.Spark O e δ P y i x) :
        ∃ x', c.Spark O e δ' P y i x' := by
      obtain ⟨j,hj,t⟩ := g _ _ _ s.rel
      have cl := lc.isClopen_fiber (k (op j • x))
      obtain ⟨x',m,hue⟩ := (w.mem_haze cl).mp (h _ (mem_range_self _)
        (w.haze_of_hue cl (s.hue.shift hj) rfl))
      refine ⟨_,s.low,s.rel,hue.shift (c.U.inv_mem hj),(t _ _ ?_).trans s.pick⟩
      rw [MulOpposite.op_inv, smul_inv_smul]
      exact m
    constructor
    · rintro _ ⟨P,y,i,x,s,rfl⟩
      exact ⟨_,_,_,_,(move s).choose_spec,rfl⟩
    · rintro B _ ⟨P,y,i,x,s,rfl,t⟩
      exact ⟨_,_,_,_,(move s).choose_spec,rfl,t⟩
  intro δ
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h,h'⟩
  have near : ∀ᶠ y in 𝓝 x, ∀ a ∈ range k, x ∈ W a ↔ y ∈ W a := by
    refine (eventually_all_finite lc.range_finite).mpr fun a _ => ?_
    have cl : IsClopen (W a) := w.clopen (lc.isClopen_fiber a)
    by_cases m : x ∈ W a
    · simpa only [m,true_iff] using cl.isOpen.eventually_mem m
    · simpa only [m,false_iff,mem_compl_iff] using cl.compl.isOpen.eventually_mem m
  apply near.mono
  intro y p
  have a := trans (fun i m => (p i m).mp)
  have b := trans (fun i m => (p i m).mpr)
  exact ⟨h.trans (a.1.antisymm b.1),fun B => (h' B).trans ((a.2 B).antisymm (b.2 B))⟩

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
