module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro
public import OAI.NumberTheory.Langlands.Sq.SqProdPi
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.AFBasic

/-! # Layer testing on subquotients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube

/-- Inclusion condition tested around one layer. -/
abbrev LayerTest {C : Ac} [Abel C] {n : ℕ} (X : Vtx n → C)
    (e : ∀ s t, Edge s t → Mor (X s) (X t)) (H L : ∀ s, Sb (X s)) (k : ℕ) : Prop :=
  demand X e H L k ≤ supply X e H L k

variable {C : Ac} [Abel C] {n : ℕ}
  {X Y : Vtx n → C}
  {e : ∀ s t, Edge s t → Mor (X s) (X t)}
  {e' : ∀ s t, Edge s t → Mor (Y s) (Y t)}
  {H L : ∀ s, Sb (X s)} {H' L' : ∀ s, Sb (Y s)}

namespace LayerTest

private theorem diff_square {k : ℕ}
    (a : ∀ s : Layer n k, Sq (X s) (Y s))
    (b : ∀ t : Layer n (k+1), Sq (X t) (Y t))
    (he : ∀ s t (g : Edge s.val t.val), (a s).Square (b t) (e s t g) (e' s t g)) :
    (Sq.prodPi a).Square (Sq.prodPi b) (diff X e k) (diff Y e' k) := by
  refine Sq.prodPi_matrix _ _ fun t s => ?_
  by_cases g : Edge s.val t.val
  · rw [inc_edge g, inc_edge g]
    exact (he s t g).zsmul _
  · rw [inc_zero g, inc_zero g]
    exact Sq.square_zero ..

theorem square_on (P : Vtx n → Prop) (a : ∀ s, P s → Sq (X s) (Y s))
    (he : ∀ s t ps pt (g : Edge s t), (a s ps).Square (a t pt) (e s t g) (e' s t g))
    (hh : ∀ s ps, (a s ps).pull (H' s) = H s) (hl : ∀ s ps, (a s ps).pull (L' s) = L s)
    (k : ℕ) (p : ∀ s, k ≤ level s + 1 → level s ≤ k+1 → P s) :
    LayerTest X e H L k ↔ LayerTest Y e' H' L' k := by
  let q (i) (pi : ∀ s : Layer n i, P s) (s : Layer n i) := a s (pi s)
  let b (i pi) := Sq.prodPi (q i pi)
  let pk (s : Layer n k) := p s (by rw [s.2]; omega) (by rw [s.2]; omega)
  have h (i pi) : (b i pi).pull (layerCut Y H' i) = layerCut X H i := by
    rw [layerCut, Sq.prodPi_pull]
    exact congrArg Sb.prodPi (funext fun s => hh s (pi s))
  have l (i pi) : (b i pi).pull (layerCut Y L' i) = layerCut X L i := by
    rw [layerCut, Sq.prodPi_pull]
    exact congrArg Sb.prodPi (funext fun s => hl s (pi s))
  have d (i pi pi') : (b i pi).Square (b (i+1) pi') (diff X e i) (diff Y e' i) :=
    diff_square _ _ fun s t g => he _ _ _ _ _
  have D : (b k pk).pull (demand Y e' H' L' k) = demand X e H L k := by
    let pk' (s : Layer n (k+1)) := p s (by rw [s.2]; omega) s.2.le
    rw [demand, demand, Sq.pull_inf, (d k pk pk').pull_pull, l, ← h k pk,
      ← inf_assoc, inf_eq_left.mpr (inf_le_of_left_le (Sq.pull_le_hi ..))]
  have S : (b k pk).pull (supply Y e' H' L' k) = supply X e H L k := by
    cases k with
    | zero => exact l ..
    | succ k =>
      let pk' (s : Layer n k) := p s (by rw [s.2]) (by rw [s.2]; omega)
      rw [supply, supply, Sq.pull_sup, (d k pk' pk).pull_push, h, ← l (k+1) pk,
        ← sup_assoc, sup_eq_left.mpr (le_sup_of_le_left (Sq.lo_le_pull ..))]
  rw [LayerTest, ← D, ← S, Sq.pull_le_pull]


theorem iff_gap (k : ℕ) :
    LayerTest X e H L k ↔ IsZeroA (gap X e H L k) :=
  Fog.le_iff_defect ..

end LayerTest

namespace Fuse

variable {C D : Ac.{0}} [Abel C] [Abel D] {T : AF C D} (h : T.Exact)

@[instance_reducible]
def single : Fuse (fun _ : Unit => C) D :=
  ⟨(Ac.eval _ ()).seq T, (Ac.eval_exact _ ()).seq h⟩

theorem single_cut {x : Unit → C} (S : ∀ i, Sb (x i)) :
    (single h).cut S = T.sub (S ()) := by
  change ((Ac.eval _ ()).seq T).sub (pack S) = _
  rw [(Ac.eval_exact _ ()).seq_sub, eval_pack]

include h in
theorem af_gap_iso (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (H L : ∀ s, Sb (X s)) (k : ℕ) :
    Nonempty (IsoA (T (gap X e H L k))
      (gap (fun s => T (X s)) (fun s t g => T.map (e s t g))
        (fun s => T.sub (H s)) (fun s => T.sub (L s)) k)) := by
  simpa only [single_cut] using!
    (single h).gap_iso (fun _ => X) (fun _ => e) (fun _ => H) (fun _ => L) k

end Fuse

theorem LayerTest.af {C D : Ac.{0}} [Abel C] [Abel D] {T : AF C D} (h : T.Exact)
    (hf : T.Faithful) (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (H L : ∀ s, Sb (X s)) (k : ℕ) :
    LayerTest X e H L k ↔
      LayerTest (fun s => T (X s)) (fun s t g => T.map (e s t g))
        (fun s => T.sub (H s)) (fun s => T.sub (L s)) k := by
  rw [iff_gap, iff_gap]
  obtain ⟨u⟩ := Fuse.af_gap_iso h X e H L k
  exact ⟨fun h => (T.map_isZero h).of_iso u.symm, fun h =>
    hf (by rw [T.map_aid, T.map_zero]; exact h.of_iso u)⟩

namespace Fog

open Filter
open scoped Topology

theorem gap_test {I : Type} [Serre.Available.{0}] (f : Fog I)
    (X : ∀ i, Vtx n → f.C i) (e : ∀ i s t, Edge s t → Mor (X i s) (X i t))
    (H L : ∀ i s, Sb (X i s)) (k : ℕ) :
    LayerTest (fun s => f.fuse.obj (fun i => X i s))
        (fun s t g => f.fuse.map (fun i => e i s t g))
        (fun s => f.fuse.cut (fun i => H i s)) (fun s => f.fuse.cut (fun i => L i s)) k ↔
      Tendsto (f.cost (fun i => gap (X i) (e i) (H i) (L i) k)) f.U.f (𝓝 0) :=
  (LayerTest.iff_gap k).trans (f.isZero_of_seam ⟨(f.fuse.gap_iso X e H L k).some⟩)

end Fog

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
