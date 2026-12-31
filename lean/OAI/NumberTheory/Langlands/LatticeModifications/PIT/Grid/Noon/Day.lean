module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Ash
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Weft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate
import OAI.NumberTheory.Langlands.PencilProbe
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Validity of atlas pencils
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Probe

variable {σ : Type} {d : σ → ℕ}

open DG _root_.CategoryTheory Limits
section

private lemma same_smul {p q : Batch M.N} {f g : MX M p q} {U}
    (h : f.Same U g) (c : ℚ) : (c • f).Same U (c • g) := by
  filter_upwards [h] with i hi
  intro j
  rw [MX.smul_val, MX.smul_val, hi]

variable [Finite σ] {A : Atlas M d} {o : Entry I D}
  {θ : σ → ℚ →+ Entry I D} {r : σ → Region M}

private abbrev On (e : Edict M D ι) (A : Atlas M d) (o : Entry I D)
    (θ : σ → ℚ →+ Entry I D) (r : σ → Region M) :=
  Lit e (cloth A o θ) Set.univ (used A (Atlas.order σ)) (zone r (Atlas.order σ))

variable (h : On e A o θ r)
include h

private lemma live : A.Live e o θ where
  ok := h.ok
  footprint x := (h.foot x).mono fun i m => m.trans (used_sub A _ i)
  go f := by
    induction f using Line.induction with
    | zero => rw [map_zero]; exact .zero (.refl _)
    | add _ _ l r => rw [map_add]; exact .add l r
    | smul c _ l => rw [map_smul]; exact .smul c l
    | edge m => rw [Atlas.arrow_edge]; exact h.go m
  id x := by
    rw [← Monom.edge_id, Atlas.arrow_edge]
    exact h.id x
  seq f g := by
    induction f using Line.induction with
    | zero => rw [zero_comp, map_zero, map_zero, MX.zero_seq]
    | add _ _ l r =>
      rw [Preadditive.add_comp, map_add, map_add, MX.add_seq]; exact l.add r
    | smul c _ l =>
      rw [Linear.smul_comp, map_smul, map_smul, MX.smul_seq]; exact same_smul l c
    | edge m =>
      induction g using Line.induction with
      | zero => rw [comp_zero, map_zero, map_zero, MX.seq_zero]
      | add _ _ l r =>
        rw [Preadditive.comp_add, map_add, map_add, MX.seq_add]; exact l.add r
      | smul c _ l =>
        rw [Linear.comp_smul, map_smul, map_smul, MX.seq_smul]; exact same_smul l c
      | edge n =>
        rw [← Monom.edge_comp, Atlas.arrow_edge, Atlas.arrow_edge, Atlas.arrow_edge]
        exact h.seq m n

private lemma uses {s : Region M} (hs : ∀ a, ∀ᶠ i in e.st.U.f, r a i ≤ s i)
    {x y} (f : bundle d x ⟶ bundle d y) :
    (A.arrow f).Uses e.st.U s := by
  induction f using Line.induction with
  | zero => rw [map_zero]; exact MX.uses_zero
  | add _ _ l r => rw [map_add]; exact l.add r
  | smul c _ l => rw [map_smul]; exact l.smul c
  | edge m => rw [Atlas.arrow_edge]; exact (h.uses m).mono (zone_sub hs _)

variable (x : σ → ℚ) (a : σ) {t : ℚ} (ht : 0 ≤ t)
open Cube

private lemma map_ks {s r} (f : s ⟶ r) :
    (koszul d x a ht ⋙ (live h).line).map f = (h.runs x a ht).cube.map f := by
  let m := Koszul.edge d x a ht (Cube.le f)
  exact congrArg (e.program.arrow ((h.runs x a ht).cube.obj s)
    ((h.runs x a ht).cube.obj r)) (A.arrow_edge m)

variable [RoofLaw]

private lemma ks : e.program.test.null (tot (koszul d x a ht ⋙ (live h).line)) := by
  rcases ht.eq_or_lt with rfl|pos
  · exact @Test.null_koszul_zero _ _ e.program.test _ _ (live h).lineAdd x a
  have eq : koszul d x a ht ⋙ (live h).line = (h.runs x a ht).cube := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro s r f
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    exact map_ks h x a ht f
  rw [eq]
  exact (h.burn x a pos trivial).null (h.runs x a ht)

private lemma ks_wl (p : e.Packet)
    (fr : ∀ᶠ i in e.st.U.f, Disjoint (p.val.box.use i) (A.whole i)) :
    e.program.test.null (tot (koszul d x a ht ⋙
      Program.acted (live h).line ((live h).compatible (p := p) fr))) := by
  let c := (live h).compatible (p := p) fr
  let F := Program.acted (live h).line c
  rcases ht.eq_or_lt with rfl|pos
  · exact @Test.null_koszul_zero _ _ e.program.test _ F (inferInstanceAs F.Additive) x a
  have fresh (s) : Fresh e.st.U p.val.box (((cloth A o θ).ks x a ht).obj s).box := by
    filter_upwards [fr, (live h).footprint (Koszul.level d x a t s)] with i di fi
    exact di.mono_right fi
  have r := runs_wl (h.runs x a ht) p.ok fresh
  have eq : koszul d x a ht ⋙ F = r.cube := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro s v f
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    change Program.whisk (c ((koszul d x a ht).obj s)) (c ((koszul d x a ht).obj v))
      ((koszul d x a ht ⋙ (live h).line).map f) = _
    rw [map_ks h]
    exact Program.whisk_arrow _ _ ((h.runs x a ht).go (Cube.le f))
  change e.program.test.null (tot (koszul d x a ht ⋙ F))
  rw [eq]
  exact ((h.burn x a pos trivial).wl (h.runs x a ht) p.ok fresh).null r

private lemma ready (b : e.Basic) : A.Ready e o θ (e.stencil o θ) where
  toLive := live h
  rank := h.one
  label y := by
    let lab : Entry I D →+ (ι → ℚ) :=
      AddMonoidHom.mk' e.head.lab (fun _ _ => b.heading.label_add ..)
    let := Fintype.ofFinite σ
    change lab (o + ∑ k, θ k (y k)) = lab o + Euler.columns (fun k => lab (θ k 1)) y
    rw [map_add, map_sum, Euler.columns_apply]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    change (lab.comp (θ k)) (y k) = y k • (lab.comp (θ k)) 1
    simpa using map_rat_smul (lab.comp (θ k)) (y k) 1
  koszul := by
    intro x a t ht
    exact ks h x a ht
  koszul_wl := by
    intro p fr x a t ht
    exact ks_wl h x a ht p fr

end

private lemma ember (e : Edict M D ι) : Ember e :=
  fun cand => ⟨cand.runs,cand.tile⟩

public theorem law [RoofLaw] : GridLaw where
  ready lic b := ready (cloth_lit lic b (ember _)) b
  uses lic b := uses (cloth_lit lic b (ember _))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
