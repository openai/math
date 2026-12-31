module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule
import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field

/-! Neutrality gives a marked point: run all rank-one steps on the
zeroth coordinate. -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space Step
noncomputable section
open scoped Classical

variable {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}

private def test (e i : E) : ℤ := if i = e then -1 else 0

private lemma chargeSub (w : List (Step n E)) (a b : E → ℤ) :
    chargeSum w a - chargeSum w b = chargeSum w (a-b) := by
  induction w with
  | nil => simp [chargeSum]
  | cons s w ih =>
    rw [show s :: w = [s] ++ w from rfl,chargeSum_append,chargeSum_append,
      chargeSum_append, ← ih]
    simp [chargeSum]
    ring

private lemma rectify (hw : Neutral σ w) :
    ∃ d : E → ℤ, ∀ e, d e - d (σ.symm e) = chargeSum w (test e) := by
  let R (i : E) : Set E :=
    { j | ∃ d : E → ℤ, ∀ e, d e - d (σ.symm e) = test e i - test e j }
  have h (i : E) : (R i).Nonempty := ⟨i,0,fun _ => by simp⟩
  have Eσ (i : E) : R (σ i) = R i := by
    have t (e : E) : test (σ.symm e) i = test e (σ i) := by
      simp [test,Equiv.eq_symm_apply]
    ext j
    exact ⟨fun ⟨d,a⟩ => ⟨fun e => d e + test e i, fun e => by
      simp only [t]; specialize a e; omega⟩,
      fun ⟨d,a⟩ => ⟨fun e => d e - test e i, fun e => by
        simp only [t]; specialize a e; omega⟩⟩
  choose c a using fun i => (h i).choose_spec
  refine ⟨fun e => chargeSum w (fun i => c i e), fun e => ?_⟩
  let b i := test e (h i).choose
  have : chargeSum w b = 0 := hw b (fun i => by unfold b; simp [Eσ])
  rw [chargeSub,show (fun i => c i e) - (fun i => c i (σ.symm e)) = test e - b from funext (fun i => a i e),
    ← chargeSub,this,sub_zero]

private def dep (n : ℕ) (d : E → ℤ) : E → Fin n → ℤ :=
  fun e i => if i.val = 0 then d e else 0

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]

variable (n) in
private def line (d : E → ℤ) : Lats p n E k :=
  Fix.split (dep n d) (fun _ => Lat.std ..)

private lemma edge (d : E → ℤ) (s : Step n E) (r : s.rank = 1) :
    Lats.Edge s (line n p k d)
      (line n p k (fun e => d e + chargeSum [s] (test e))) := by
  let z : Fin n := ⟨0,s.rank_pos.trans_le s.rank_le⟩
  let I : s.Idx := ⟨{z}, by simp [r]⟩
  have h : dep n (fun e => d e + chargeSum [s] (test e)) = dep n d + s.delta I.1 := by
    funext e i
    have hz : i.val = 0 ↔ i = z := by rw [Fin.ext_iff]
    by_cases hi : i = z <;> by_cases he : s.factor = e <;> cases hd : s.down <;>
      simp only [dep,hz,chargeSum,test,charge,delta,Pi.add_apply,I] <;>
      simp [hd, r, he, hi]
  rw [line,line,h]
  exact Fix.split_edge ..

private lemma stride (hw : ∀ s ∈ w, s.rank = 1) (d : E → ℤ) :
    ∃ c : Chain p w k, c.src = line n p k d ∧
      c.tgt = line n p k (fun e => d e + chargeSum w (test e)) := by
  induction w generalizing d with
  | nil =>
    rw [show (fun e => d e + chargeSum ([] : List (Step n E)) (test e)) = d by
      simp [chargeSum]]
    exact ⟨Path.nil _ (line n p k d),rfl,rfl⟩
  | cons s w ih =>
    let f e := d e + chargeSum [s] (test e)
    let b : Chain p [s] k := Path.single s _ _ (edge p k d s (hw s (by simp)))
    obtain ⟨c,left,right⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) f
    have bc : b.tgt = c.src := left.symm
    rw [show s :: w = [s] ++ w from rfl]
    refine ⟨b.append c bc,rfl,?_⟩
    have h : (b.append c bc).tgt = c.tgt := by simp
    rw [h,right]; simp [f,chargeSum, add_assoc]

variable [Finite E]

private lemma exists_marked (hw : ∀ s ∈ w, s.rank = 1) (neu : Neutral σ w) :
    Nonempty (marked p k σ w (baseAlg k)) := by
  obtain ⟨d,h⟩ := rectify neu
  obtain ⟨c,cs,ct⟩ := stride p k hw (d ∘ σ.symm)
  rw [show (fun e => (d ∘ σ.symm) e + chargeSum w (test e)) = d from funext (fun e => by
      change d (σ.symm e) + _ = _
      rw [← h]; omega)] at ct
  change Chain p w (baseAlg k) at c
  refine ⟨⟨c.pt,show IsMarked _ _ from ⟨?_,?_⟩⟩⟩
  · funext e
    change (c.src e).pt = (lat.frob p k n 1).app (c.tgt (σ.symm e)).pt
    rw [lat.frob_pt]
    congr 1
    rw [cs,ct]
    simp [line, Fix.split, Fix.twistLines, Lat.map_diag,dep]
  · exact Commens.pi (fun e => by
      change Commens (c.tgt e).pt (lat.std ..)
      rw [← Lat.pt_std]
      exact (Lat.commens (K := k) _ _).map (Lat.shrinkHom_pt))

open Filter

public lemma origin (hw : ∀ s ∈ w, s.rank = 1) (neu : Neutral σ w) :
    ∀ᶠ l : ℕ in atTop, ∃ (a t : ℕ) (x : pt k ⟶ marked p k σ w),
      MarkRange w a t l ∧ marked.MapsBounded x a := by
  obtain ⟨x⟩ := exists_marked p k hw neu
  obtain ⟨a,h⟩ := marked.piece_covers x
  let t := MarkRange.threshold w a
  filter_upwards [eventually_ge_atTop (MarkRange.level a t)] with l hl
  refine ⟨a,t,(ptIso k).hom ≫ ofPoint x,
    MarkRange.level_iff.mpr ⟨le_rfl,Nat.cast_le.mpr hl⟩, ?_⟩
  exact fun _ _ => (marked.piece p k σ w a).map (fromBase _) h

end
end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
