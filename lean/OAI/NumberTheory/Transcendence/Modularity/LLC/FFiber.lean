module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FFrames
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FAwayK
import OAI.NumberTheory.Transcendence.Modularity.LLC.FNoncommute

/-! # Passing fiber transitivity from finite to infinite level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


namespace Frames

open Nat (Primes)
open Filter Topology

variable {q : Primes} {d : ℕ} (F : Frames q d)

lemma surjective_of_forget [∀ m, Finite (F.X m)]
    (surj : ∀ {m n} (p : m ≤ n), Function.Surjective (F.forget p)) (m) :
    Function.Surjective (fun x : F.Pt => x m) := by
  intro x
  choose y hy using (fun n : DLvl q d => surj (show m ≤ m ⊔ n from le_sup_left) x)
  let U := Ultrafilter.of (atTop : Filter (DLvl q d))
  have ge (i) : ∀ᶠ n in U, i ≤ m ⊔ n :=
    ((eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)).mono
      (fun _ h => h.trans le_sup_right)
  have ex (i) : ∃ z : F.X i, ∀ᶠ n in U, ∃ p, F.forget p (y n) = z := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact (ge i).mono fun _ p => ⟨_,p,rfl⟩
  choose z hz using ex
  refine ⟨⟨z,fun {i j} p => ?_⟩,?_⟩
  · obtain ⟨n,⟨_,e⟩,_,e'⟩ := ((hz i).and (hz j)).exists
    rw [← e', F.forget_forget, e]
  · obtain ⟨n,_,e⟩ := (hz m).exists
    exact e.symm.trans (hy n)

lemma Pt.locally_shift (x : F.Pt) (g : Away q) (m : DLvl q d) :
    ∀ᶠ h in 𝓝 g, x.shift h m = x.shift g m := by
  have t : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := g⁻¹)).mul (tendsto_id (x := 𝓝 g))
  filter_upwards [t m.awayK_co.nhds] with h hh
  simpa only [← Pt.shift_mul, mul_inv_cancel_left] using
    (x.shift g).shift_K (g := g⁻¹*h) (m := m) hh

lemma good_of_finite [∀ m, Finite (F.X m)]
    (surj : ∀ {m n} (p : m ≤ n), Function.Surjective (F.forget p))
    (fiber : ∀ {m n} (p : m ≤ n) {a b : F.X n}, F.forget p a = F.forget p b →
      ∃ k ∈ m.awayK, ∃ r : Reach n n k, F.move r a = b) :
    F.Good where
  surj := F.surjective_of_forget surj
  fiber {m} x y e := by
    have ex (n : DLvl q d) : ∃ k ∈ m.awayK, x.shift k n = y n := by
      obtain ⟨k,hk,r,mv⟩ := fiber (show m ≤ m ⊔ n from le_sup_left)
        (((x.compat _).trans e).trans (y.compat _).symm)
      have : n ≤ m ⊔ n := le_sup_right
      exact ⟨k,hk,by rw [← (x.shift k).compat this, ← x.move r, mv, y.compat]⟩
    choose k hk eq using ex
    let U := Ultrafilter.of (atTop : Filter (DLvl q d))
    obtain ⟨a,ha,t⟩ := m.awayK_co.isCompact.ultrafilter_le_nhds
      (U.map k) (le_principal_iff.mpr (show ∀ᶠ n in U, k n ∈ m.awayK from .of_forall hk))
    change Tendsto k ↑U (𝓝 a) at t
    refine ⟨a,ha,?_⟩
    ext i
    obtain ⟨n,h,l⟩ := ((t.eventually (Pt.locally_shift F x a i)).and
      ((eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _))).exists
    rw [← h, ← (x.shift _).compat l, eq, y.compat]

variable {F}

lemma Good.compact_cover [∀ m, Finite (F.X m)] (G : F.Good) (x : F.Pt) :
    ∃ C : Set (Away q), IsCompact C ∧ ∀ g, ∃ γ : x.stab, ∃ c ∈ C, g = γ.1*c := by
  let m : DLvl q d := default
  let I := Set.range fun g => x.shift g m
  choose h hh using (fun i : I => i.2)
  refine ⟨⋃ i, (h i * ·) '' m.awayK, isCompact_iUnion
    (fun _ => m.awayK_co.isCompact.image (continuous_const.mul continuous_id')),fun g => ?_⟩
  let i : I := ⟨_,g,rfl⟩
  obtain ⟨γ,k,hk,e⟩ := G.ambiguity (g := g) (hh i).symm
  exact ⟨γ,h i*k,Set.mem_iUnion.mpr ⟨i,k,hk,rfl⟩,e.trans (mul_assoc ..)⟩

lemma Good.noncomm [∀ m, Finite (F.X m)] (G : F.Good)
    (x : F.Pt) {p : Primes} (h : p ≠ q) :
    ∃ a b : x.stab, a.val.val p * b.val.val p ≠ b.val.val p * a.val.val p := by
  obtain ⟨C,hC,cov⟩ := G.compact_cover x
  let e := (R.eval GLq.K p).comp (Away q).subtype
  have co : Continuous e := (R.continuous_eval GLq.K p).comp continuous_subtype_val
  let S := Set.range fun a : x.stab => e a.val
  have big (z : GLq p) : ∃ w ∈ S, ∃ b ∈ e '' C, z = w*b := by
    let g : Away q := ⟨R.single GLq.K p z,(R.mem_away ..).mpr (by
      simpa using R.single_ne GLq.K h.symm z)⟩
    obtain ⟨γ,c,hc,eq⟩ := cov g
    refine ⟨_,⟨γ,rfl⟩,_,⟨c,hc,rfl⟩,?_⟩
    rw [← map_mul, ← eq]
    simp [e,g]
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,n⟩ := exists_noncommute S _ (hC.image co) big
  exact ⟨a,b, by simpa [e] using n⟩

end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
