module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Sparse
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Label
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Words

/-!
## Direct sums in a sharp token
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def Apart (s : Finset Plane) (L : Layout Plane X) (x : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j k l, L.rel a k l → x i k ≠ 0 → x j l ≠ 0 → i = j

variable {x : I → X → K}

lemma Apart.sub (hx : Apart s LX x) (p : I → Prop) : Apart s LX (fun i : Subtype p => x i) :=
  fun a ha _ _ _ _ r h g => Subtype.ext (hx a ha _ _ _ _ r h g)

lemma Apart.word (hx : Apart s LX x) (n : ℕ) :
    Apart s (LX.pow n) (LocalPrice.word x) := by
  intro a ha f g k l r hk hl
  rw [LocalPrice.word,tpi_apply,Ne,Finset.prod_eq_zero_iff] at hk hl
  exact funext fun j => hx a ha _ _ _ _ (r j)
    (fun h => hk ⟨j,Finset.mem_univ _,h⟩) (fun h => hl ⟨j,Finset.mem_univ _,h⟩)

variable [Fintype I]

variable [Finite X] [Nonempty X]

lemma project (hs : s.Nonempty) (hx : Apart s LX x) (p : I → Prop) [DecidablePred p] :
    P.ρ LX (∑ i : Subtype p, x i) ≤ P.ρ LX (∑ i, x i) := by
  obtain ⟨a,ha⟩ := hs
  let m k := LX.coord a k
  let hit d := ∃ i k, x i k ≠ 0 ∧ p i ∧ m k = d
  let f (k : X) : K := if hit (m k) then 1 else 0
  have hf : LX.At a f := by
    intro k l e
    unfold f
    rw [show m k = m l from LX.at_coord a _ _ e]
  have b k : ‖σ (f k)‖ ≤ 1 := by unfold f; split <;> simp
  have er i k : f k * x i k = if p i then x i k else 0 := by
    by_cases z : x i k = 0
    · simp [z]
    have : hit (m k) ↔ p i := by
      refine ⟨?_, fun h => ⟨i,k,z,h,rfl⟩⟩
      rintro ⟨j,l,h,g,e⟩
      obtain rfl := hx a ha j i l k ((LX.coord_eq_iff ..).mp e) h z
      exact g
    unfold f
    by_cases h : p i <;> simp [this,h]
  have e : (fun k => f k * (∑ i, x i) k) = ∑ i : Subtype p, x i := by
    funext k
    simp only [Finset.sum_apply,Finset.mul_sum,er]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [← e]
  simpa using P.mask hf.pure zero_le_one b (∑ i, x i)

lemma equivalent_blocks [Nonempty I]
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) (z : X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, x i j = z (e j)) :
    P.ρ LX (∑ i, x i) = P.ρ LX z * P.label s I := by
  choose e le he using h
  rw [label, ← P.mul]
  let J := {u : I × X // x u.1 u.2 ≠ 0}
  obtain ⟨a,ha⟩ := hs
  refine P.sparse (fun u : J => u.val.2) (fun u => (e u.val.1 u.val.2, fun _ => u.val.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,k⟩,hi⟩ ⟨⟨j,l⟩,hj⟩ b
    rw [Layout.rel_prod]
    change LX.rel b k l ↔ LX.rel b (e i k) (e j l) ∧ ∀ c : s, b = c → i = j
    by_cases hb : b ∈ s
    · constructor
      · intro r
        obtain rfl := hx b hb i j _ _ r hi hj
        exact ⟨le i b r, by simp⟩
      · rintro ⟨r,g⟩
        obtain rfl := g ⟨b,hb⟩ rfl
        exact ((le i).rel_iff (e i).injective ..).mp r
    · have g : ∀ k l, LX.rel b k l := LX.rel_of_notMem (fun h => hb (hL h))
      exact iff_of_true (g ..) ⟨g .., by rintro c rfl; exact (hb c.prop).elim⟩
  · rintro ⟨⟨i,k⟩,hi⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simpa [shared] using he i k
    · intro j _ hj
      by_contra h
      exact hj (hx a ha _ _ _ _ (LX.refl a k) h hi)
    · simp
  · intro j hn
    rw [Finset.sum_apply] at hn
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨⟨⟨i,j⟩,hi⟩,rfl⟩
  · rintro ⟨j,f⟩ hn
    change z j * shared s I K f ≠ 0 at hn
    obtain ⟨hz,hf⟩ := mul_ne_zero_iff.mp hn
    have hc : ∀ b c, f b = f c := by_contra fun h => hf (ite_eq_right h)
    let i := f ⟨a,ha⟩
    obtain ⟨k,rfl⟩ := (e i).surjective j
    exact ⟨⟨⟨i,k⟩, show x i k ≠ 0 by rwa [he]⟩,Prod.ext rfl (funext fun _ => hc ..)⟩

/-- Direct sum rule on K -/
lemma direct (hv : v.Tight) (hr : P.TriangleBound) (hp : P.Sharp)
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) :
    P.ρ LX (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, P.ρ LX (x i) ^ (width s + t/2)⁻¹ := by
  have key (n) (f : Fin n → I) :
      P.ρ (LX.pow n) (row x (wordType f)) = P.charge LX x (width s + t/2) f := by
    let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
    rw [charge, ← P.label_eq hv hs hp]
    exact P.equivalent_blocks hs
      ((hx.word n).sub _) ((LX.supp_pow n).trans hL) _
      (fun g => word_equiv _ _ g.property.symm)
  have hw := PeriodRelations.TensorCost.width_nonneg s
  have hu := add_pos_of_nonneg_of_pos hw (half_pos P.tpos)
  have ht := add_pos_of_nonneg_of_pos hw P.tpos
  refine le_antisymm (P.high LX x hu ht (fun n => hr ht le_rfl ((LX.supp_pow n).trans hL))
    (fun n f => (key n f).le)) (P.low LX x hu fun n f => ?_)
  rw [← key, ← P.pow, show tpow (∑ i, x i) n = ∑ g, word x g by
    ext; simp [word,Fintype.prod_sum]]
  exact P.project hs (hx.word n) _

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
