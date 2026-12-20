module
public import OAI.NumberTheory.RankCircuits.EC.Tune

/-!
# Degree growth up the fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

open Aut

variable (E : Base) {m n : ℕ} {g : G}

lemma drift_step (hg : g ∈ E.Fix n) {P} (hp : P ∈ E.level (n*m)) :
    E.auto g P - P ∈ grid m := by
  rw [← E.nsmul_level] at hp
  rw [mem_grid,smul_sub,← map_nsmul,E.fix_point hg hp,sub_self]

lemma lead_step (hg : g ∈ E.Fix n) {z} (hz : pr z ∈ E.level (n*m))
    (hp : E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ (m^2) = 1 := by
  rw [← E.nsmul_level, ← map_nsmul] at hz
  let x : E.Match g := ⟨(z,z), hp⟩
  change E.ratio x ^ _ = 1
  rw [← Model.ratio_nsmul,Model.ratio,map_nsmul,map_nsmul]
  change g (E.T.lead (m • z)) / E.T.lead (m • z) = 1
  exact (div_eq_one_iff_eq (by simp)).mpr (E.of_Fix hg (.lead _ hz))

variable [NeZero n] [NeZero m]

lemma unity_step (hg : g ∈ E.Fix n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (condN (n*m))) :
    (g ζ / ζ) ^ (m^2) = 1 := by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))), ← map_pow]
  apply E.of_Fix hg
  apply Deck.unity
  rw [← pow_mul, show m^2 * condN n = condN (n*m) by unfold condN; ring]
  exact hζ.pow_eq_one

namespace Tune

variable {E} {ι : Type} [Finite ι] (T : Tune E ι)
include T

lemma point_step {H : Subgroup G} (hle : H ≤ E.Fix n)
    (h : ∀ g ∈ H, ∀ P ∈ grid m, E.auto g P = P) :
    ∃ K : Subgroup G, K ≤ H ∧ K.index ∣ H.index * m ^ (2 * Nat.card ι) ∧
      ∀ g ∈ K, ∀ P ∈ E.level (n*m), E.auto g P = P := by
  let P i := pr (T.gens (n*m) i)
  let d (g : H) (i) : Grid m :=
    ⟨E.auto g (P i) - P i,E.drift_step (hle g.property) (T.gens_mem i)⟩
  obtain ⟨K,hK,D,F⟩ := kill (Multiplicative.ofAdd ∘ d) (by
    intro g k
    change d (g*k) = d g + d k
    funext i
    ext
    have e : E.auto g (E.auto k (P i) - P i) = E.auto k (P i) - P i :=
      h _ g.property _ (d k i).property
    rw [map_sub] at e
    change E.auto (g.val*k.val) _ - _ = _ - _ + (E.auto k (P i) - P i)
    rw [Model.auto_mul, ← e]
    abel)
  change _ ∣ _ * Nat.card (ι → Grid m) at D
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Grid m),Grid.card,← pow_mul] at D
  refine ⟨K,hK,D,fun g hg => T.fixes_level (fun i => sub_eq_zero.mp ?_)⟩
  exact congrArg (fun y => (Multiplicative.toAdd y i).val) (F g hg)

def rate (ι : Type) : ℕ :=
  2 * Nat.card ι + 2 * Nat.card (Option (ι ⊕ ι × ι))

lemma step {H : Subgroup G} (hle : H ≤ E.Fix n)
    (h : ∀ g ∈ H, ∀ P ∈ grid m, E.auto g P = P)
    (μ : ∀ g ∈ H, ∀ z : ℂ, z ^ (m^2) = 1 → g z = z) :
    (E.Fix (n*m)).index ∣ H.index * m ^ rate ι := by
  obtain ⟨K,hK,D,hp⟩ := T.point_step hle h
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (condN (n*m)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
  let b := T.gens (n*m)
  let x : Option (ι ⊕ ι × ι) → ℂ
    | none => ζ
    | some (.inl i) => E.T.lead (b i)
    | some (.inr (i,j)) => E.T.lead (b i + b j)
  obtain ⟨L,hL,D',F⟩ := radicals (fun g hg => μ g (hK hg)) x (by
    intro g hg
    have hgn := hle (hK hg)
    have lead {z} (hz : pr z ∈ E.level (n*m)) := E.lead_step hgn hz (hp _ hg _ hz)
    rintro (_ | (i|⟨i,j⟩))
    · exact E.unity_step hgn hζ
    · exact lead (T.gens_mem i)
    · exact lead (z:=b i + b j) (by rw [map_add]; exact add_mem (T.gens_mem i) (T.gens_mem j)))
  have sub : L ≤ E.Fix (n*m) := by
    intro g hg
    refine E.mem_Fix (E.of_Fix (hle (hK (hL hg))) .root) ?_ (hp _ (hL hg)) ?_
    · intro z hz
      have he : g ζ = ζ := F g hg none
      obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      rw [map_pow,he]
    · intro z hz
      exact E.lead_fixed (fun i => hp _ (hL hg) _ (T.gens_mem i))
        (fun i => F g hg (some (.inl i))) (fun i j _ => F g hg (some (.inr (i,j))))
        (T.mem_closure.mpr hz)
  rw [rate,pow_add,← mul_assoc,pow_mul m 2 (Nat.card (Option _))]
  exact (Subgroup.index_dvd_of_le sub).trans (D'.trans (mul_dvd_mul_right D _))

lemma step_dvd (hm : m ∣ n) :
    (E.Fix (n*m)).index ∣ (E.Fix n).index * m ^ rate ι := by
  refine T.step le_rfl (fun _ hg _ hp => E.fix_point hg (E.grid_level n (grid_mono hm hp))) ?_
  intro g hg z hz
  rw [← orderOf_dvd_iff_pow_eq_one] at hz
  exact E.of_Fix hg (.unity _ (orderOf_dvd_iff_pow_eq_one.mp (hz.trans
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hm 2) 2))))

lemma finite_index (m : ℕ) [NeZero m] : (E.Fix m).index ≠ 0 := by
  let s : Set ℂ := {E.root, -E.root} ∪ {z | z ^ (m^2) = 1} ∪
    (E.T.x '' grid m) ∪ (E.T.y '' grid m)
  have hs : s.Finite := by
    have hf : (grid m : Set Pt).Finite := inferInstanceAs (Finite (Grid m))
    refine ((((Set.finite_singleton _).insert _).union ?_).union (hf.image _)).union
      (hf.image _)
    exact (Set.finite_range (fun z : rootsOfUnity (m^2) ℂ => z.val.val)).subset
      (fun z hz => ⟨rootsOfUnity.mkOfPowEq _ hz,rfl⟩)
  obtain ⟨H,hH,F⟩ := fixes_finite hs (by
    rintro g z ((((rfl|rfl)|hz)|⟨P,hp,rfl⟩)|⟨P,hp,rfl⟩)
    · exact .inl (.inl (.inl (E.root_pm g)))
    · refine .inl (.inl (.inl ?_))
      rcases E.root_pm g with h|h <;> simp [h]
    · refine .inl (.inl (.inr ?_))
      change _ ^ _ = 1 at hz ⊢
      rw [← map_pow,hz,map_one]
    · exact .inl (.inr ⟨_, (E.auto_grid g).mpr hp,E.auto_x _ _⟩)
    · exact .inr ⟨_, (E.auto_grid g).mpr hp,E.auto_y _ _⟩)
  have h1 : H ≤ E.Fix 1 := by
    have one {P} (hp : P ∈ E.level 1) : P ∈ E.seed := by simpa [E.mem_level] using hp
    intro g hg
    refine E.mem_Fix (F g hg _ (.inl (.inl (.inl (.inl rfl))))) ?_
      (fun P hp => E.seed_fixed g P (one hp)) (fun z hz => T.fixed g z (one hz))
    intro z hz
    change z^2 = 1 at hz
    rcases sq_eq_one_iff.mp hz with rfl|rfl <;> simp
  rw [← one_mul m]
  refine (Nat.pos_of_dvd_of_pos (T.step h1 ?_ ?_)
    (Nat.pos_of_ne_zero (mul_ne_zero hH (pow_ne_zero _ (NeZero.ne _))))).ne'
  · intro g hg P hp
    exact (E.auto_congr (h:=1) (F g hg _ (.inl (.inr ⟨_,hp,rfl⟩)))
      (F g hg _ (.inr ⟨_,hp,rfl⟩))).trans (E.auto_one _)
  · exact fun g hg z hz => F g hg z (.inl (.inl (.inr hz)))

lemma arithmetic (n : ℕ) [NeZero n] :
    NumberField (E.field n) ∧ IsGalois ℚ (E.field n) ∧
      Module.finrank ℚ (E.field n) = (E.Fix n).index :=
  (T.stable n).arithmetic (T.finite_index n)

lemma growth (hm : m ∣ n) (r : ℕ) :
    (E.Fix (n * m^r)).index ∣ (E.Fix n).index * m ^ (r * rate ι) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul,pow_add, ← mul_assoc]
    exact (T.step_dvd (dvd_mul_of_dvd_left hm _)).trans (mul_dvd_mul_right ih _)

end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
