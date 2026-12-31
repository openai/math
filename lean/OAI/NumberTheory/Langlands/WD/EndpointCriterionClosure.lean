module

public import OAI.NumberTheory.Langlands.WD.EndpointCriterion
import OAI.NumberTheory.Langlands.WD.PureOps

/-!
# Proof and closure: endpoint criterion

P7 two:d:reconstruct. Follows the manuscript. We express c₂ via
Clebsch–Gordan, and use the triangle inequality in its equivalent
superadditivity-of-min form.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

namespace EndpointProof

section Combinatorics

variable {α β ι : Type}

def total (s : Multiset α) (f : α → ℕ) := (s.map f).sum

theorem total_map (s : Multiset α) (f : α → β) (g : β → ℕ) :
    total (s.map f) g = total s (fun x => g (f x)) := by
  rw [total, Multiset.map_map]
  rfl

variable {s t : Multiset α} {f g : α → ℕ}

theorem total_congr (h : ∀ x ∈ s, f x = g x) : total s f = total s g :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem total_add : total s (fun x => f x + g x) = total s f + total s g :=
  Multiset.sum_map_add

theorem total_mono (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g :=
  Multiset.sum_map_le_sum_map f g h

theorem eq_of_total (h : ∀ x ∈ s, f x ≤ g x) (he : total s g ≤ total s f) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_contra! hn
  exact he.not_gt (Multiset.sum_lt_sum h ⟨x, hx, (h x hx).lt_of_ne hn⟩)

theorem strictMono_total (h : ∀ x, 0 < f x) : StrictMono (total · f) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst.le
  have hu : u ≠ 0 := by rintro rfl; simp at hst
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hu
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hx
  simp only [total, Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons]
  have := h x
  omega

def cost (s : Multiset α) (f : α → ℕ) : ℕ :=
  total s fun x => total s fun y => min (f x) (f y)

theorem cost_map (s : Multiset α) (f : α → ℕ) : cost (s.map f) id = cost s f := by
  simp only [cost, total_map, id_eq]

/-- Superadditivity of min, with strictness on crossings, plus
equality of marginals. -/
theorem diagonal {l : α → ℕ} (hm : s.map f = s.map g)
    (hl : ∀ x ∈ s, f x + g x = l x + l x)
    (hc : cost s l ≤ cost s f) :
    ∀ x ∈ s, f x = l x := by
  have hcost : cost s f = cost s g := by rw [← cost_map, hm, cost_map]
  let F := fun x y => min (f x) (f y) + min (g x) (g y)
  let L := fun x y => min (l x) (l y) + min (l x) (l y)
  have hmin : ∀ x ∈ s, ∀ y ∈ s, F x y ≤ L x y := by
    intro x hx y hy
    have := hl x hx; have := hl y hy
    dsimp [F, L]
    omega
  have htot : total s (fun x => total s (L x)) ≤ total s (fun x => total s (F x)) := by
    simp only [F, L, total_add]
    exact add_le_add hc (hc.trans hcost.le)
  have he : ∀ x ∈ s, ∀ y ∈ s, F x y = L x y := by
    have hrow := eq_of_total (fun x hx => total_mono (hmin x hx)) htot
    exact fun x hx => eq_of_total (hmin x hx) (hrow x hx).ge
  have he' (c : ℕ → ℕ) : total s (fun x => c (f x)) = total s (fun x => c (g x)) := by
    rw [← total_map, hm, total_map]
  have hgf : ∀ x ∈ s, g x ≤ f x := by
    intro x hx
    by_contra! hn
    -- No y with g y ≤ f x < f y : would cross x.
    let c := fun n => if n ≤ f x then 1 else 0
    have hi : ∀ y ∈ s, c (g y) ≤ c (f y) := by
      intro y hy
      have := hl x hx; have := hl y hy; have heq := he x hx y hy
      dsimp [F, L] at heq
      dsimp [c]
      split_ifs <;> omega
    -- Thus every low g is also low in f; same marginal so equivalent.
    have hxc := eq_of_total hi (he' c).le x hx
    simp [c, hn.not_ge] at hxc
  intro x hx
  have := eq_of_total hgf (he' id).le x hx
  have := hl x hx
  omega

/-- Reconstruction argument abstracted from endpoint spectra.
`t`: reference list, `s`: actual list, `l`: length.
`p q`: endpoints, `b c`: length read off from endpoint weight
using the reference list. -/
theorem compare {l : α → ℕ} {p q : α → β} {b c : β → ℕ}
    (hb : ∀ x, 0 < b x) (hc : ∀ x, 0 < c x)
    (hb' : ∀ x ∈ t, b (p x) = l x) (hc' : ∀ x ∈ t, c (q x) = l x)
    (hp : s.map p ≤ t.map p) (hq : s.map q ≤ t.map q)
    (hl : ∀ x ∈ s, b (p x) + c (q x) = l x + l x)
    (hd : total t l ≤ total s l) (hcost : cost s l ≤ cost t l) :
    s.map p = t.map p ∧ s.map q = t.map q ∧ ∀ x ∈ s, b (p x) = l x := by
  have he : total (t.map p) b + total (t.map q) c ≤
      total (s.map p) b + total (s.map q) c := by
    simp only [total_map, total_congr hb', total_congr hc']
    rw [← total_add (s := s), total_congr hl, total_add]
    exact add_le_add hd hd
  have hp' : s.map p = t.map p := by
    by_contra! hn
    exact he.not_gt (add_lt_add_of_lt_of_le ((strictMono_total hb) (hp.lt_of_ne hn))
      ((strictMono_total hc).monotone hq))
  have hq' : s.map q = t.map q := by
    by_contra! hn
    exact he.not_gt (add_lt_add_of_le_of_lt ((strictMono_total hb).monotone hp)
      ((strictMono_total hc) (hq.lt_of_ne hn)))
  have hb'' : s.map (b ∘ p) = t.map l := by
    rw [← Multiset.map_map, hp', Multiset.map_map]
    exact Multiset.map_congr rfl hb'
  have hc'' : s.map (c ∘ q) = t.map l := by
    rw [← Multiset.map_map, hq', Multiset.map_map]
    exact Multiset.map_congr rfl hc'
  refine ⟨hp', hq', diagonal (f := b ∘ p) (hb''.trans hc''.symm) hl ?_⟩
  rwa [← cost_map s (b ∘ p), hb'', cost_map]

theorem map_sum (S : Finset ι) (v : ι → Multiset α) (r : α → β) :
    (∑ i ∈ S, v i).map r = ∑ i ∈ S, (v i).map r := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, ih]

theorem total_sum (S : Finset ι) (v : ι → Multiset α) (f : α → ℕ) :
    total (∑ i ∈ S, v i) f = ∑ i ∈ S, total (v i) f := by
  rw [total, map_sum, Multiset.sum_sum]
  rfl

theorem total_const (s : Multiset α) (n : ℕ) : total s (fun _ => n) = n * s.card := by
  induction s using Multiset.induction with
  | empty => simp [total]
  | cons x s ih => simp [total, mul_add, ← ih, add_comm]

end Combinatorics

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

def blocks : Multiset (ℕ × k) :=
  ∑ m : Fin D.r.dim, ((D.top m).roots (frob W)).map (Prod.mk m.val)

def len {α : Type} (b : ℕ × α) : ℕ := b.1 + 1

variable (W) in
def tail (b : ℕ × k) : k := (q W : k) ^ b.1 * b.2

theorem mem_blocks {b : ℕ × k} :
    b ∈ blocks D ↔ b.2 ∈ (D.top b.1).roots (frob W) := by
  simp only [blocks, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_map]
  constructor
  · rintro ⟨m, x, hx, rfl⟩; exact hx
  · intro hx
    have hb : b.1 < D.r.dim := by
      by_contra! hn
      rw [(FRep.roots_eq_zero_iff ..).mpr (D.dim_top_large hn)] at hx
      simp at hx
    exact ⟨⟨_, hb⟩, b.2, hx, rfl⟩

omit [IsAlgClosed k] in
theorem endpoints_first :
    (blocks D).map Prod.snd = D.coinv.roots (frob W) := by
  rw [D.roots_coinv D.N_pow_dim, blocks, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Multiset.map_map]
  exact Multiset.map_id _

theorem endpoints_last :
    (blocks D).map (tail W) = D.ker.roots (frob W) := by
  rw [D.roots_ker D.N_pow_dim, blocks, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Multiset.map_map, FRep.roots_tateWeil, deg_frob, one_mul, zpow_natCast]
  rfl

theorem total_blocks (f : ℕ → ℕ) :
    total (blocks D) (fun b => f (len b)) =
      ∑ m : Fin D.r.dim, f (m.val + 1) * (D.top m).dim := by
  rw [blocks, total_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [total_map]
  simp only [len, total_const, FRep.card_roots]

theorem total_len : total (blocks D) len = D.r.dim :=
  (total_blocks D id).trans (D.sum_length_dim_top D.N_pow_dim)

theorem c2_eq : cost (blocks D) len = D.c2 := by
  let s := blocks D
  let f := fun l => total s fun c => min l (len c)
  rw [c2, dim_coinv_tensor D D D.N_pow_dim D.N_pow_dim]
  refine (total_blocks D f).trans (Finset.sum_congr rfl fun m _ => ?_)
  have he : f (m.val + 1) = _ := total_blocks D (min (m.val + 1))
  rw [he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [min_add_add_right]
  ac_rfl

omit [CharZero k] [IsAlgClosed k] in
theorem tail_weight {s : Scale k} {b : ℕ × k} {v : ℝ}
    (h : s.hasNorm b.2 (weightNorm W v)) :
    s.hasNorm (tail W b) (weightNorm W (2 * b.1 + v)) := by
  rw [weightNorm_add]
  apply s.mul _ h
  simpa using s.weightNorm_q W b.1

omit [CharZero k] [IsAlgClosed k] in
theorem chooseIndex (s : Scale k) (v : ℕ → ℝ) (hv : Function.Injective v) :
    ∃ f : k → ℕ, ∀ x n, s.hasNorm x (weightNorm W (v n)) → f x = n := by
  have h (x : k) : ∃ m : ℕ, ∀ n, s.hasNorm x (weightNorm W (v n)) → m = n := by
    by_cases hx : ∃ n, s.hasNorm x (weightNorm W (v n))
    · obtain ⟨m, hm⟩ := hx
      exact ⟨m, fun n hn => hv (s.unique_weight W hm hn)⟩
    · exact ⟨0, fun n hn => (hx ⟨n, hn⟩).elim⟩
  choose f hf using h
  exact ⟨f, hf⟩

end EndpointProof

open EndpointProof WeilDegree

public theorem endpointCriterion : EndpointCriterion where
  reconstruct_of_endpoints {k W} _ _ _ _ _ _ {D D'} {s} {w} hp hd h₁ h₂ hc := by
    rw [← endpoints_first D', ← endpoints_first D] at h₁ ⊢
    rw [← endpoints_last D', ← endpoints_last D] at h₂ ⊢
    rw [← total_len D, ← total_len D'] at hd
    rw [← c2_eq D', ← c2_eq D] at hc
    obtain ⟨b, hb⟩ := chooseIndex (W := W) s (fun m => w - m) (by intro m n; simp)
    obtain ⟨c, hc'⟩ := chooseIndex (W := W) s (fun m => w + m) (by intro m n; simp)
    have hi (x) (hx : x ∈ blocks D) : s.hasNorm x.2 (weightNorm W (w - x.1)) :=
      hp.top _ _ ((mem_blocks D).mp hx)
    have ht (x) (hx : x ∈ blocks D) : s.hasNorm (tail W x) (weightNorm W (w + x.1)) := by
      rw [show w + x.1 = 2 * x.1 + (w - x.1) by ring]
      exact tail_weight (hi x hx)
    have hb0 (x) (hx : x ∈ blocks D) : b x.2 = x.1 := hb _ _ (hi x hx)
    have hc0 (x) (hx : x ∈ blocks D) : c (tail W x) = x.1 := hc' _ _ (ht x hx)

    have hi' (x) (hx : x ∈ blocks D') : s.hasNorm x.2 (weightNorm W (w - b x.2)) := by
      obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp
        (Multiset.mem_of_le h₁ (Multiset.mem_map.mpr ⟨x, hx, rfl⟩))
      rw [← he, hb0 y hy]
      exact hi y hy
    have hl (x) (hx : x ∈ blocks D') :
        (b x.2 + 1) + (c (tail W x) + 1) = len x + len x := by
      obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp
        (Multiset.mem_of_le h₂ (Multiset.mem_map.mpr ⟨x, hx, rfl⟩))
      have h := tail_weight (hi' x hx)
      rw [← he] at h ⊢
      have hwt := s.unique_weight W h (ht y hy)
      rw [hc0 y hy]
      apply_fun ((↑) : ℕ → ℝ) using Nat.cast_injective
      simp only [len, Nat.cast_add, Nat.cast_one]
      linarith
    obtain ⟨h₁', h₂', hdiag⟩ := EndpointProof.compare
      (b := fun x => b x + 1) (c := fun x => c x + 1)
      (fun x => Nat.succ_pos _) (fun x => Nat.succ_pos _)
      (fun x hx => congrArg Nat.succ (hb0 x hx))
      (fun x hx => congrArg Nat.succ (hc0 x hx))
      h₁ h₂ hl hd hc
    refine ⟨h₁', h₂', pureFor_iff_top.mpr fun m x hx => ?_⟩
    have hm : (m, x) ∈ blocks D' := (mem_blocks D').mpr hx
    have he : b x = m := Nat.succ.inj (hdiag _ hm)
    simpa only [he, weightNorm] using hi' _ hm

end OAI.NumberTheory.Langlands.WD
