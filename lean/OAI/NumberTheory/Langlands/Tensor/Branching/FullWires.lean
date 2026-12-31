module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Capacity
public import OAI.NumberTheory.Langlands.Tensor.Branching.MaskDeck
public import OAI.NumberTheory.Langlands.Tensor.Branching.Deck.Error
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Full price for a simultaneous set of wires

Taking cubes large first (letter entropy from small broadcast selector),
then packet size large (sparsity of bundles), no positive saving
is possible on the price rate `2 log 2` per wire, even penalized by
an arbitrary multiple of deck sparsity cost.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

variable {E I X Y K : Type} [Field K] [Fintype E] [Fintype I]

private theorem packet_bound {A δ : Type} [Fintype A] [Fintype δ]
    (x : Bool → E → X) (f : Fold I X Y) (τ : Bool → E → Equiv.Perm I)
    (z : E × I → Y) (v : E × I → A → δ → K)
    {p : Price Y K} (hp : p.Law .trivial)
    (hx : ∀ b e, f.page (x b e) = b)
    (hz : ∀ b e i, f.atSite i (x b e) = z (e,τ b e i))
    (d : ℕ) (hδ : Fintype.card δ = 2^d)
    (r : ℝ) (hr : ↑r < p (broadcast f.origin z v))
    (a C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ g : Deck I, p (g.twist f (∏ e, wire (x false e) (x true e))) ≤
      ↑(g.mass*a + C*g.err)) :
    let N : ℝ := Fintype.card I
    2*r ≤ N*(d+1)*a + C*(2*Real.log (Fintype.card A)+N*N*Real.log (d+1+1)) := by
  obtain ⟨j,hj,c,hc,hpck⟩ := exists_packet _ _ _ hp hr
  obtain ⟨g,b,hb',hl,hB,hP,hL,h⟩ := MaskDeck.exists_deck (c:=c) x f τ z v hp hx hz d hδ
  have hl' : Real.log (Fintype.card g.Letter) ≤
      (j*(2*b))*Real.log (Fintype.card A) := by
    have h := Real.log_le_log (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card g.Letter : ℝ))
      (Nat.cast_le.mpr hL)
    push_cast at h
    rwa [Real.log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [hp.pow,nat_mul_price] at h
  have u := (nsmul_le_nsmul_right hpck.le (2*b)).trans (h.trans (hb g))
  rw [←WithBot.coe_nsmul, WithBot.coe_le_coe,nsmul_eq_mul,Deck.mass,Deck.err,hP,hB,hl] at u
  push_cast at u
  dsimp only
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)*b by positivity)
  linear_combination u + C * hl'

private theorem pow_lt {p : Price Y K} (hp : p.Law .trivial)
    (m : ℕ) (hm : 0 < m) (t : Test Y K) (r : ℝ) (h : ↑r < p t) :
    ↑(m*r) < p (t^m) := by
  rw [hp.pow,nat_mul_price]
  obtain ⟨s,e⟩ : ∃ s : ℝ, p t = ↑s :=
    ⟨_, (WithBot.coe_unbot _ (ne_bot_of_gt h)).symm⟩
  rw [e,WithBot.coe_lt_coe] at h
  rw [e,←WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_lt_coe]
  exact mul_lt_mul_of_pos_left h (by positivity)

private theorem parameters (E : ℝ) (hE : 0 < E) (a C : ℝ)
    (ha : a < 2*E*Real.log 2) :
    ∃ r < Real.log 2, ∃ n : ℕ, 0 < n ∧
      ∀ N : ℝ, ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, 0 < m →
      let d : ℝ := 2*(n:ℝ)*D*m
      (d+1)*a + C*(2*E*D*m*Real.log 2 + N*Real.log (d+1+1)) < 2*E*d*r := by
  let r : ℝ := (a/(2*E)+Real.log 2)/2
  have haq : a/(2*E) < Real.log 2 := (div_lt_iff₀' (by positivity)).mpr ha
  have har : a < 2*E*r :=
    (div_lt_iff₀' (by positivity)).mp (by dsimp [r]; linarith)
  let s : ℝ := (2*E*r-a)/4
  have hs : 0 < s := by dsimp [s]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C*E*Real.log 2/s))
  obtain ⟨hn,hn'⟩ := max_lt_iff.mp hn
  have hn' := (div_lt_iff₀ hs).mp hn'
  refine ⟨r, by dsimp [r]; linarith,n, by exact_mod_cast hn,fun N => ?_⟩
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (smallLog (C*N) s hs)
  obtain ⟨D,hD⟩ := exists_nat_gt (max (k:ℝ) (a/s))
  obtain ⟨hD,hD'⟩ := max_lt_iff.mp hD
  have hkD : k < D := by exact_mod_cast hD
  refine ⟨D,by omega,?_⟩
  intro m hm
  let d := 2*n*D*m
  have : 0 < n := by exact_mod_cast hn
  have hdn : D ≤ d :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*n)).trans
      (Nat.le_mul_of_pos_right _ hm)
  have u := hk (d+1) (by omega)
  have v := (div_lt_iff₀ hs).mp (hD'.trans_le (Nat.cast_le.mpr hdn))
  have w : s ≤ (d:ℝ)*s := le_mul_of_one_le_left hs.le (by exact_mod_cast (by omega : 1 ≤ d))
  dsimp only [d] at u v w
  push_cast at u v w
  dsimp only
  unfold s at u v w hn'
  linear_combination u + v + w + (2*(D:ℝ)*m)*hn'

variable [CurvatureAPI] [PlacementAPI] [ExtensionAPI] [WidthAPI] [GaugeAPI]
variable (K) [Nonempty E]

public theorem full_wires (x : Bool → E → X) (a C : ℝ)
    (ha : a < 2*Fintype.card E * Real.log 2) (hC : 0 ≤ C) :
    ∃ n, 0 < n ∧
      ∀ {Y : Type} (p : Price Y K), p.Law .trivial →
      ∀ (f : Fold (Vertex n) X Y), (∀ b e, f.page (x b e) = b) →
      ∀ (e : Space n → Y), e 0 = f.origin →
        (∀ x y, p.gap .trivial (e x) (e y) = dist x y) →
      ∀ (τ : Bool → E → Equiv.Perm (Vertex n)),
        (∀ b j i, f.atSite i (x b j) = e (dir (τ b j i))) →
      ∃ g : Deck (Vertex n),
        ↑(g.mass*a + C*g.err) < p (g.twist f (∏ j, wire (x false j) (x true j))) := by
  have hE : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  obtain ⟨r,hr,n,hn,h⟩ := parameters _ hE a C ha
  refine ⟨n,hn,?_⟩
  intro Y p hp f hx e he hi τ hz
  obtain ⟨D,hD,h⟩ := h (count n)
  obtain ⟨m,hm,A,δ,_,_,v,hA,hδ,hv⟩ := capacity hn hp e hi D hD r hr
  rw [he] at hv
  have k := pow_lt hp _ (Fintype.card_pos (α:=E)) _ _ hv
  rw [broadcast_pow] at k
  by_contra! hbad
  have u := packet_bound x f τ _ _ hp hx hz _ hδ _ k a C hC hbad
  dsimp only at u
  have hh : Fintype.card (E → A) = _ := Fintype.card_fun
  rw [hh,hA] at u
  push_cast at u
  rw [Real.log_pow,Real.log_pow] at u
  push_cast at u
  have hN : (0:ℝ) < count n := by exact_mod_cast count_pos n
  apply (not_lt_of_ge u)
  have hv := mul_lt_mul_of_pos_left (h m hm) hN
  unfold count at *
  linear_combination hv

end OAI.NumberTheory.Langlands.Tensor.Branching
