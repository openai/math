module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.DVec
public import OAI.NumberTheory.Langlands.Witt.FrameResidue

/-!
# Diagonal endpoint of a Witt-frame path

Lang characterisation, with endpoint reduction exponent pinned from an
absolute configuration. This works off the aligned locus: only
`θ(D) = D + ∑ c` is required. At *actual* tags given by turns, the explicit
product formula then follows by uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori
open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

abbrev FF : MulAut (Frame p K)ˣ := Units.mapEquiv Frame.frob.toMulEquiv
abbrev red : (Frame p K)ˣ →* (Laurent p (resField K))ˣ :=
  Units.map (Frame.red p K).toMonoidHom

variable {n : ℕ} {E Leg : Type} [Fintype Leg]
  (θ : Equiv.Perm E) (c : Leg → Cochar n E) (z : Leg → (Frame p K)ˣ) (D : Cochar n E)

def Clean := ∀ i, red (z i) = Laurent.pu p (resField K)

structure IsEnd (x : DVec n E (Frame p K)ˣ) : Prop where
  closed : Closed (vfrob θ FF) (factors c z) x
  image : vmap red x = powv (Laurent.pu p (resField K)) (-D)

open Classical in
def endpoint : DVec n E (Frame p K)ˣ :=
  if h : ∃ x, IsEnd θ c z D x then h.choose else 1

def HasLang : Prop :=
  (Clean z → GoodD θ c D → ∃ x, IsEnd θ c z D x) ∧
  ∀ x y, IsEnd θ c z D x → IsEnd θ c z D y → x = y

class DiagLaw : Prop where
  lang {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
      [CharP K p] [PerfectRing K p] {n : ℕ} {E Leg : Type} [Finite E] [Fintype Leg]
      (θ : Equiv.Perm E) (c : Leg → Cochar n E) (z : Leg → (Frame p K)ˣ) (D : Cochar n E) :
    HasLang θ c z D

variable {θ c z D}

lemma isEnd [Finite E] [DiagLaw] (hz : Clean z) (h : GoodD θ c D) :
    IsEnd θ c z D (endpoint θ c z D) := by
  rw [endpoint, dite_eq_left ((DiagLaw.lang ..).1 hz h)]
  exact Exists.choose_spec _

theorem IsEnd.endpoint_eq [Finite E] [DiagLaw] {x} (hx : IsEnd θ c z D x) :
    endpoint θ c z D = x := by
  have h := Exists.intro x hx
  rw [endpoint,dite_eq_left h]
  exact (DiagLaw.lang ..).2 _ _ h.choose_spec hx

abbrev FF₀ : MulAut (Laurent p (resField K))ˣ := Units.mapEquiv Laurent.frob.toMulEquiv

lemma red_FF (x : (Frame p K)ˣ) : red (FF x) = FF₀ (red x) :=
  Units.ext (Frame.red_frob x.val)

lemma FF₀_pu : FF₀ (Laurent.pu p (resField K)) = Laurent.pu p (resField K) :=
  Units.ext (map_natCast Laurent.frob _)

omit [Fintype Leg] in
theorem Clean.factors (c : Leg → Cochar n E) (hz : Clean z) :
    (vmap red) ∘ factors c z = factors c (fun _ => Laurent.pu p (resField K)) := by
  funext i; rw [Function.comp_apply,Tori.factors,vmap_powv,hz];rfl

omit [Fintype Leg] in
theorem Clean.turn (hz : Clean z) (k : Leg → ℤ) : Clean (turn FF z k) := by
  intro i; rw [Tori.turn]
  induction k i using int_ind with
  | zero => rw [zpow_zero]; exact hz _
  | succ t =>
    rw [add_comm,zpow_add,zpow_one,MulAut.mul_apply,red_FF]
    nth_rw 1 [← FF₀_pu]
    exact FF₀.injective.eq_iff

theorem IsEnd.recut (hz : Clean z) {x} (hx : IsEnd θ c z D x) (k : Leg → ℤ) :
    IsEnd θ (fold c θ k) (turn FF z k) (D + disp c θ k)
      (recut (vfrob θ FF) (factors c z) x k) := by
  constructor
  · rw [← turn_factors]; exact hx.closed.recut k
  rw [map_recut _ _ _ _ _ (vfrob θ FF₀) (fun _ => funext fun _ => funext fun _ => red_FF _),
    hz.factors, hx.image, recut_red _ _ _ _ _ FF₀_pu]

/-- Actual endpoint as a product (P4 tor:end). -/
theorem endpoint_actual [Finite E] [DiagLaw] (θ : Equiv.Perm E)
    (hc : ∑ i, c i = 0) (β : (Frame p K)ˣ) (hβ : red β = Laurent.pu p (resField K)) (k : Leg → ℤ) :
    endpoint θ (fold c θ k) (turn FF (fun _ => β) k) (disp c θ k) =
      recut (vfrob θ FF) (factors c (fun _ => β)) 1 k := by
  have h : IsEnd θ c (fun _ => β) 0 1 := ⟨closed_actual θ FF c β hc, by simp⟩
  simpa only [zero_add] using (h.recut (fun _ => hβ) k).endpoint_eq

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
