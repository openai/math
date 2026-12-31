module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Ridge rule from flight renewal

Use BP clearance at degree zero on the cobar box of the earned masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {n : ℕ} {C : Ac} [Abel C]

section clear

lemma outbound {X : Vtx n → C} {e : ∀ s t, Edge s t → Mor (X s) (X t)}
    (h : NoGap X e) (x : El (X ⊥)) (z : ∀ i : Exit n, e _ _ i.2 x = 0) : x = 0 := by
  let b : Layer n 0 := ⟨⊥, bottom_zero⟩
  let w := bipro.incl (fun s : Layer n 0 => X s.1) b x
  have m : diff X e 0 w = 0 := by
    apply bipro.el_ext
    intro t
    dsimp only [w]
    rw [← bipro.entry_apply, entry_diff]
    by_cases edge : Edge b.1 t.1
    · rw [inc_edge edge]
      let eval : Mor (X b.1) (X t.1) →+ El (X t.1) :=
        ⟨⟨fun f => f x, by simp⟩, by simp⟩
      have k : eval (e _ _ edge) = 0 := z ⟨_, edge⟩
      change eval _ = _
      simp only [map_zsmul, k]
      simp
    · rw [inc_zero edge]
      simp
  have hz := h 0
  simp only [demand, layerCut, Sb.prodPi_top, Sb.prodPi_bot, top_inf_eq, supply] at hz
  have u : w = 0 := Sb.mem_bot.mp (hz (by simpa))
  dsimp only [w] at u
  exact (bipro.proj_incl_apply (fun s : Layer n 0 => X s.1) b x).symm.trans (by rw [u]; simp)

variable [Measured C] [LengthComplete C] {Z : Type} [GeneralizedBooleanAlgebra Z] {z : Z}

lemma detect {V : Vtx n → C}
    (K : (t : Vtx n) → Z → Sb (V t))
    {Y : Vtx n → C} (b : (t : Vtx n) → Z → Mor (V t) (Y t))
    (e : ∀ s t, Edge s t → Mor (V s) (V t))
    (clear : NoGap Y (fun s t a => act (b s) (b t) (e s t a)))
    (sends : ∀ i : Exit n, ∀ j, (e _ _ i.2).push (K ⊥ j) ≤ K i.1 j)
    (good : ∀ t, (t = ⊥ ∨ Edge ⊥ t) → ∃ μ, Revenue (K t) μ ∧ Assembly z (K t) μ (b t)) :
    K ⊥ z = screen (fun i : Exit n => e _ _ i.2) (fun i => K i.1 z) := by
  refine le_antisymm (le_screen.mpr fun i => sends i z) ?_
  intro x hx
  obtain ⟨_, r, a⟩ := good ⊥ (.inl rfl)
  have h := r.ker_eq a z
  rw [inf_idem] at h
  rw [← h, Mor.mem_ker]
  apply outbound clear
  intro i
  obtain ⟨_, r', a'⟩ := good _ (.inr i.2)
  rw [← Mor.seq_apply, a.comm a' (sends i), Mor.seq_apply, ← Mor.mem_ker, r'.ker_eq a', inf_idem]
  exact Mor.mem_pull.mp ((Mor.push_le_iff.mp (screen_pass _ _ i)) hx)

end clear

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {s : Station I} {v : Viewer M} [LengthComplete (bowl s.U v.lamp).C]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {hi : Qty → Prop} {allow : Permit M} {r : Recipe s.U v.lamp Z}

lemma renewed
    (earn : ∀ {x a y m c}, hi x → Swell M s x a y m c →
      ∀ z, ∃ μ, Revenue (r.k x a) μ ∧ Assembly z (r.k x a) μ (r.total z x a).β)
    (renew : ∀ {w n} {φ : Flight M n}, φ.Valid s w → allow w φ →
      ∀ {x a y m c}, hi x → Swell M s x a y m c → Fits s φ m a →
      (r.wage hi).Works s v w 0 φ x 0 a) :
    Rule s v hi hi allow r := by
  intro x a y m c hx ha w n φ h ok up fa z
  have H := renew h ok hx ha fa
  have k := detect (z := z)
    (fun t => r.k (x + level t • w) (a.mul (φ.load t)))
    (fun t => (r.total z _ _).β)
    (fun t u i => mealMap s.U v.lamp ((φ.box v a).edge t u i))
    (H.clears z)
    (fun i => (H.edges _ _ i.2).sends)
    (fun t ht => earn (by
      rcases ht with rfl|e
      · simpa [bottom_zero]
      · simpa [e.level, bottom_zero])
      (swell h ha fa t) z)
  simpa [bottom_zero, Exit.one, egress] using k

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
