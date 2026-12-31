module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Debit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.GaussianGap

/-!
# A tandem

Left (active) dimming control, right (passive) mail delivery,
both by injecting into one room. Given a cell together with two
room embeddings (extending the cell for the right factor),
an Ark transfer on the joint room simultaneously yields mail
and debit bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Rack ArithmeticGeometry.Langlands.Adic EN

variable {I Ω Ξ : Type} {n : I → ℝ} {R S : AR n} {P : AR.Passive (Ω × Ξ) R S}
    {i : I} {x : R.C} {e : R.Stationary} {f : S.Stationary}
    [Env] {p : ℕ} [Fact p.Prime] [Finite Ω] [Nonempty Ω] {ρ : ℝ} {c : Cabinet Ω p ρ}
    {G : Type}

structure Tandem (Q : R.Room e i x) (Q' : S.Room f i (P.row x))
    (Z : Cell P f i x c.signals) where
  l : Q → Q'
  k : c.X → Q'
  left : LeftEmb l
  right : LeftEmb k
  l0 : l 0 = 0
  k0 : k 0 = 0
  lift (w) (u : Win.Raw (R.win i x) w) :
    Q'.lift (leftRaw P i x u) = l (Q.lift u)
  copy (w u) : Q'.lift (Z.page.map w u) = k u.val.val

namespace Tandem

variable {Q : R.Room e i x} {Q' : S.Room f i (P.row x)}
    {Z : Cell P f i x c.signals} (L : Tandem Q Q' Z)

lemma clip (w a) :
    Q'.win w (Z.page.map w (BTWin.clip 0 w a)) = BTWin.clip 0 w (L.k a) := by
  apply BTWin.ext
  rw [Q'.val_win, L.copy]
  simp only [BTWin.val_val_clip, L.right.map_sup, L.right.map_inf, L.right.shifts, L.k0]

theorem ride [ProbeAPI]
    (r : Slate G (Probe Ω (p := p))) (s : Shot r.q)
    (T : Ark Q' s.B r.q.η)
    (ht : ∀ h ∈ r.keys, ∀ t ∈ Set.Icc 0 r.N,
      T.map (fun j => L.k (c.path h (s.x j).val (t*r.w))) 0 =
        L.k (c.path h r.q.c (t*r.v))) :
    ∃ F, Z.Mail c.bank r s F ∧ ∀ a b,
      T.map (fun j => L.l (a j)) 0 = L.l b → Clears F a b := by
  refine ⟨Q'.flow (T.flow 0 r.width), ?_, fun a b h =>
    clears_of_ark L.left L.l0 L.lift T r.width a b h⟩
  intro k hk t h u
  apply (Q'.win _).injective
  rw [Q'.win_flow]
  exact c.carry k L.k L.k0 (fun w x => Q'.win w (Z.page.map w x))
    L.clip L.right.shifts 1 (by simp [L.right.gaps]) T r.width h.1 _ _ (ht k hk t h) u

end Tandem
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
