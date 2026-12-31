module

public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Fax
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

/-!
# Plate desk frames

Compatible with the ordinary horizon prescription; criterion to compare
to any framed data for zip facsimiles. To allow varying sites and depths,
give tests just at each vertex used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {x y : Fr p (Fin n)} {d : ℝ}

lemma SubAt.toContrag (h : SubAt d x y) :
    SubAt d (MGL.contragredient y) (MGL.contragredient x) := by
  rw [SubAt, ← map_inv, ← map_mul, MGL.contragredient_apply, mul_inv_rev, inv_inv]
  exact fun i j => h j i

lemma Mate.toContrag (h : Mate d x y) :
    Mate d (MGL.contragredient x) (MGL.contragredient y) :=
  ⟨h.2.toContrag, h.1.toContrag⟩

end OAI.NumberTheory.Langlands.Fr

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Profile BankSpec

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
    {b : Option S.clock.Aux}

namespace Plate

variable (X : l.Plate a s)

def bank (d : (a.profile s).Desk b) : S.Bank b (FrameC p) :=
  (a.profile s).load X.vertex (fun i _ => X.aux i) d

set_option backward.isDefEq.respectTransparency.types false in
lemma frame_eq_bank (w : a.Horizon s b) :
    X.frame w = X.bank ((a.profile s).seat w) := by
  cases b with
  | none =>
    funext m; cases m <;> rfl
  | some i =>
    funext _ _
    simp only [frame, bank, seat, load]
    split <;> rfl

variable {D : Tags (a.profile s) (AinfC p) (FrameC p)} {t : ℝ}

lemma matches_main_bank (x : D.Framed) (d : (a.profile s).Desk none)
    (h₁ : Coset.Close (Fr.ideal p t)
      (Coset.mk (AinfC p) (X.vertex d.1)) (x.string.lat d.1))
    (h₂ : Coset.Close (Fr.ideal p t)
      (Coset.mk (AinfC p) (X.vertex d.2)) (x.string.lat d.2)) :
    Matches t (X.bank d) (x.bank d) := by
  rw [x.string_lat] at h₁ h₂
  intro m e
  cases m
  · exact h₁.mate e
  · exact (h₂.mate e).toContrag

lemma matches_aux_bank (x : D.Framed) {i} (d : (a.profile s).Desk (some i))
    (h : d = true → Coset.Close (Fr.ideal p t)
      (Coset.mk (AinfC p) (fun _ => X.aux i)) (x.string.aux i)) :
    Matches t (X.bank d) (x.bank d) := by
  cases d
  · exact Matches.refl _
  · have hd := h rfl
    rw [x.string_aux] at hd
    intro _ e
    exact (hd.mate e).toContrag

end Plate

variable {q : l.Quake} {X : l.Plate q.shape s} {x : (q.tags s).Framed}

set_option backward.isDefEq.respectTransparency.types false in
lemma Quake.Presents.matches_bank (h : q.Presents X x.string)
    (t : ℝ) (d : (q.profile s).Desk b) :
    Matches t (X.bank d) (x.bank d) := by
  cases b with
  | none =>
    exact X.matches_main_bank x d (by rw [h.vertex]) (by rw [h.vertex])
  | some i =>
    exact X.matches_aux_bank x d (fun _ => by rw [h.aux])

lemma Quake.Presents.facsimile (h : q.Presents X x.string)
    {t : ℝ} (ht : 0 ≤ t)
    {v : (q.profile s).VertexData (AinfQ p (Cp p))}
    {w : q.shape.Horizon s b} (hs : x.Sound t v ((q.profile s).seat w))
    {L : ℕ} (hL : (l.perm : Equiv.Perm S.Emb)^L = 1) :
    Facsimile L t (X.frame w)
      ((S.spec b).includeFrame ((q.profile s).script l.perm L v ((q.profile s).seat w))) := by
  rw [X.frame_eq_bank]
  exact (hs.facsimile rfl ht hL).of_matches (h.matches_bank _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
