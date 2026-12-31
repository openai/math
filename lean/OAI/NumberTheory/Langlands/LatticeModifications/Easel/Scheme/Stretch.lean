module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Nib
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Texture

/-!
# Widths for literal coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

lemma base_width (S : Scheme) (d : Draft) (A : Tokens) :
    (S.base d A).width S.col = ∑ t ∈ A, (S.brush (dials d) t).p.foot := by
  rw [base,Badges.width,sum_biUnion]
  · exact sum_congr rfl fun _ _ => Brush.paid_width (S.valid _ _)
  · exact fun _ _ _ _ n => Brush.fresh_paid n

lemma base_support {c} (n : c ≠ S.col) : (S.base d A).width c = 0 :=
  sum_eq_zero fun _ k => ite_eq_right (fun e => n (e.symm.trans (base_col k)))

lemma foot_step (S : Scheme) (d : Draft) {t : Token} {k} (e : t.kind = .step k) :
    (S.brush (dials d) t).p.foot = stretch d (S.tone t.addr.lane) * mesh d.n := by
  rw [stretch, div_mul_cancel₀ _ (mesh_pos _).ne']
  simp [brush,e,Pigment.foot]

namespace Legible

variable (g : S.Legible d T) {t : Token}
include g

lemma mono {T' : Tray} (s : T' ⊆ T) : S.Legible d T' where
  names := g.names.mono s
  shape p hp := g.shape p (s hp)
  draft p hp := g.draft p (s hp)
  includes p hp := g.includes p (s hp)

lemma n (a : t ∈ T.kit.tokens) : t.addr.n = d.n := by
  obtain ⟨_,j,h⟩ := Tray.tokens_iff.mp a
  rw [h.n, ←g.draft _ j]; rfl

lemma slot (a : t ∈ T.kit.tokens) : t.slot = S.col.1 := by
  obtain ⟨_,j,h⟩ := Tray.tokens_iff.mp a
  simpa [Ticket.lane,g.shape _ j,face,Face.slots] using h.slot

lemma step (a : t ∈ T.kit.tokens) {k} (e : t.kind = .step k) : (t.slot,k) = S.col := by
  obtain ⟨_,j,h⟩ := Tray.tokens_iff.mp a
  simpa [Ticket.lane,g.shape _ j,face] using (h.step e).1

lemma mark (a : t ∈ T.kit.tokens) {k l} (e : t.kind = .mark k l) : (t.slot,k) = S.col := by
  obtain ⟨_,j,h⟩ := Tray.tokens_iff.mp a
  simpa [Ticket.lane,g.shape _ j,face] using (h.mark e).1

lemma dust_shape (a : t ∈ T.kit.tokens) {F} (e : t.kind = .dust F) : F = S.face := by
  obtain ⟨_,j,h⟩ := Tray.tokens_iff.mp (show t ∈ T.kit.tokens from a)
  simp [(h.dust e).1,Ticket.lane,g.shape _ j,g.slot a,face,Face.onSlots]

lemma step_width (a : t ∈ T.kit.tokens) {k} (e : t.kind = .step k) :
    t.width S.col = mesh d.n := by
  rw [← g.step a e]; simp [Token.width,e,g.n a]

lemma width_off (a : t ∈ T.kit.tokens) {c} (n : c ≠ S.col) : t.width c = 0 := by
  rw [Token.width]; split
  · cases e : t.kind with
    | mark => rfl
    | step =>
      exact ite_eq_right (fun h => n ((Prod.ext ‹_› h).trans (g.step a e)))
    | dust => simp [g.dust_shape a e,face,n]
  · rfl

lemma width_support (a : A ⊆ T.kit.tokens) {c} (n : c ≠ S.col) : A.width c = 0 :=
  sum_eq_zero fun _ k => g.width_off (a k) n

lemma steps_width (a : A ⊆ T.kit.tokens) (p : A.Steps)
    {b : Tone} (tone : ∀ t ∈ A, S.tone t.addr.lane = b) :
    (S.base d A).width = stretch d b • A.width := by
  funext c
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases e : c = S.col
  · rw [e,base_width,Tokens.width,mul_sum]
    refine sum_congr rfl ?_
    intro t k
    obtain ⟨_,u⟩ := p t k
    rw [foot_step _ _ u,tone t k,g.step_width (a k) u]
  rw [base_support e,g.width_support a e,mul_zero]

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
