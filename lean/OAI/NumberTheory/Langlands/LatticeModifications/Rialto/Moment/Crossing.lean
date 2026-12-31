module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Crossing from bare to marked prices

Lower interface: ability to realize two nested fees and their knot
on a higher rig.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

section
variable {O O' : Layer S} {M : Farm O} {N : Farm O'}
  {f : M.Transplant N} {a : ℝ} {C : M.Crop} {D : N.Crop}

lemma basket_transplant (h : f.Preserves a a C D) (hn : 0 < a) (ok : f.OK)
    (hrz : ∀ w, EPicR.pull f.map (M.hrz w) = N.hrz w) (fee ls) :
    basket D (f.fee fee) ls = basket C fee ls := by
  simpa [basket, hn.ne', Function.comp_def, hrz, ← ok.cl] using
    h (ls.map (fun z => M.hrz z.1 - z.2 • M.cl fee)) (fun g => g fee / a)

lemma bushel_transplant (h : f.Preserves a a C D) (hn : 0 < a) (ok : f.OK)
    (hrz : ∀ w, EPicR.pull f.map (M.hrz w) = N.hrz w)
    (hd : C.dim = D.dim) {ξ ξ'} (hξ : EPicR.pull f.map ξ = ξ') (fee ψ j x) :
    bushel D (f.fee fee) ξ' ψ j x = bushel C fee ξ ψ j x := by
  simpa [bushel, hn.ne', hrz, hξ, ← ok.cl] using
    h.load hd (M.hrz x.1 + j • ξ - x.2 • M.cl fee) (fun g => ψ (g fee / a))

end

structure Crossing (P : Pattern S.Panel) (m₀ m : Brocade S) (A : Ordnance S)
    (d : Dial S σ) (u : S.Panel → σ → ℝ) (c₀ : m₀.Seal A.D) (c : m.Seal A.D)
    (n : ℕ+) : Prop where
  sound : P.Sound S.dim
  form : m.form = P.form m₀.form
  dial : d.Valid
  lifts : d.Lifts u
  cross {U} {X : A.Rig} {fee} :
    m.Prices c n U X fee →
    ∃ (Y : A.Rig) (b : X.Arrow Y),
      let Q := (A.alcove d).q Y
      ∃ a v : Q.E, m₀.Prices c₀ n U Y (Q.costs.eCost a) ∧
        Q.costs.eCost v = b.transplant.fee fee ∧ Knot Q P u n a v

namespace Crossing

variable {P : Pattern S.Panel} {m₀ m : Brocade S} {A : Ordnance S} {d : Dial S σ}
  {u : S.Panel → σ → ℝ} {c₀ : m₀.Seal A.D} {c : m.Seal A.D} {n : ℕ+}

/-- Unary transfer on an arbitrary paid ledger respecting desk relations. -/
lemma prize (h : Crossing P m₀ m A d u c₀ c n) (armed : A.Armed)
    {ν : A.D.Trace} {L : A.bunker.Ledger} (paid : L.Paid)
    (waxy : ∀ Y, ((A.alcove d).q Y).Waxy (L.crop Y))
    (priced : ∀ Y, m₀.Prize A c₀ n ν Y (L.crop Y)) (X) :
    m.Prize A c n ν X (L.crop X) := by
  intro U fee hm hU ls
  obtain ⟨Y, b, a, v, ha, hv, knot⟩ := h.cross hm
  have align : Aligned ((A.alcove d).q Y) u := fun i => congrArg Y.farm.hrz (h.lifts i)
  change basket (M := X.farm) (L.crop X) fee ls = _
  rw [← basket_transplant (f := b.transplant) (paid.preserves b.move) (armed.policy.positive X)
    (armed.policy.transfer b.move).toOK (armed.pull_hrz b), ← hv, h.form, mul_div_right_comm]
  refine knot.basket_price h.sound align (paid.honest Y) (waxy Y) (paid.dim Y) _ _ ?_ ls
  intro zs
  rw [← mul_div_right_comm]; exact priced Y ha hU zs

end Crossing
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
