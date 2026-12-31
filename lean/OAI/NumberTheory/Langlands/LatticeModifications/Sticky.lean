module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable

/-! Floor stability for Aura deadlines. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open LongBridge Pillar

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Eagle.Valid.via_valid (v : e.Valid) (d : Bool)
    {f} (hf : e.P.O.Valid f) : e.O.Valid (e.via d f) :=
  (v.usable.road d 0 0 (fun _ _ => ⟨le_rfl,le_rfl⟩)).valid hf

lemma sticky_base (st : Q.Stable) (b : Q.Basic) (d) {f} (hf : e.P.O.Valid f)
    (k x y) :
    let P := base r (dial Q) Q.screen (e.toll d f) k
    Squeeze r x y P P := by
  cases k
  · exact st.toll d hf x y
  · exact st.toll d (hf.shift (b.good d).sound b.imprint.pos.le) x y

lemma sticky_deadlines (st : Q.Stable) (b : Q.Basic) (d) {f} (hf : e.P.O.Valid f)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ n in atTop, ∀ K k x y,
      let P := deadlines Q d f n K j k
      Squeeze r x y P P := by
  have hf' := hf.shift (b.good d).sound b.imprint.pos.le
  have t : Tendsto (fun n : ℕ => (n,j)) atTop (atTop ×ˢ 𝓝 j) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [t.eventually (st.coupon hj _ (b.eagle.via_valid d hf)),
    t.eventually (st.coupon hj _ (b.eagle.via_valid d hf'))] with n h h' K k x y
  cases k
  · exact h K x y
  · exact h' K x y

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
