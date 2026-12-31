module

public import OAI.NumberTheory.Langlands.LatticeModifications.Decorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Coffer

/-!
# Two uniforms for a single market

After importing two dressed invoices, these properties concern
just one. Joint charge on actual imprints; syntactic-invoice backing;
alignment of feather directions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Peak Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

structure Wall.Counter.Coffer.Badge
    {R : Roster} {S : Shape R} {τ : Type} [Finite τ] {Q : Counter S τ} {n : ℕ+}
    (k : Q.Coffer n) (a : Regalia S.Panel)
    (u : S.Panel → τ → ℝ) (x : Q.desk.Script) : Prop where
  win : Q.desk.Formula x [k.v] (Q.npoly a u 0)
  other : Q.desk.Formula x [k.w] (Q.npoly a u 0 - Q.npoly a u k.v)

namespace Summit


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {F G J : Face}
  {m : Brocade t.air.shape}

structure Uniform (σ : Summit t Ω) (f : Feather s F) (c : m.Seal σ.A.D) (n : ℕ+)
    (a : Regalia t.air.shape.Panel) (b : Bool)
    (C : Crate t G) (u : t.air.shape.Panel → G → ℝ)
    (p : Invoice C.Q.dir) (U : p.I → Set σ.A.D.Stone) : Prop where
  eligible : p.Eligible
  badge (i) : i ∈ p.s → ∃ k : C.Q.Coffer n,
    k.Badge a u (p.script i) ∧ m.Prices c n (U i) (σ.readmit b C.Y) k.price
  lift (j) : t.air.arrange (f.cover G (u j)) = Regalia.kronecker j

variable {σ : Summit t Ω} {c : m.Seal σ.A.D} {n}
  {a : Regalia t.air.shape.Panel} {b : Bool}
  {f : Feather s F} {u : t.air.shape.Panel → G → ℝ}

lemma Uniform.matches {C : Crate t G} {D : Crate t J} {v p q U V b'}
    (h : σ.Uniform f c n a b C u p U) (k : σ.Uniform f c n a b' D v q V)
    (j) : f.cover G (u j) = f.cover J (v j) := by
  funext x
  obtain ⟨j',rfl⟩ := t.air.panel.surjective x
  exact congrFun ((h.lift j).trans (k.lift j).symm) j'

lemma Uniform.coin {C : Crate t G} {p U} (h : σ.Uniform f c n a b C u p U)
    (trade : m.Trade σ.A c n) (i) (hi : i ∈ p.s) : σ.A.D.Coin (U i) := by
  obtain ⟨_,_,pr⟩ := h.badge i hi
  exact trade.coin pr

variable {px : (G → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ} {X : t.D.Rig}

lemma width (fc : f.Shows (t.crate px X)) (x) :
    t.air.arrange (f.cover G x) = (t.dial px).width x := by
  change t.air.rows (f.horiz _) = _
  rw [t.dial_width,fc.hue]

lemma uniform {c' : m.Seal t.D.A.D} {φ p}
    (hp : m.Dresses (t.dial px) c' n a u φ X p)
    (port : ∀ U, m.Portable t.D.A (σ.view b) c' c n U)
    (fc : f.Shows (t.crate px X)) :
    ∃ U, σ.Uniform f c n a b (t.crate px X) u p U ∧
      ∀ d, (∑ i ∈ p.s, (U i).indicator (fun _ => p.weight i) (σ.A.D.etch d)) =
        φ (Plaque.Geo.Track.leg b d) := by
  obtain ⟨U,eq,h⟩ := hp.backing
  refine ⟨fun i => (σ.view b).project ⁻¹' U i, ⟨hp.eligible, ?_, fun j =>
    (width fc _).trans (hp.lifts j)⟩, fun d => ?_⟩
  · intro i hi
    obtain ⟨v,w,z,s,pr⟩ := h i hi
    exact ⟨⟨v,w,z.sum⟩,⟨s.win,s.other⟩,port _ pr⟩
  · rw [eq]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (U i).indicator (fun _ => p.weight i) ((σ.view b).project ((l.imprint σ.hΩ).etch d)) := rfl
      _ = _ := by rw [σ.leg]

end Summit
end OAI.NumberTheory.Langlands.LatticeModifications
