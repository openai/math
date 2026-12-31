module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Retie

/-!
# Tying axes

Through endorsing payment. Uniform stakeholders are easy here: literally
the same capsules on both levels. We only need the conditions governing
packed capsules; no comparison of different packs is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof

open Supply Filter

variable {I J D ι : Type} {U : UFrame I} {B Y κ : I → Type}
  {M : Machine J}
  (w : Woof J U B)
  (e : Edict M D ι)
  (v : (i : I) → Edict (w.machine M i) (Y i) (κ i))

structure Echo (i : I) : Prop where
  st : (v i).st = w.station e.st i
  roles : (v i).roles = w.read e.roles i
  guard : (v i).guard = w.guard e.guard i

structure Net : Prop where
  echoes : ∀ᶠ i in U.f, w.Echo e v i
  weaving : ∃ P, w.Weaving P e.st e.roles

variable [AddCommGroup D] [∀ i, AddCommGroup (Y i)]
  (θ : ℚ →+ Entry J D)
  (η : (i : I) → ℚ →+ Entry (B i) (Y i))
  (a : Forge M)

def Ties : Prop :=
  w.Net e v →
  ∀ P, w.Weaving P e.st e.roles →
    ∀ t, ∃ x : a.Box,
      x.foot = a.footprint P t e.st.F ∧ a.Deploy θ e x ∧
      ∀ᶠ i in U.f, (w.forge a i).Deploy (η i) (v i) (w.capsule x i)

variable {w e v θ η a}
  {o : Office M D}
  {d : ∀ i, Duplex (w.lamp o.lamp i) D}
  {h : I → Heading D ι}

theorem ties
    (orders : Orders.LE (o.orders e.st e.st.Open e.head) e.toOrders)
    (relay : w.Relays e.st θ o.duo e.head d h)
    (axis : a.Axis e.st θ)
    (fixed : ∀ t, (θ t).year = fun _ => (θ t).width)
    (stocks : ∀ᶠ i in U.f, (w.forge a i).Stocks (v i).st (v i).guard)
    (ca : ∀ᶠ i in U.f, (w.forge a i).Candles (v i).st (d i) (h i) (w.ray θ i))
    (back : ∀ᶠ i in U.f, (w.forge a i).Backs (η i) (v i)) :
    w.Ties e v θ η a := by
  intro net P z t
  have T : w.Threaded e.st e.guard o.duo e.head θ a d h
      (fun i => (w.forge a i).Licensed (η i) (v i)) := by
    refine ⟨relay,axis,fixed,?_,?_,?_⟩
    · filter_upwards [net.echoes,stocks] with i b s using b.guard ▸ b.st ▸ s
    · filter_upwards [net.echoes,ca] with i b s using b.st ▸ s
    · filter_upwards [net.echoes,back] with i b f
      rw [← b.st, ← show (v i).st.U = w.inner i by rw [b.st]; rfl]
      exact fun _ => f.licenses
  obtain ⟨x,foot,r,c,g⟩ := T.tie z t
  refine ⟨x,foot,⟨r,axis,fun q hq b k => orders.motion _ _ (c.endorsed q hq b k)⟩,?_⟩
  filter_upwards [net.echoes,g,back] with i b k l
  refine ⟨?_,l.axis,k.2⟩
  rw [b.st,b.guard,b.roles]
  exact k.1

structure Array {σ : Type} {M : Machine J} (e : Edict M D ι)
    (θ : σ → ℚ →+ Entry J D) (f : σ → Forge M)
    (x : ∀ c, (f c).Box) : Prop where
  deploy (c) : (f c).Deploy (θ c) e (x c)
  disj : ∀ᶠ j in e.st.U.f,
    Pairwise fun c c' => Disjoint ((x c).foot j) ((x c').foot j)

theorem Net.array (z : w.Net e v) {σ : Type} [Finite σ]
    {θ : σ → ℚ →+ Entry J D}
    {η : (i : I) → σ → ℚ →+ Entry (B i) (Y i)}
    {f : σ → Forge M} (h : ∀ c, w.Ties e v (θ c) (fun i => η i c) (f c)) :
    ∃ x, Array e θ f x ∧
      ∀ᶠ i in U.f, Array (v i) (η i) (fun c => w.forge (f c) i) (fun c => w.capsule (x c) i) := by
  obtain ⟨n,g⟩ := Countable.exists_injective_nat σ
  obtain ⟨P,u⟩ := z.weaving
  choose x h1 h2 h3 using fun c => h c z P u (n c)
  have a : Array e θ f x := by
    refine ⟨h2,?_⟩
    filter_upwards [u.plan.inj] with j i
    intro c c' p
    rw [h1,h1]
    exact LoomPlan.disjoint_foot _ i (g.ne p) ..
  refine ⟨x,a,?_⟩
  filter_upwards [eventually_all.mpr h3,u.holds.iff.mp a.disj,z.echoes] with i d p b
  refine ⟨d,?_⟩
  rw [b.st]
  exact p

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
