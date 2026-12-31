module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Bazaar
public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.VaultDoor

/-!
# The summit purser

A coffer for every subunion of colors. Import alignment below concerns
articles present on a chosen original rig with the joint pricing
authorization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall Peak Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {F G J : Face} {σ : Summit t Ω}
  {f : Feather s F} {d : F → ℚ} {i : σ.F.I}
  {m : Brocade t.air.shape} {c : m.Seal σ.A.D} {n : ℕ+}


local notation "Q" => Mount.Q (σ.mount f d i)

structure PaidRun {A : Swatch σ.A.D.Stone}
    (run : Set A.Color → (Q).Coffer n) (y : G → ℝ) (r : ℝ) : Prop where
  split (s t : Set A.Color) : Disjoint s t →
    ((run (s ∪ t)).v = (run s).v + (run t).v ∧
      (run s).w = (run (s ∪ t)).w + (run t).v) ∧
      (Q).desk.apart (run s).v (run t).v
  paid (s : Set A.Color) : (Q).dir.cone.Le (r • (Q).desk.v (run s).v) ((Q).hor ((σ.mount f d i).inlet G y))
  nn : (Q).dir.cone.NN ((Q).hor ((σ.mount f d i).inlet G y))

variable {A : Swatch σ.A.D.Stone}

def Receipts (run : Set A.Color → (Q).Coffer n) (c : m.Seal σ.A.D) (b : Bool) (C : Crate t J) :=
  ∀ (u : σ.Deck b C.Y i) (h : (σ.mount f d i).IsRamp (σ.ramp f d C u))
    (U) (_mem : U ∈ A.coins) (k : C.Q.Coffer n),
    m.Prices c n U (σ.readmit b C.Y) k.price →
    (rampDesk h).depth k.v = (run (A.mark U)).v ∧
    (rampDesk h).depth k.w = (run (A.mark U)).w

lemma receipts (trade : m.Trade σ.A c n)
    {Z : σ.A.Rig} (B : m.Bazaar c n A Z) (v : Z.Dock (σ.X i))
    (run : Set A.Color → (Q).Coffer n) (paid : ∀ s, Loaded v (B.fee s) (run s))
    (b : Bool) (C : Crate t J) (r : (σ.readmit b C.Y).Arrow Z) :
    Receipts run c b C := by
  intro u h U mem k p
  exact (paid _).deposited h r k (B.align trade r p mem)

lemma purser (armed : σ.A.Armed) (trade : m.Trade σ.A c n)
    (coins : ∀ U ∈ A.coins, σ.A.D.Coin U)
    (C : Crate t G) (D : Crate t J)
    {y : G → ℝ} (hy : 0 ≤ y) {r : ℝ}
    (backs : t.air.shape.Backs m.aperture (t.air.arrange (f.cover G y)) r) (d : F → ℚ) :
    ∀ᶠ i in σ.F.bunker.skyfilter, (σ.mount f d i).Q.Healthy →
      ∃ run : Set A.Color → (σ.mount f d i).Q.Coffer n,
        PaidRun run y r ∧ Receipts run c false C ∧ Receipts run c true D := by
  obtain ⟨Z,⟨u⟩,⟨v⟩,⟨B⟩⟩ := trade.bazaar coins armed (σ.readmit false C.Y) (σ.readmit true D.Y)
  filter_upwards [σ.eventually_dock Z] with i w h
  obtain ⟨w⟩ := w
  have ok := dock_ok (u := w) armed.policy
  choose run l using fun s => exists_loaded h ok (trade.eff (B.prices s)) (trade.below (B.prices s))
  refine ⟨run, ⟨fun s t d => ⟨Loaded.add h (l _) (l _) (l _) (B.union trade d), ?_⟩, ?_, ?_⟩,
    receipts trade B w run l _ _ u, receipts trade B w run l _ _ v⟩
  · refine Loaded.apart ok (l _) (l _) (trade.eff (B.prices _)) (trade.eff (B.prices _))
      ?_
    have dis := trade.apart (B.prices _) (B.prices _) (A.canvas_disjoint d)
    apply Set.disjoint_left.mpr
    intro p p1 p2
    obtain ⟨q,rfl⟩ := (armed.policy.day Z).sees (trade.eff (B.prices s)) p1
    exact Set.disjoint_left.mp dis (show q ∈ Z.farm.supp (B.fee s) from p1) p2
  · intro s
    exact (l s).affordable h ok hy backs.1 (backs.fund (fun _ v => armed.width Z v) trade.pos
      (trade.fund (B.prices s)))
  · exact h.nn.mpr (h.hor_silver (Mount.inlet_nonneg _ hy))

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
