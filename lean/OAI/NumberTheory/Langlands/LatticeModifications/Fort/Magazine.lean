module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Sale

/-!
# An entire magazine on one static palette

Fix a diadem, crown and currency. Have a *static* ribbon which always
pays the coupon at any number of multiples, and clearance on the colors.
Then shots are qualified simply through price and lag. And one can
repeat the year.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

structure Magazine (g : Rise l Unit) where
  D : Diadem g
  k : Crown D
  money : Brocade (g.shape g.base)
  cachet : money.Seal D.A.D
  lot : Set D.A.D.Stone

namespace Magazine

variable (M : Magazine g)

abbrev Yaw (X : M.D.Rig) := (Costs.standard X.farm.param).ν → ℚ

def Prices (n : ℕ+) (X : M.D.Rig) (v : M.Yaw X) :=
  M.money.Prices M.cachet n M.lot X ((Costs.standard X.farm.param).cost (Lab.qr v))

structure Fire where
  J : UFrame ℕ
  ε : ℕ → ℚ
  X : ℕ → M.D.Rig
  v : ∀ i, M.Yaw (X i)

variable {M}

abbrev Fire.salvo (R : M.Fire) (a A : ℚ) : Salvo g :=
  ⟨R.J, fun i => ⟨M.D, M.k, R.X i, R.v i⟩, R.ε, a, A⟩

structure Fire.Loaded (R : M.Fire) (W : ℝ) : Prop where
  nonneg (i) : 0 ≤ R.ε i
  limit : Tendsto R.ε R.J.f (𝓝 0)
  buy (i) : ∃ n, M.Prices n (R.X i) (R.v i) ∧ W ≤ (R.ε i : ℝ) * (n * M.D.A.depth)

lemma Fire.Loaded.converges {R : M.Fire} {W} (h : R.Loaded W)
    {a A} (pos : 0 < a) (lt : a < A) :
    (R.salvo a A).Converges :=
  ⟨pos, lt, h.nonneg, h.limit⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [Wires.ExtensionKit.{0,0}] {B : Backdrop} {m : Actual B p}

/-- Up to aperture A; no activation hypotheses involving lamp writing. -/
structure Stocked (M : Magazine g) (D : Daylight S) (c : Census)
    {y} (t : Terrain l y) (G : Face) (z : g.Tags) (r : KH.Ribbon m.outpost S) (A : ℚ) : Prop where
  accept : c.accept M.k
  fits : M.D.Fits z
  region : Region g t G A M.money.aperture
  trade (n) : M.money.Trade M.D.A M.cachet n
  site (n : ℕ+) :
    ∃ s : KH.Site M.k.province,
      s.e = M.k.coupon M.money M.cachet n M.lot ∧ s.D = n * M.D.A.depth ∧
      ∀ {I : Type} {U : UFrame I} {d : Deck U} {f},
        t.Fits f → d.Under f → d.Covers G → ∀ v ∈ Set.Ioc 0 A,
        KH.Vested D (c.emblem l) d (fun _ => t) f G v s (fun _ => r)

variable [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {H : Fleet B.rates p} {h : m.Warranty s l H}
  {I : Type} {U : UFrame I} {b : Album h.tape U}
  {D : Daylight S} {c : Census}
  {x : b.Snap} {z : g.Tags} {G : Face} {r : KH.Ribbon m.outpost S}
  {A a : ℚ}
  (st : M.Stocked D c x.t G z r A)
  {R : M.Fire} (load : R.Loaded b.W)

include st load

lemma Stocked.sales (cover : x.d.Covers G) (a) {u} (hu : u ∈ Set.Ioc 0 A) :
    Sales D c x (fun _ => r) G z (R.salvo a u) := by
  intro i
  obtain ⟨n,price,reserve⟩ := load.buy i
  obtain ⟨site,fee,depth,vest⟩ := st.site n
  refine ⟨st.accept, st.fits, _, _, n, M.lot, site, ?_, st.trade n, price,
    fun _ hf => vest hf.fits hf.under cover u hu, fee, ?_⟩
  · intro j hj v hv
    exact st.region j hj v ⟨hv.1, hv.2.trans (Rat.cast_le.mpr hu.2)⟩
  · rw [depth]
    exact reserve

variable {j : ℕ} {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}
  (L : Fortified D c h) (eq : b.H = H) (placed : Positioned g x z G j sh)

include L eq placed

lemma Stocked.lit (ha : a ∈ Set.Ioc 0 A) :
    Lit x (fun _ => r) G a :=
  let ⟨_,h,k⟩ := exists_between ha.1
  ((L.serves _ eq placed).2 _ (load.converges h k) (st.sales load placed.covers _ ha)).1

lemma Stocked.stock (pos : 0 < a) (lt : a < A) :
    Stock ((R.salvo a A).pawn x z G j (narrow b (fun _ => r)) sh)
      b.run.buttons (fun _ => S.clock.totalDim) :=
  L.stock eq placed (load.converges pos lt)
    (st.sales load placed.covers _ ⟨pos.trans lt, le_rfl⟩)

lemma Stocked.fitsPawn (pos : 0 < a) (lt : a < A) (ci : R.J.CI) :
    ((R.salvo a A).pawn x z G j (narrow b (fun _ => r)) sh).Fits
      b.run.buttons (fun _ => S.clock.totalDim) :=
  L.fits eq placed (load.converges pos lt)
    (st.sales load placed.covers _ ⟨pos.trans lt, le_rfl⟩) ci
    (st.lit load L eq placed ⟨pos,lt.le⟩)
    (Stocked.lit (x := echo R.J x) st load L eq (placed.copied R.J) ⟨pos,lt.le⟩)

end Magazine
end OAI.NumberTheory.Langlands.LatticeModifications.Fort
