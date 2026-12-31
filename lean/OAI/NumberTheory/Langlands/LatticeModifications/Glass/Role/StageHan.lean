module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.GridHan

/-!
# Station royalty bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Han Crystal

variable {X : Role U r} {b : Audio f C P v} {k : ℕ} {N : Stand r.v {k}} {a : Badge}
  {z : Depth S {k}} {m g h H δ : ℝ}

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] in
private lemma snug_le {s x jobs D} {D' : (X.aerial b).Pic v}
    (hit : X.snug b s x jobs h) (shows : ((X.aerial b).sound v).Shows x D')
    (sold : X.Sold b s jobs h D) :
    D ≤ D' :=
  sold.le (Capsule.Snug.paid hit _ shows)

lemma stageHan [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)
    (stall : X.Stall N) (w : Tempo r U (N.atSlot (one k)) X.A a)
    (rich : X.Rich b N)
    (hz : z ∈ N.cone) (low : ∀ i, m ≤ z i) (mp : 0 < m)
    (cost : g ≤ H) (pos : 0 < h) (buffer : h < H)
    (n : ℕ) (hd : 0 < δ) :
    royalty n (Fintype.card (S.Pegboard {k})) δ
      (fun t => gap (X.board b N (Pi.single a t) z h) (X.board b N 0 z g))
      ≤ X.rate * N.area * (H / m) ^ Fintype.card (S.Pegboard {k}) * (H - g) := by
  let visit := stall.visit
  have hx := only_cone.mpr hz
  have hp := pos.trans buffer
  have lags : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin n,
      Nonempty (ClarionLag (Fintype.card S.clock.Osc) η m (score δ i) h H
        (H / m / score δ i)) := by
    refine eventually_all.mpr (fun i => ?_)
    have hi := score_pos hd i
    exact eventually_lag _ mp hi pos buffer (by gcongr)
  obtain ⟨η, lag, rise⟩ := (lags.and (tiny_rise (Plinth.goodCone _) hx)).exists
  obtain ⟨G, live⟩ := get_live (pier.studio U r) visit.good (.of_forall v.width_pos) rise
  obtain ⟨T⟩ := get_kiosk pier.ahead X.valid visit.good w.fast
    (.of_forall v.width_pos) hx live.root

  obtain ⟨o, useGem⟩ := X.pearls 0 pier.gems visit.active

  have e : X.jobs v N z = (N.atSlot (one k)).jobs r X.A v.width (only z) := by
    unfold jobs
    conv_lhs => rw [← stand_only N]
    exact Plinth.stand_jobs _ _ _ visit.mem _ _
  have area : N.area = (N.atSlot (one k)).area := by
    conv_lhs => rw [← stand_only N, Plinth.stand_area]
  obtain ⟨j⟩ := useGem b
  have wz := N.goodCone.toWing hz
  have sold := rich.sold wz
  rw [e] at sold
  have card : Fintype.card (S.Pegboard {k}) = Fintype.card S.clock.Osc := by
    rw [Fintype.card_prod, Fintype.card_unique, one_mul]
  rw [area, card]
  refine royalty_mesh (l := U.f) (stride := stride r a) n (X.board b N 0 z g)
    (fun t => X.board b N (Pi.single a t) z h)
    (gridBuy visit.slots T j H) hd _ _ _ ?_ ?_ ?_
  · exact GoodTeeth.obtain_good w (div_pos (div_pos hp mp) (scale_pos n hd)).le
  · intro q x size
    have fee := sub_nonneg.mpr cost
    have slide := ((rich.track wz 0).slide H fee).le
    rw [sub_sub_cancel] at slide
    have bill := gridCost visit.slots T j w hp.le size (sold 0 H) slide fee
    rwa [show X.factor 0 = 1 by simp [factor], mul_one] at bill
  · intro i hi q size s g c shape tile
    obtain ⟨move⟩ := lag ⟨i, hi⟩
    refine le_trans ?_ (gridTile visit.slots T j w hp.le size shape tile)
    have hit := clarion_snug j T pier.ends pier.ok visit w live (zero_add _).symm size
      (fun i => low (one k, i)) move
    exact snug_le hit (gridShows visit.slots T j w hp.le size) (sold _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
