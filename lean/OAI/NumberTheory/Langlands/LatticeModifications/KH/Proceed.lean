module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Sticker
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Freight

/-!
# Repaying capture debts
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Epic Mirror Supply Custodian Spark Filter
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

def proceed (o : Outpost B) {g : Gear} {b : Book g.N Badge}
    {z : Badge → ℕ} (k : Spark S o.vox z g b)
    (A : Badges) (X : o.Cuts S (A.withZoom z)) : g.c.Cut (b.v A) :=
  (g.c.ev.map (k.send A)).push ((k.stamp A).red X)

variable [Serre.Available.{0}]
  {g : I → Gear} {b : Books g}
  {T : I → Terrain l y} {t : Terrain l y} {z : I → Badge → ℕ}
  {R : Province l} {j : ℕ}

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] in
private lemma viewport [U.CI] (w : I → ℝ) :
    ∃ v : Viewport U, (∀ i, v.width i = 1) ∧ ∀ i, w i ≤ v.W i := by
  obtain ⟨b,hb⟩ := UFrame.CI.exists_tendsto U
  refine ⟨⟨fun _ => 1,fun _ => zero_lt_one, fun i => max (w i) (max 1 (b i)),
    fun _ => by positivity, fun H => ?_⟩,fun _ => rfl,fun _ => le_max_left ..⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hb).eventually (eventually_ge_atTop H)]
    with i h
  rw [one_mul]
  exact h.trans ((le_max_right ..).trans (le_max_right ..))

lemma return_debt (k : ∀ i, Spark S o.vox (z i) (g i) (b i))
    {A : Badges} (Y : ∀ i, o.Cuts S (A.withZoom (z i))) (a : R.O.Fee)
    (q : Fuel) (eq : q.gears = B.gears) (s : Shelves g) {δ ε : ℝ}
    (hd : 0 ≤ δ) (he : δ < ε)
    (valid : (Terrain.cap o T t z A).Valid U)
    (owed : ∀ v, (∀ i, v.width i = 1) → debt R j valid v a Y ≤ ENNReal.ofReal δ) :
    let p := wallet k U T q (R.legend y j) A
    p.crate.Healthy → p.crate.Room a →
    ∀ᶠ i in U.f,
      gap (proceed o (k i) A (Y i)) (p.sticker s a i) / p.crate.cash i < ε := by
  obtain ⟨d,qs⟩ := q
  change qs = B.gears at eq
  subst qs
  intro p ok room


  have full : p.Full a (p.sticker s a) ∨ p.sticker s a = ⊤ := by
    unfold Register.sticker
    split
    · rename_i h
      exact .inl h.choose_spec.2
    · exact .inr rfl
  rcases full with full | top
  swap
  · refine .of_forall fun i => ?_
    rw [top, Pi.top_apply, gap_eq_zero.mpr le_top, zero_div]
    exact hd.trans_lt he
  have := ok.ci
  obtain ⟨v,w,e⟩ := viewport (U := U) (fun i => (g i).c.W)
  let site : ∀ i, (T i).poses A → R.O.S := fun _ => R.loc j
  let l := (Terrain.land T t z).store A site
  have fit : l.Fits g v := .of_forall fun i => ⟨e i,w i⟩
  have charge : l.Charges (U := U) a (fun x => limUnder x.f (l.fare a)) := by
    obtain ⟨pos,c,-,le⟩ := room
    intro x _
    let b : _ → Set.Icc 0 c := fun e => ⟨l.fare a e,pos _,le _⟩
    have t : Tendsto (l.fare a) x.f (𝓝 (x.read b).val) :=
      (continuous_subtype_val.tendsto _).comp (x.tendsto_read b)
    dsimp only
    rwa [t.limUnder_eq]

  let m := ship k T t ⟨d,B.gears⟩ A
  have eq : m.crate l U = p.crate := ship_crate _ _ _ _ _ _ _
  unfold Register.Full at full
  rw [← eq] at ok room full ⊢
  have r := Shipment.receipt fit valid ok room charge full Y (owed v w) hd he
  filter_upwards [r] with i hi
  rw [proceed,Mor.gap_gc]
  exact hi


end OAI.NumberTheory.Langlands.LatticeModifications.KH
