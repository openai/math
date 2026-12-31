module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stamp

/-!
# Fresh-test juice of a finite point family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

variable {j : ℕ} {M : Type} [Fintype M]
  {D : Daylight S} {T : I → Terrain l y} {g : Face} {a z : ℚ}

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma Morning.fresh {φ : Fleck (fun i => (T i).venue) j} (morning : Morning D U T g φ a) :
    ∀ᶠ i in U.f, ∀ {J : Type} (V : UFrame J),
      Morning D V (fun _ => T i) g (φ.reindex fun _ => i) a := by
  obtain ⟨p,s,o,n,x,K,R,⟨f,u,z,q⟩,c,t,r⟩ := morning
  filter_upwards [q,t] with i qi ti J V
  exact ⟨p,s,o,n,x,K,R,⟨f,u,z,.of_forall fun _ => qi⟩,c,.of_forall (fun _ => ti),r⟩

def juice (m : Actual B p) (T : I → Terrain l y)
    (φ : M → Fleck (fun i => (T i).venue) j) (z : ℚ) (e : I → ℝ)
    (i : I) (w : Sigils) : ℝ :=
  rk (Finset.univ.sup fun k => genRed (e i) (waxSeal m T (φ k) i z w)) /
    e i / (T i).unit B.gears w

def excess (m : Actual B p) (T : I → Terrain l y)
    (φ : M → Fleck (fun i => (T i).venue) j) (z : ℚ)
    (R : (S.clock.Pigment → ℝ) → ℝ) (e : I → ℝ)
    (i : I) (w : Sigils) :=
  max 0 (juice m T φ z e i w - R ((T i).sched.pigment w.forget))


lemma Permit.excess_fresh [Serre.Available.{0}] {c : Census}
    {φ : M → Fleck (fun i => (T i).venue) j}
    {R : (S.clock.Pigment → ℝ) → ℝ} {x : Qty} {e : I → ℝ}
    (P : Permit D c h) (fit : Terrain.Fitting U g T)
    (morn : ∀ k, Morning D U T g (φ k) a)
    (live : XP.Live g a x z) (pos : 0 < z)
    (ww : ∀ᶠ i in U.f, 1 ≤ e i)
    (ceil : ∀ᶠ i in U.f, Ceiling m.outpost T g φ a z R i)
    (f : Face) :
    ∀ᶠ i in U.f, FreshTest f g x 3 (excess m T φ z R e) i := by
  have apos : 0 < a := pos_of_mul_pos_left (pos.trans_le live.le)
    (Finset.sum_nonneg fun _ _ => live.white.nonneg _)
  filter_upwards [fit.fits,eventually_all.mpr (fun k => (morn k).fresh),ww,ceil]
    with i fit_i fresh wide ceiling J V d under _ _ A n t
  change Tendsto (fun j => excess m T φ z R e i (glyph d A j)) _ _
  apply tendsto_epoch d.epoch
  filter_upwards [t.load.receipts under.valid] with j r
  have ft := fit_i.mono r.on.face
  have l := r.live apos.le live
  have pay := ceiling r.on r.mild l
    (fun k _ => waxSeal m T (φ k) i z _) (fun k => by
      have pp := P.seal_pass (fresh k _) r.on r.mild ft
        (ft.legal.climate (.of_forall fun _ => rfl)) l pos
      unfold waxSeal at *
      exact pp) (e i) wide
  apply tendsto_order.mpr
  refine ⟨fun _ v => .of_forall fun _ => v.trans_le (le_max_left ..), ?_⟩
  intro u hu
  obtain ⟨ε,hε,eu⟩ := exists_between hu
  filter_upwards [r.paid,pay ε hε] with n hn le
  rw [hn, excess,juice,Badges.forget_withZoom]
  apply (max_lt_iff.mpr ⟨hu,lt_of_le_of_lt ?_ eu⟩)
  rw [sub_le_iff_le_add',div_le_iff₀ ((T i).unit_pos ..),
      div_le_iff₀ (zero_lt_one.trans_le wide), mul_comm _ (e i), ← mul_assoc]
  exact le

variable {R : (S.clock.Pigment → ℝ) → ℝ} {x : Qty} {e : I → ℝ}

omit [QLinear B.N] in
lemma excess_pull {J : Type} {φ : M → Fleck (fun i => (T i).venue) j}
    (r : J → I) (i w) :
    excess m T φ z R e (r i) w =
      excess m (T ∘ r) (fun k => (φ k).reindex r) z R (e ∘ r) i w := by
  unfold excess juice waxSeal
  rfl


namespace Stay
variable {v : Stay h.plate U y} {φ : M → Fleck (fun i => (v.T i).venue) j}
  {A A' : I → Tokens}

lemma excess_switch (cont : Continuous R)
    (u : Load v.d v.g x A) (u' : Load v.d v.g x A')
    (diff : Tendsto (fun i => juice m v.T φ z e i (v.letters A' i) -
      juice m v.T φ z e i (v.letters A i)) U.f (𝓝 0))
    (one : Tendsto (fun i => excess m v.T φ z R e i (v.letters A i)) U.f (𝓝 0)) :
    Tendsto (fun i => excess m v.T φ z R e i (v.letters A' i)) U.f (𝓝 0) := by
  have err := ((cont.tendsto _).comp (v.swatch u')).sub ((cont.tendsto _).comp (v.swatch u))
  rw [sub_self] at err
  have conv := tendsto_const_nhds (x := (0:ℝ)) |>.max (one.add (diff.sub err))
  rw [sub_zero,add_zero,max_self] at conv
  refine squeeze_zero (fun i => le_max_left ..) (fun i => max_le_max le_rfl ?_) conv
  dsimp only [Function.comp_apply,dye,excess]
  apply le_trans _ (add_le_add (le_max_right ..) le_rfl)
  exact le_of_eq (by ring)

end Stay
end OAI.NumberTheory.Langlands.LatticeModifications.KH
