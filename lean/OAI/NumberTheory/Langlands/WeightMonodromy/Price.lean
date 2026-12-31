module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MeterAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceAPI

/-!
# Pricing echoes

Consequences of the interfaces Echo.API, Echo.MeterAPI, MT.PriceAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN MT Filter

variable {R : Type} [AddCommGroup R] {B : Bank}
variable {Q : Type} [AddCommGroup Q] [Finite Q]
variable {S : Set ℕ} {f : Ω → R} {δ : ℝ}

namespace Echo

variable {G : Geo finiteKit} [API G]

lemma fee_bot (δ : ℝ) : fee (⊥ : Echo G R) δ = 0 := by
  simp [fee, len_bot, sq_bot]

lemma Rep.cap_eq {P : Echo G R} {p : R →+ Q} {e} (r : P.Rep p e)
    (δ : ℝ) : cap δ e = P.fee δ := by
  rw [cap, cost, fee, r.details.lon_eq, r.details.sq_eq]

end Echo

namespace MT

variable [Echo.MeterAPI B] {P P' : Echo B.geo R}

lemma Model.ear_uses {m : Model B} (hf : Uses S f) :
    m.Ear P f ↔ m.Has (P.ask f) :=
  ⟨Model.Ear.has, fun h => ⟨Echo.MeterAPI.low m hf, h⟩⟩

lemma UsesCtx.ear (hf : Uses S f) :
    UsesCtx S (fun m : Model B => m.Ear P f) :=
  (UsesCtx.read (r := P.display.e) (B := B) (hf.map P.display.map)).congr fun _ =>
    (Model.ear_uses hf).symm

variable [Echo.API B.geo] [PriceAPI B] {C D : Ctx B} {T : Set ℕ}

/-- Upgrade an echo and pay the capacity increment. -/
lemma price_upgrade (hδ : 0 ≤ δ) (hC : UsesCtx S C) (hf : Uses T f) (le : P ≤ P')
    (earlier : ∀ m, C m → m.Ear P f) (h : ∀ m, C m → m.Ear P' f → D m) :
    price δ D ≤ price δ C + (P'.fee δ - P.fee δ) := by
  have r' := P'.display_rep
  have r := (r'.fits.down le).rep
  rw [← r'.cap_eq, ← r.cap_eq]
  exact PriceAPI.promote hδ hC r.pos ((r.details.le_iff r').mp le) (hf.map P'.display.map)
    (fun m hc => (earlier m hc).read r)
    (fun m hc he => h m hc ((Model.ear_rep r' (earlier m hc).low).mpr he))

lemma price_buy (hδ : 0 ≤ δ) (hC : UsesCtx S C) (hf : Uses T f)
    (h : ∀ m, C m → m.Ear P f → D m) :
    price δ D ≤ price δ C + P.fee δ := by
  simpa only [Echo.fee_bot, sub_zero] using price_upgrade hδ hC hf bot_le
    (fun m _ => Model.ear_bot.mpr (Echo.MeterAPI.low m hf)) h

variable {s : Cut} {h : ℝ} {p : R →+ Q}

/-- Fee of freshly reading a lit echo. It suffices for the echo to fit a
finite quotient; use the leaf there with any supported lift. -/
lemma price_fresh_echo (hδ : 0 ≤ δ)
    (l : Echo.Lit B P s h) (fit : P.Fits p)
    (hf : Uses T f) (i : ℕ) (e : ∀ w, p (f w) = leaf i s Q w) :
    price δ (fun m : Model B => m.Ear P f) = P.fee δ := by
  have r := fit.rep
  have eq : (fun m : Model B => m.Ear P f) =
      (fun m => m.Read (P.view p) (leaf i s Q)) := by
    funext m
    rw [Model.ear_rep r (Echo.MeterAPI.low m hf), funext e]
  rw [eq]
  apply PriceAPI.fresh hδ i l.meas r.pos
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let L := Echo.lamp B p sᶜ t
  have a : L.Rep p _ := (Echo.lamp_facts B p l.meas.compl ht).rep fit.surj
  have b := (fit.sup a.fits).rep
  refine ⟨_, (r.details.le_iff b).mp le_sup_left,
    (a.details.le_iff b).mp le_sup_right, ?_, ?_⟩
  · intro w hw hw'
    have c : (Echo.test p w).Rep p w := ⟨fit.surj,Echo.API.em_trans r.pos hw,rfl⟩
    exact (b.details.le_iff c).mp (sup_le ((r.details.le_iff c).mpr hw)
      ((a.details.le_iff c).mpr hw'))
  · have z := l.facts.disjoint (Echo.lit_lamp B p l.meas.compl ht)
      (by rw [compl_compl]) δ
    change (P ⊔ L).fee δ = _ at z
    rw [b.cap_eq,a.cap_eq,z]
    exact add_sub_cancel_right ..

end MT
end OAI.NumberTheory.Langlands.WeightMonodromy
