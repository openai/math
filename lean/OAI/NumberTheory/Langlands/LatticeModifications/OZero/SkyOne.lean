module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.SkyCoin
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Rapids
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.SkyJoin
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Top
import OAI.NumberTheory.Langlands.LatticeModifications.Market

/-!
# Wide-hour sky forms as array earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape} [Serre.Available.{0}]
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges} {q : Gears} {v : Viewport U}
  {h : ∀ i, (T i).venue.Pose A.slots → ℝ}

variable [U.CI]

theorem earns_iff_of_forms (one : ∀ i, v.width i = 1)
    (hc : (globe D T t q A z).Valid U) (a : Coin D T t q A z v)
    (g : U.Sky ((Terrain.land T t z).poses A) → ℝ)
    (lim : ∀ x, Tendsto (fun z => h z.1 z.2) x.f (nhds (g x)))
    (bounded : Capped U T A v.W h)
    (form : ((globe D T t q A z).book hc v).book.surface.Forms
      a ((Terrain.land T t z).Home U A) g) (x) :
    Earns U D T q A z v.W h x ↔ ((globe D T t q A z).sound v).Shows x a := by
  let r := Terrain.land T t z
  let c := globe D T t q A z
  let B := c.book hc v
  let p := bankBids .double U D T q (fun i => A.withZoom (z i)) v.W h
  have mir : p.Mirrors (fun i => aid _) B (fun z => h z.1 z.2) := by
    obtain ⟨H, _, hH⟩ := bounded
    refine ⟨fun _ => (Mor.IsIso.aid _).monic, ?_, ?_, ?_,
      ⟨H, hH.mono fun _ hi x => (hi x).2⟩⟩
    · intro i
      change v.width i * c.unit i = _
      rw [one, one_mul]
      exact Terrain.cap_unit (fun _ => D) z T t q A i
    · intro i x
      change c.mass i / c.unit i = _
      exact congrArg₂ _ (Terrain.cap_mass ..) (Terrain.cap_unit ..)
    · filter_upwards [hH] with i hi x
      rw [Mor.aid_push]
      change bid .. = genTail _ (v.width i * _) _
      erw [one, one_mul, bid_tail _ _ _ _ (hi x).1]
      rfl
  have dom : p.domain = r.Home U A := by
    change p.domain = Bank.double.domain r A U
    exact Set.iUnion_congr fun n => congrArg _ (Set.ext fun y => (mem_tier ..).symm)
  refine envelope_of_lub (p := p) ZPay.bank_consolidated ⟨(0 : ℕ)⟩ mir.scale a ?_ x
  intro b x sh
  refine form.le_iff.trans ?_
  change B.book.surface.Covers b (r.Home U A) g ↔ _
  rw [← dom]
  apply mir.covers fun x _ => lim x
  exact sh.congr (.of_forall fun _ => (Mor.aid_push _).symm)

variable [LocalCore C] [SemTensor C] [TailTensor C]
  [StarTensor C] [WindowTensor C]
  {π : Legend.Patch l} {Z : Finset ℕ} {ι : Type} {L : Legend l y Z ι}
  {H : Fleet R p}

/-- Sky earnings at this Valid fee. -/
theorem shines (bd : Ingress.Border π H) (endorsed : H.has D)
    (units : q = H.gears S.chassis) (desk : (Terrain.land T t z).Valid U A)
    (one : ∀ i, v.width i = 1) (hc : (globe D T t q A z).Valid U)
    (a : Coin D T t q A z v)
    (slots : Z = A.slots) (op : π.OpenAt L t.venue)
    {b} (valid : L.O.Valid b)
    (form : ((globe D T t q A z).book hc v).book.surface.Forms
      a ((Terrain.land T t z).Home U A)
      (fun x => limUnder x.f fun e => b (L.loc e.2))) :
    Shines D T t q A z v (fun _ x => b (L.loc x)) a := by
  subst q
  let q := H.gears S.chassis
  let h := fun i (x : (T i).venue.Pose A.slots) => b (L.loc x)
  obtain ⟨B,-,hb⟩ := op.honest.sound.bounded valid.mem
  have hw : ∀ᶠ i in U.f, B ≤ v.W i := by simpa only [one, one_mul] using v.wide B
  have cap : Capped U T A v.W h :=
    ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),
      hw.mono fun _ hi x => ⟨(hb _).trans hi, (hb _).trans (le_max_left ..)⟩⟩
  have ee : ∀ x, Earns U D T q A z v.W h x ↔
      ((globe D T t q A z).sound v).Shows x a := by
    refine earns_iff_of_forms one hc a _ ?_ cap form
    intro x
    let w := fun e : (Σ i, (Terrain.land T t z).poses A i) => h e.1 e.2
    have hw' : ∀ᶠ z in x.f, w z ∈ Set.Icc 0 B :=
      .of_forall fun _ => ⟨valid.nonneg op.honest.no_credit _, hb _⟩
    obtain ⟨r,-,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (x.ultra.map w)
      (le_principal_iff.mpr hw')
    have hr' : Tendsto w x.f (nhds r) := hr
    change Tendsto w x.f (nhds (limUnder x.f w))
    rw [hr'.limUnder_eq]
    exact hr'
  obtain ⟨x,sh⟩ := ((globe D T t q A z).sound v).exists_shows a
  refine ⟨⟨cap, bd.still desk slots op.ok valid.mem, x, ?_⟩, ee⟩
  exact bd.ripple endorsed desk slots op valid
    (hw.mono fun _ hi => ⟨hi, fun _ => hb _⟩) ((ee x).mpr sh)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
