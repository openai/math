module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Load
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Morning
import OAI.NumberTheory.Langlands.Settlement

/-!
# The blade on deck

Epoch microscope disclosure. Two tiers, narrow nested in wide,
sharing one fast marker.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rasp
open Supply PIT KH Filter Terrain
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I} {d : Deck U} {g : Face} {j : ℕ} {x y : Qty}
  {A W : I → Tokens} {n : I → Marker} {batch : ℕ}


/-- A typical epoch for the pair. -/
structure Blade (d : Deck U) (g : Face) (j : ℕ) (x y : Qty)
    (A W : I → Tokens) (i : I) : Prop where
  small : Receipt d g x A i
  big : Receipt d g y W i
  sub : (A i).pay ⊆ (W i).pay
  slots : (A i).pay.slots = {j}
  slots' : (W i).pay.slots = {j}
  fast : ∃ a ∈ (A i).pay, FastestChip (d.epoch.inn i) (W i).pay Badge.chip
    (fun t p => (lens (enlarger d p)).micro t) a

lemma blades (v : d.Valid) (s : g.slots = {j})
    (a : Tier d g batch x A n) (w : Tier d g batch y W n)
    (sub : ∀ᶠ i in U.f, A i ⊆ W i) :
    ∀ᶠ i in U.f, Blade d g j x y A W i := by
  filter_upwards [a.load.receipts v, w.load.receipts v, sub, a.marked,w.marked,
    w.plain,w.allowed.valid,v.race]
    with i ra rw sub ma mw plain hv race
  have sa := (slots_width ra.on.face (ra.white a.white)).trans s
  have sw := (slots_width rw.on.face (rw.white w.white)).trans s
  have jm : j ∈ (n i).slots := by simp [ma.2.trans s]
  refine ⟨ra,rw,Tokens.pay_mono sub,sa,sw,_,(ma.1.pay jm).1,
    (mw.1.pay jm).1, fun t ht ne => ?_⟩
  have e : t.slot = j := by
    have : t.slot ∈ (W i).pay.slots := Finset.mem_image_of_mem _ ht
    simpa [sw] using this
  have b := plain.badges (v.tray_names i) hv
  exact (race.lags (b ht) (b (mw.1.pay jm).1)).mp ((mw.1.pay jm).2 t ht e ne)

abbrev lot (d : Deck U) (A : I → Tokens) (i p : I) :=
  (A i).pay.withZoom (enlarger d p)

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p} {D : Daylight S}
  {h : ℕ → S.QuakeShape} {T : I → Terrain l h}
  {φ : Fleck (fun i => (T i).venue) j}

abbrev Stamp (o : Outpost B) (S : FieldSetup F) (I : Type) :=
  I → ∀ w, o.Cuts S w

omit [VelocityKit] in
lemma unroll (u : Cut (S := S) (o := o) d A) :
    ∃ k : Stamp o S I, u = fun p => k p (glyph d A p) := by
  classical
  refine ⟨fun p w => if e : glyph d A p = w then e ▸ u p else ⊥,?_⟩
  simp

abbrev Seat (f : Filter I) (φ : Fleck (fun i => (T i).venue) j)
    (b : ℝ) (w : I → Sigils) (k : Stamp o S I) :=
  Query.Pass f
    (fun p => wax o (T p) φ.blot (φ.center p) b (w p))
    (fun p => k p (w p))

lemma Seat.move {f} {w w' : I → Sigils} {k : Stamp o S I} {b}
    (h : Seat f φ b w k) (e : w =ᶠ[f] w') : Seat f φ b w' k := by
  intro n
  filter_upwards [h n,e] with p hp e
  rwa [← e]

lemma earnings {a b : ℚ}
    (bl : ∀ᶠ i in U.f, Blade d g j x y A W i)
    (m : Morning D U T g φ a) (live : XP.Live g a x b) (pos : 0 < b)
    (fit : Fitting U g T)
    (L : I → ∀ s t, o.Cuts S s → o.Cuts S t → ℝ)
    (earn : ∀ i t z, Blade d g j x y A W i →
      D.Morn (d.epoch.inn i) T t (enlarger d) (A i).pay φ z →
      (b : ℝ) ∈ Set.Ioo 0 z → Terrain.Fits (A i).pay.face t →
      (land T t (enlarger d)).Valid (d.epoch.inn i) (W i).pay →
      ∀ k k',
      Seat (d.epoch.inn i).f φ b (lot d A i) k →
      Seat (d.epoch.inn i).f φ b (lot d W i) k' →
      Tendsto (fun p => L p (lot d A i p) (lot d W i p) (k p _) (k' p _))
        (d.epoch.inn i).f (𝓝 0))
    {u v} (small : WaxYears (o := o) d T φ b (w := glyph d A) u)
    (big : WaxYears (o := o) d T φ b (w := glyph d W) v) :
    Tendsto (fun p => L p _ _ (u p) (v p)) U.f (𝓝 0) := by
  obtain ⟨k,rfl⟩ := unroll u
  obtain ⟨k',rfl⟩ := unroll v
  apply tendsto_def.mpr
  intro s hs
  apply d.epoch.eventually_iff.mpr
  filter_upwards [bl, m.epoch d.epoch, fit.epoch d.epoch, small,big] with i r h f sm bg
  obtain ⟨t,ft,c⟩ := f.limit
  obtain ⟨z,e,morn⟩ :=
    h.morn r.small.on r.small.mild (c.mono r.small.on.face) (r.small.live m.pos.le live)
  have paid : glyph d A =ᶠ[(d.epoch.inn i).f] lot d A i := r.small.paid
  have paid' : glyph d W =ᶠ[(d.epoch.inn i).f] lot d W i := r.big.paid
  have t₀ := earn i t z r morn ⟨Rat.cast_pos.mpr pos,e⟩ (ft.mono r.small.on.face)
    (c.valid r.big.on) k k' (Seat.move sm paid) (Seat.move bg paid')
  filter_upwards [t₀.eventually (p := (· ∈ s)) hs, paid, paid'] with p hp ep ep'
  rwa [ep, ep']


omit [GenericKit] [VelocityKit] in
lemma conditions
    (bl : ∀ᶠ i in U.f, Blade d g j x y A W i)
    (P : I → Sigils → Sigils → Prop)
    (rows : ∀ i, Blade d g j x y A W i →
      ∀ᶠ p in (d.epoch.inn i).f, P p (lot d A i p) (lot d W i p)) :
    ∀ᶠ p in U.f, P p (glyph d A p) (glyph d W p) := by
  apply d.epoch.eventually_iff.mpr
  filter_upwards [bl] with i r
  filter_upwards [rows i r,r.small.paid,r.big.paid] with p hp e e'
  rwa [e,e']

end OAI.NumberTheory.Langlands.LatticeModifications.Rasp
