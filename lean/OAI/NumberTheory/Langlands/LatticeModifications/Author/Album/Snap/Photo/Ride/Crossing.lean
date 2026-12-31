module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Underwrite

/-!
# Horizontal crossing

Two snaps, where the second enlarges deck and records. Each snap
has its own fixed terrain; there is a jog and two fees agreeing
through it. An award bought in the first photo should be honored
through the second. We show the second follows the first photo's
markings; with live yaws this is the license-transfer criterion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album.Snap.Photo

variable {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}
  {border : Legend.Patch l}

variable {J : S.Jog}

structure Ride (p₀ : a.Photo) (p₁ : a'.Photo) (border : Legend.Patch l) (J : S.Jog)
    (c : p₀.legend.O.Fee) (d : p₁.legend.O.Fee) : Prop where
  here : p₀.Session border
  there : p₁.Session border
  src : p₀.legend.O.Valid c
  dst : p₁.legend.O.Valid d
  slot : p₀.j = p₁.j
  jog : J.Runs p₀.g a.t a'.t p₀.j
  face : p₀.g ⊆ p₁.g
  sub : a.d ⊆ a'.d
  grows : ∀ᶠ i in U.f, (a'.m i).Enlarges (a.m i)
  fees {Z} {x : a.t.venue.Pose Z} {y : a'.t.venue.Pose Z} :
    p₀.j ∈ Z → Terrain.Hashes (fun _ => J) x y →
      c (p₀.legend.loc x) = d (p₁.legend.loc y)

namespace Ride

open CategoryTheory.Langlands

variable {c : p₀.legend.O.Fee} {d : p₁.legend.O.Fee} (h : p₀.Ride p₁ border J c d)
include h

lemma path : Path p₀.g a.t a'.t (fun _ => J) {p₀.j} where
  src := h.here.fits
  tgt := h.there.fits.mono h.face
  slots := h.here.slots.ge
  runs _ hj := (Finset.mem_singleton.mp hj).symm ▸ h.jog

lemma ne : a.d.Nonempty := h.here.clear.choose_spec.1.booked.under.nonempty

lemma epoch : a'.d.epoch ≤ a.d.epoch :=
  h.there.clear.choose_spec.1.booked.under.valid.epoch_mono h.sub h.ne

lemma widens {T A} (ok : payOK p₀.g T A) : payOK p₁.g T A :=
  ⟨ok.subset, ok.face.trans h.face, by rw [ok.slots, h.here.slots, h.slot, h.there.slots]⟩

lemma copies (memo : x.Memo) :
    ∀ᶠ i in U.f, ∀ A ⊆ (a.d.tray i).badges,
      Copies (a.float (p₀.period.year i) a'.t A p₁.legend.loc) (p₁.vol (p₀.period.year i) A) := by
  have hi := h.here.clear.choose_spec.1.copies (M := p₁.legend.O.S)
    h.there.clear.choose_spec.1 memo h.grows a'.t
  exact hi.mono fun i eq A sub => (p₁.vol_eq _ _).symm ▸ eq A sub p₁.legend.loc

variable [LocalCore C] [SemTensor C] [TailTensor C] {dimmer : Finset ℕ → ℝ → ℝ}
  {fit : l.Quake → Prop} (bk : Backer b border dimmer fit)
include bk
variable [StarTensor C] [WindowTensor C] [SailKit]

lemma portable :
    ∀ᶠ i in U.f, ∀ A, p₀.period.ok i A → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      Portable (p₀.period.wallet i A) (r • c)
        (a.float (p₀.period.year i) a'.t A p₁.legend.loc) (r • d) := by
  obtain ⟨f, cl, _⟩ := h.here.clear
  filter_upwards [cl.episodes bk le_rfl h.ne, h.here.promises bk le_rfl h.ne,
    h.here.room bk a.d.epoch h.src] with i ep prom rm A ok r hr
  let : (p₀.period.year i).CI := ep.ci
  have z := (prom _ ok).fiscal.special.healthy
  have slots : A.slots = {p₀.j} := ok.slots.trans h.here.slots
  refine Bridge.portable (U := p₀.period.year i) (k := a.shooting.series) (s := p₁.legend.loc)
    bk.fill bk.echo h.path (bk.fitted cl.fits) ep.morning h.here.magic slots ok.face ok.subset
    (h.src.smul hr.1) ?_ z (rm A r hr)
  intro x y rel
  exact congrArg (r * ·) (h.fees (slots.symm ▸ Finset.mem_singleton_self _) rel)

theorem follows :
    p₁.period.Follows (p₀.period.marking c) d := by
  apply (h.there.bank bk).toGood.follows h.dst
  apply Period.Underwrites.down h.epoch
  filter_upwards [h.portable bk, h.copies bk.memo, (h.here.bank bk).toGood.redeems h.src,
    h.there.promises bk h.sub h.ne, h.there.room bk a.d.epoch h.dst] with
      i pay eq red prom room A n hn live E marked
  obtain ⟨ok, F, full, same⟩ := red A n hn E marked
  have hr : (n : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  have hF := (pay A ok _ hr).full full
  have hE := (eq A ok.subset).full same hF
  exact (promising_iff (prom A (h.widens ok)) (room A _ hr) live.weak).mpr hE

end Ride

end Album.Snap.Photo
end OAI.NumberTheory.Langlands.LatticeModifications.Author
