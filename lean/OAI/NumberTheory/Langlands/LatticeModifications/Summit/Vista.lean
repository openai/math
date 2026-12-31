module

public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
import OAI.NumberTheory.Langlands.LatticeModifications.Oath

/-!
# The summit's economic properties
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

private lemma rows_eq (t : EaglePath s) (x) :
    t.air.rows (S.clock.bleed x) =
      t.rise.width t.rise.base (t.rise.sumPair (t.rise.split (t.rise.one x))) :=
  funext fun j => (t.rise.sumPair_split (t.rise.one x) ((),t.air.panel j)).symm

variable {σ : Summit t Ω}
namespace Sound

variable (h : σ.Sound) (k : Crown t.D)
include h

lemma band (x) (hx : k.province.O.wide x) : s.band (S.clock.bleed x) := by
  rw [← t.air.valid_rows, rows_eq]
  exact Rise.Bright.valid h.valid.ordinary hx

set_option backward.isDefEq.respectTransparency.types false in
lemma glow (Y : k.B.I) (x) :
    (k.estate t.rise.one).L Y x = Y.val.farm.hrz (t.air.rows (S.clock.bleed x)) := by
  obtain ⟨Y,g⟩ := Y
  rw [rows_eq]
  refine (k.estate_L _ Y g x).trans ?_
  rw [Crown.price, Rise.Dye.price_def,(k.valid Y g).zero h.valid.ordinary,
    LinearMap.zero_apply,map_zero,add_zero]

variable [Bunker.EstateAPI l.ground]

lemma usable {ν} (a : σ.A.D.Average ν) : (σ.eagle k).Usable (σ.sale ν) where
  sound := h.policy.sound (h.paid a.toBalanced)
  tucked := h.policy.tucked _
  free := by
    apply Bunker.Estate.free_of_horizontal (E := σ.estate) (D := σ.L ν)
    intro x hw
    obtain ⟨i⟩ := h.policy.inhabited
    exact ⟨i,(h.height i).weak hw⟩
  mix := h.policy.mixable (h.paid a.toBalanced)
  road b f g stock := by
    have hi := σ.channel_good b _ f g h.valid.rent.rate.le (h.glow k) (h.band k) stock
    exact hi.mixable (k.estate_sound _) k.paid h.policy (h.paid a.toBalanced)
  gross := h.gross a

end Sound

abbrev aim (b : Bool) (x : s.Pair) : s.q.Pair :=
  if b then x.2 else x.1

@[expose] noncomputable def quote (t : EaglePath s) (Y : t.D.Rig) (x : s.q.Pair) :=
  Y.M.read Y.r t.air.t (t.air.single x) (t.rise.stone t.stamps (fun _ => x))

@[expose] def Sighted (σ : Summit t Ω) : Prop :=
  ∀ (b Y i) (u : σ.Deck b Y i) (d),
    ∀ᶠ n in atTop, ∀ x, t.air.holds n Ω x →
      σ.F.bunker.fee i (u.transplant.fee d) (σ.site n x) =
        quote t Y (aim b x) d

namespace Sound

variable (h : σ.Sound)
include h

lemma vista (g : σ.Sighted) (k : Crown t.D) (f) (hf : f ∈ k.province.O.costs) (b : Bool) :
    ∀ᶠ n in atTop, ∀ x, t.air.holds n Ω x →
      f ((σ.eagle k).portal b (σ.site n x)) = f (k.province.site _ (aim b x)) := by
  obtain ⟨⟨Y,hy⟩,d,rfl⟩ := (k.estate_sound t.rise.one).mem_costs.mp hf
  let Z := σ.readmit b Y
  let u := σ.F.dock Z
  filter_upwards [g b Y _ u d] with n hn
  intro x hx
  calc
    _ = _ := congrFun (σ.portal_fee_dock k.on b ⟨Y,hy⟩ u d) _
    _ = _ := hn x hx
    _ = _ := (k.fee_read h.valid.fits Y hy d (fun _ => aim b x)).symm.trans
      (congrArg (k.fee Y hy d) (k.province_site (aim b x) (z := t.stamps)).symm)

lemma revered [Bunker.EstateAPI l.ground] (g : σ.Sighted) : σ.Revered := by
  refine ⟨fun k => ?_,fun k => h.usable k⟩
  refine ⟨h.valid.air,h.valid.rent.rate,k.province_honest,⟨rfl,h.valid.fits⟩,
    h.band k,fun _ => Iff.rfl,trivial,?_,h.usable k h.average,?_⟩
  · exact congrArg (2 * ·) t.dim
  · intro f hf
    filter_upwards [h.vista g k f hf false,h.vista g k f hf true] with n a b
    exact fun x hx => ⟨a x hx,b x hx⟩

end Sound
end OAI.NumberTheory.Langlands.LatticeModifications.Summit
