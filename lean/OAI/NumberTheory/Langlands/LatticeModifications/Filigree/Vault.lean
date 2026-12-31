module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.District

/-!
Realization of the geometry side of the activation contract via Crown and Weave.

The abstract fan argument doesn't depend on the construction of Trace.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open AG

variable {g : Rise l Unit} {D : Diadem g} {U V : Set (l.setting Unit).Stone}
  {L : Lounge g}

/-- Disjoint stamps combine by join (on the *entire* Orchard). -/
lemma coupon_join (k : Crown D) {m : Brocade (g.shape g.base)}
    {c : m.Seal D.A.D} {n} (o : g.Ordinary) (t : m.Trade D.A c n)
    (u : D.A.D.Coin U) (v : D.A.D.Coin V) (d : Disjoint U V) :
    k.coupon m c n U ⊔ k.coupon m c n V = k.coupon m c n (U ∪ V) := by
  rw [k.coupon_union o t u v d]
  -- Price once on a common rig, as for coupon_union
  obtain ⟨X,_,p⟩ := t.issue u
  obtain ⟨Y,_,q⟩ := t.issue v
  obtain ⟨Z,⟨a⟩,⟨b⟩⟩ := k.epoch.armed.upper X Y
  have h := k.ordinary o Z
  rw [k.coupon_eq t h (t.up a p), k.coupon_eq t h (t.up b q)]
  -- day coverage lets us pass from farm support to intrinsic disjointness
  suffices ∀ {e f}, m.Prices c n U Z e → m.Prices c n V Z f →
      k.fee Z h e ⊔ k.fee Z h f = k.fee Z h e + k.fee Z h f from
    this (t.up a p) (t.up b q)
  intro e f ep fp
  have ef := t.eff ep
  have ff := t.eff fp
  have hsep : Disjoint (VDivR.supp e) (VDivR.supp f) := by
    rw [Set.disjoint_left]
    intro z ez fz
    obtain ⟨x,rfl⟩ := (k.day Z).sees ef ez
    have hz : x ∈ Z.farm.supp e := ez
    exact Set.disjoint_left.mp (t.apart ep fp d) hz fz
  funext x
  let i := k.row Z h
  change x.eval i e ⊔ x.eval i f = x.eval i e + x.eval i f
  have r := x.gauge i
  rcases r.apart ef ff hsep with he|hf
  · rw [he,zero_add,sup_eq_right.mpr (r.nonneg ff.effective)]
  · rw [hf,add_zero,sup_eq_left.mpr (r.nonneg ef.effective)]

namespace Lounge

variable (L)

structure Stocked (r : Reservoir) (Y : Set (Root g)) : Prop where
  ordinary : g.Ordinary
  ready : L.Ready
  weave : L.weave.Ready r
  zero (x) : L.weave.form.vol (g.cloth x,0) = 0
  finite : Y.Finite
  admits : L.Admits Y

def zone (d : Daylight S) (Y : Set (Root g)) (t : S.FanMap)
    (w : ℝ) : District g where
  Y := Y
  toll := L.toll t
  rate := L.rate d Y
  rent x y := w * L.weave.form.vol (g.cloth x,y)

def room (k : Crown D) (c : L.Seal) (U : Set (l.setting Unit).Stone) :
    Gallery k.province where
  step := D.A.depth
  fee n := k.coupon L.weave c n U

lemma room_splice {r Y} (h : L.Stocked r Y) (d : Daylight S)
    (k : Crown D) (gate : Cutglass D)
    (c : L.Seal) (s t z : S.FanMap)
    {w w' w'' : ℝ} (hadd : w + w' = w'')
    (u : D.A.D.Coin U) (v : D.A.D.Coin V) (dis : Disjoint U V)
    (n : ℕ+) :
    let a := (L.zone d Y s w).site (L.room k c U) n
    let b := (L.zone d Y t w').site (L.room k c V) n
    let c := (L.zone d Y z w'').site (L.room k c (U ∪ V)) n
    a.D = c.D ∧ b.D = c.D ∧ a.e ⊔ b.e = c.e ∧ a.R + b.R = c.R := by
  refine ⟨rfl,rfl,coupon_join k h.ordinary
    (h.weave.trade D.A c n gate.usable k.epoch) u v dis, ?_⟩
  subst w''
  funext x y
  exact (add_mul _ _ _).symm

variable {L} {r : Reservoir} {Y : Set (Root g)}
  {census : Census}
  [Bunker.EstateAPI l.ground]

lemma Stocked.shows (h : L.Stocked r Y) (gate : Cutglass D)
    {k : Crown D} (ok : census.accept k) (d : Daylight S)
    {t} {c : L.Seal} (aligned : L.Aligned t c)
    (u : D.A.D.Coin U) (hu : t.Represents l U)
    {ν} (ha : r.accept ν k.epoch)
    {w} (wt : ν (LocallyConstant.charFn ℝ u.clopen) = w) :
    (L.zone d Y t w).Shows (census.emblem l) (L.room k c U) := by
  refine ⟨D.A.positive,k.province_honest, ?_, ?_, ?_⟩
  · intro y v j hj
    apply Crown.province_openAt ok
    rw [hj]
    exact k.inside gate.fits
  · intro n x
    have trade := h.weave.trade D.A c n gate.usable k.epoch
    have bd : 0 < (n.val : ℝ) * D.A.depth :=
      mul_pos (by exact_mod_cast n.pos) D.A.positive
    refine (k.coupon_read h.ordinary trade u gate.fits (Coil.beta p) (fun _ => rfl) x).trans ?_
    exact aligned t Set.Subset.rfl hu _ bd _ _
  · intro K hK n
    have pr := k.coupon_geoBond h.weave h.ordinary gate.usable ha c n u
    rw [wt] at pr
    refine ⟨pr.pos,pr.bounds,pr.mem,?_,?_,fun _ => pr.pay,?_⟩
    · intro t' ht sd y hy
      apply pr.live
      exact (L.rate_radius h.ordinary h.weave.pos d h.finite hK).2 _ ht _ _ hy
    · exact continuous_const.mul (L.weave.form.continuous_vol.comp
        ((g.cloth.continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd))
    · intro x
      change _ * L.weave.form.vol (g.cloth x,0) = 0
      rw [h.zero,mul_zero]

end Lounge

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
