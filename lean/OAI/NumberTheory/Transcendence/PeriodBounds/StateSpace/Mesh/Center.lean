module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ProductTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.LabelChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core

/-!
# A band with a smaller core

`center` takes the radius-m block as a projection of the high digits
from level −m upward. A localized state has a `ApproximationWitness` with this core
and the high digits from level +m upward as the hot auxiliary statistic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Equiv DigitBand

variable [Digit] {A : Arena} {t : Therm}
variable {ι : Type} {B C : DigitBand ι} {m n : ℕ}

theorem header (h : C ≤ B) (x : Labels B) :
    ((LabelChart.enclose h).symm x).2.2 = ((B.cut C.hi).split x).2 := by
  funext i
  change DigitRing.cut (C i).len _ (DigitRing.cut (B.low C.lo i).len _ (x i)) =
    DigitRing.cut (B.low C.hi i).len _ (x i)
  have a := (B.cut C.lo i).1
  have b := (finish h i).1
  have c := (B.cut C.hi i).1
  rw [DigitRing.cut_cut _ _ _ b.ge, show (B.low C.lo i).len + (C i).len =
    (B.low C.hi i).len by omega]

def focus (h : C ≤ B) (x : Labels B) : Labels C :=
  (finish h).good.proj ((B.cut C.lo).split x).2

abbrev center (h : radial m ≤ B) (x : Labels B) : box ι m := focus h x

theorem center_eq (h : radial m ≤ B) (x : Labels B) :
    center h x = (finish h).good.proj (head (-(m : ℤ)) x) := rfl

theorem fresh_snd {X Y : Type} [Alphabet X] [Alphabet Y] :
    fresh A t (Prod.snd : X × Y → Y) = A.anchor X t.l ⊠ A.anchor Y t.u := by
  rw [← fresh_id, fresh, ray_right (f := (fun y : Y => y)), anchor_prod,
    OAI.NumberTheory.Transcendence.Schanuel.CAT.Ray.flow_pack, flow_const]
  rfl

variable [Finite ι]

open Hush

theorem parcel_in (h : C ≤ B) {x : A (Labels B)} {y : A (Labels C)}
    (hy : Caps t.l t.u y) {δ} (d : dist x (grow t h y) ≤ δ) :
    ApproximationWitness t x (focus h) (fun a => ((B.cut C.hi).split a).2) δ := by
  let e := (LabelChart.enclose h).symm.trans
    ((prodAssoc ..).symm.trans (((prodComm ..).prodCongr (.refl _)).trans (prodAssoc ..)))
  refine ⟨_,inferInstance, e, Prod.snd, y, rfl, funext fun a => (header h a).symm, hy, ?_⟩
  rw [← dist_run e] at d
  refine le_trans ?_ d
  refine le_of_eq (congrArg (dist _) ?_)
  rw [fresh_snd, LabelChart.grow, run_trans, undo]
  state_circuit
  exact ext fun _ => rfl

theorem parcel_center [AmbientSpace.AmbientFacts] [StateSpace.CoreFacts] [A.FlagInterpolation] [A.Fold]
    (h : radial m ≤ B) {x : StateSpace A t ι} {a : Bond} {S}
    (hx : x.Close a S) (hm : a.Ready S m) :
    ApproximationWitness t (x.restrict B) (center h) (head m) (a.fee m) := by
  obtain ⟨y,hy,d⟩ := hx m hm
  apply parcel_in h hy
  rw [← AmbientSpace.restrict_ge_embed]
  exact (AmbientSpace.dist_restrict _ (StateSpace.lives x) (AmbientSpace.embed_lives _)).trans d

variable {Ω X Y Z W : Type} [Alphabet Ω]

theorem due_two {k : Ω → X} {m : Ω → Y} {v : Ω → Z} {w : Ω → W} {δ ε}
    (hv : due k v ≤ δ) (hw : due k w ≤ ε)
    (h : ∀ a b, k a = k b → v a = v b → w a = w b → m a = m b) :
    due k m ≤ δ + ε :=
  (due_mono (packet := fun a => (v a, w a))
    (fun a b e g => h a b e (congrArg Prod.fst g) (congrArg Prod.snd g))).trans
    ((Law.CE_pair_le ..).trans (add_le_add hv hw))

/-- Paying for the message too on rare occasions. -/
theorem due_patch {k : Ω → X} {m : Ω → Y} [Finite W] {p : ℝ}
    (v : Ω → Z) (bad : Ω → Prop) (extra : Ω → W) (hp : (unif Ω).prob bad ≤ p)
    (h : ∀ a b, k a = k b → v a = v b → ¬ bad a → ¬ bad b → m a = m b)
    (g : ∀ a b, k a = k b → v a = v b → bad a → bad b → extra a = extra b → m a = m b) :
    due k m ≤ due k v + mist p (width W) := by
  apply (due_mono (packet := fun a => (m a, v a)) (fun _ _ _ => congrArg Prod.fst)).trans
  rw [due_pair, add_comm]
  refine add_le_add le_rfl (due_mist extra bad hp ?_ ?_)
  · exact fun _ _ e => h _ _ (congrArg Prod.snd e) (congrArg Prod.fst e)
  · exact fun _ _ e => g _ _ (congrArg Prod.snd e) (congrArg Prod.fst e)

/-- Entropy of central and high offsets for a small drift. -/
theorem hail_center (h : radial m ≤ B) {f g : Ω → Labels B} (hf : Fair f)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ tick (-(m : ℤ))) (u : ∀ a, DriftAlong r (g a - f a)) :
    shannon (fun a => (center h (g a) - center h (f a), head m (g a) - head m (f a))) ≤
      hail ι (r / tick (-(m : ℤ))) + hail ι (r / tick m) := by
  rw [← due_const ()]
  apply due_two ((due_le ..).trans (hail_bound hf hr hr' u))
    ((due_le ..).trans (hail_bound hf hr (hr'.trans (tick_strict.monotone (by omega))) u))
  intro a b _ e d
  simp only [center_eq]
  refine Prod.ext ?_ d
  exact ((finish h).good.proj.map_sub ..).symm.trans
    ((congrArg (finish h).good.proj e).trans ((finish h).good.proj.map_sub ..))

theorem hail_patch (h : radial m ≤ B) {f g : Ω → Labels B} (hf : Fair f)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ tick (-(m : ℤ))) (bad : Ω → Prop)
    (u : ∀ a, ¬ bad a → DriftAlong r (g a - f a))
    {p : ℝ} (hp : (unif Ω).prob bad ≤ p) :
    shannon (fun a => (center h (g a) - center h (f a), head m (g a) - head m (f a))) ≤
      hail ι (r / tick (-(m : ℤ))) + hail ι (r / tick m) +
        mist p (width (Labels B × Labels B)) := by
  classical
  let z (a) := if bad a then f a else g a
  have hz (a) : DriftAlong r (z a - f a) := by
    unfold z
    split
    · rw [sub_self]
      exact DriftAlong.zero hr
    · exact u a ‹_›
  rw [← due_const ()]
  refine le_trans ?_ (add_le_add_left ((due_le (fun _ => ()) _).trans
    (hail_center h hf hr hr' hz)) _)
  refine due_patch _ bad (fun a => (f a,g a)) hp ?_ ?_
  · intro a b _ v ha hb
    simpa [z, ha, hb] using v
  · intro a b _ _ _ _ e
    obtain ⟨s,t⟩ := Prod.mk.inj e
    rw [s,t]

/-! ## Forecast

Quantitative masking with a coarse hint d of the jump. Think X labels
and a fresh hot spectator Y. Assume a permutation p moves X by
approximately d (very small residual), leaving Y fixed. Here d should
be a function of Y and the very coarse positions of X, so d is cheap
to predict even at additively shifted X positions.

Introduce a fresh hot X copy. Let s add the copy label to X (free).
Let j add d to the copy. This last has low cost since d depends on the
coarse digits and Y. Also `q = s⁻¹ ∘ p ∘ j ∘ s` has low cost. Indeed it
adds an easily predictable offset to the copy, and its X motion is now
very small. For both claims use the masking bound in parcel format, with
the central core.

Cf. Schanuel.GridAction.Kernel (qualitative masking even with auxiliary change);
in particular the dyeing and hint ideas.
-/

variable [Alphabet Y]

def postage (B : DigitBand ι) (w δ : ℝ) (m k : ℕ) (r e : ℝ) : ℝ :=
  let price (u : ℝ) := 2*δ + 4*w*√u
  let predict := hail ι (tick m / tick k)
  let motion := hail ι (r / tick (-(m : ℤ))) + hail ι (r / tick m) +
    mist e (width (Labels B × Labels B))
  price predict + price (predict + motion)

theorem forecast [Arena.Facts] [A.FlagInterpolation]
    (h : radial m ≤ B) {x : A (Labels B)} {w δ r e : ℝ} (hw : t.width ≤ w)
    (hot : Upper t.u x) (hx : ApproximationWitness t x (center h) (head m) δ)
    {k : ℕ} (hk : m ≤ k)
    (hr : 0 ≤ r) (hr' : r ≤ tick (-(m : ℤ)))
    (p : Perm (Labels B × Y)) (fix : ∀ a, (p a).2 = a.2)
    (d : Labels B × Y → Labels B)
    (know : ∀ a b, a.2 = b.2 → head k a.1 = head k b.1 → d a = d b)
    (bad : Labels B × Y → Prop) (he : (unif _).prob bad ≤ e)
    (good : ∀ a, ¬ bad a → DriftAlong r ((p a).1 - a.1 - d a)) :
    toll (x ⊠ A.anchor Y t.u) p ≤ postage B w δ m k r e := by
  let L := Labels B
  let Z := (L × Y) × L
  let v : A Z := (x ⊠ A.anchor Y t.u) ⊠ A.anchor L t.u
  -- s: shear
  let swap : Z ≃ L × Y × L := prodAssoc ..
  let c := swap.trans (prodComm ..)
  let shearIn := shear (Prod.snd : Y × L → L)
  let s := c.trans (shearIn.symm.trans c.symm)
  have act (z : Z) : s z = ((z.1.1 + z.2, z.1.2), z.2) := rfl
  have inv (z : Z) : s.symm z = ((z.1.1 - z.2, z.1.2), z.2) := rfl
  have freeS : Free v s := by
    have i : Free (A.anchor _ t.u ⊠ x) shearIn := hot _
    apply i.inv.via (e := c)
    · rw [run_trans, run_assoc, run_swap, anchor_prod]
    · intro z; simp [s]
  -- j and q
  let j := (shear d).symm
  let p' := p.prodCongr (.refl L)
  let q := s.trans ((j.trans p').trans s.symm)
  have entry (z : Z) : j z = (z.1, z.2 + d z.1) := rfl
  have motion (z : Z) :
      q z = (((p (s z).1).1 - (z.2 + d (s z).1), z.1.2), z.2 + d (s z).1) := by
    simp only [q, trans_apply, entry, inv]
    change (((p (s z).1).1 - _, (p (s z).1).2), _) = _
    rw [fix]
    rfl
  have via : toll v p' ≤ toll v j + toll v q := by
    rw [toll_via (freeS.eq) (g := q) (h := j.trans p') (by intro; simp [q])]
    have t := toll_trans v j.symm (j.trans p')
    rwa [show j.symm.trans (j.trans p') = p' from ext (by simp), toll_symm] at t
  -- common parcel
  let boxKey (z : Z) := ((head m z.1.1, z.1.2), z.2)
  let boxCore (z : Z) := center h z.1.1
  have hv : ApproximationWitness t v boxCore boxKey δ := hx.hot.hot
  have tilt := tick_strict.monotone (show (m:ℤ) ≤ k by omega)
  have xFair : Fair (fun z : Z => z.1.1) := fair_fst.then fair_fst
  have same (a b) (h : boxKey a = boxKey b) : DriftAlong (tick m) (a.1.1 - b.1.1) :=
    head_drift (congrArg (fun k => k.1.1) h)
  have viaParcel (g : Perm Z) (cost)
      (hh : due boxKey (fun z => (boxCore (g z)-boxCore z, boxKey (g z))) ≤ cost) :
      toll v g ≤ 2*δ + 4*w*√cost := by
    exact (hv.pay _ hh).trans (by gcongr)
  rw [← toll_pad _ _ (A.anchor L t.u)]
  refine via.trans (add_le_add (viaParcel j _ ?_) (viaParcel q _ ?_))
  · refine le_trans ?_ (hail_predict xFair boxKey (tick_pos _).le tilt same)
    apply due_mono
    intro a b f u
    obtain ⟨f,g⟩ := Prod.mk.inj f
    obtain ⟨f,y⟩ := Prod.mk.inj f
    simp only [entry, boxCore, boxKey, sub_self, f, g, y, know _ _ y u]
  · have c := hail_predict ((fair s).then xFair) boxKey (tick_pos _).le tilt (by
      intro a b h
      simp only [act, (Prod.mk.inj h).2, add_sub_add_right_eq_sub]
      exact same a b h)
    have u (z : Z) (hz : ¬ bad (s z).1) : DriftAlong r ((q z).1.1 - z.1.1) := by
      rw [show (q z).1.1 - z.1.1 = (p (s z).1).1 - (s z).1.1 - d (s z).1 by
        simp only [motion, act]; abel]
      exact good _ hz
    have pay := hail_patch h xFair (g := fun z => (q z).1.1) hr hr'
      (fun z => bad (s z).1) u ((((fair s).then fair_fst).prob bad).trans_le he)
    apply due_two c ((due_le ..).trans pay)
    intro a b f coarse offsets
    obtain ⟨f,g⟩ := Prod.mk.inj f
    obtain ⟨f,y⟩ := Prod.mk.inj f
    obtain ⟨core,offs⟩ := Prod.mk.inj offsets
    rw [f] at offs
    refine Prod.ext core (Prod.ext (Prod.ext (sub_left_inj.mp offs) ?_) ?_)
    · change (q a).1.2 = (q b).1.2
      simp only [motion, y]
    · change (q a).2 = (q b).2
      have sy : (s a).1.2 = (s b).1.2 := y
      simp only [motion, g, know _ _ sy coarse]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift
