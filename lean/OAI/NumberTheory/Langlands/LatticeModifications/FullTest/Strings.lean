module

public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Rib
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.View
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Soil
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Exhibiting the tester with wider seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Stock Supply DG Emission _root_.CategoryTheory Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ}
variable {π : (I → Tokens) → Prop}

structure Booth (P : Bonus.Port K T) : Prop extends P.bill.Setup where
  torch (π : _) : (stock P π).Torch

namespace Booth

omit [Serre.Available] in
lemma sandwich {U : UFrame I} {F : Face} {y : I → Col → ℚ} {x : Col → ℚ}
    (s : F.supports x) (c : ∀ᶠ i in U.f, F.supports (y i))
    (l : Tendsto y U.f (nhds x)) :
    Approaches U F (fun i => y i ⊔ (x+x-y i)) x where
  supports := s
  current := c.mono fun _ d j h => by simp [d j h,s j h]
  le := .of_forall fun i j => by
    change x j ≤ max (y i j) (x j + x j - y i j)
    exact (le_total _ _).elim le_max_of_le_left (fun h =>
      le_max_of_le_right (le_sub_iff_add_le.mpr (by gcongr)))
  tendsto := by
    rw [tendsto_pi_nhds]
    intro j
    have t := tendsto_pi_nhds.mp l j
    have m := t.max (tendsto_const_nhds (x := x j + x j) |>.sub t)
    rwa [add_sub_cancel_right,max_self] at m

lemma broad (a : P.VL) :
    BroadL P.M P.H.st P.H.roles (P.contextL a).pre := by
  have u : P.H.Using a.val.box.use := a.val.box_use.symm ▸ a.prop.usage
  refine ⟨⟨sandwich a.prop.supports a.prop.current a.prop.tendsto,u.toAllowed,.of_forall ?_⟩,u,?_⟩
  · intro i j
    dsimp only
    rw [show word (((P.contextL a).pre.box i).term j) = _ from a.val.token i j]
    exact ⟨rfl, sub_le_comm.mpr le_sup_right, le_sup_left⟩
  · obtain ⟨c,v⟩ := a.prop.bound
    exact ⟨c,v.mono fun i hi => (a.val.weight_box i).le.trans hi⟩

lemma width (a : P.VL) (x) :
    (P.plateL a x).tag.width = a.val.width + x.tag.width :=
  congrArg (· + _) (zero_add a.val.width)

local notation "S" => stock P π

variable (k : Booth P) {a b : P.VL} {x y : (stock P π).PacketL}
include k

lemma fresh (a : P.VL) (x : (stock P π).PacketL) :
    Fresh P.U (P.contextL a).pre.box x.val.box := by
  have t : (S).OKL x.val := x.ok
  filter_upwards [k.roles,(broad a).usage.roles,t.usage.roles] with i d v w
  exact Finset.disjoint_left.mpr fun z hz gz => Set.disjoint_left.mp d (v z hz) (w z gz)

lemma meter (a : P.VL) (x : (stock P π).PacketL) :
    MeterL (stock P π).s P.bill.stamp.mark (P.plateL a x.val) :=
  (broad a).stamped k.stamp x.ok.toBroadL (k.fresh a x)

lemma glint (h : (rollLL P π).live a x) :
    GlintL (stock P π).s P.bill.stamp.mark (P.plateL a x.val) :=
  ⟨k.meter a x,h.1,h.2⟩

lemma inside (w : Inside P.F (a.val.width + x.val.tag.width)) : (rollLL P π).live a x :=
  let g := (k.meter a x).glint (by rw [width]; exact w)
  ⟨g.white,g.nn⟩

lemma tail (a) : (stock P π).testL.Tail ((rollLL P π).live a) := by
  refine ⟨-Lab.qr (P.F.pack a.val.width),fun x h => k.inside fun c hc => ?_⟩
  rw [sub_neg_eq_add, add_comm, ← map_add] at h
  have g : (0 : ℝ) < ↑((a.val.width + x.val.tag.width) c) := h ⟨c,hc⟩
  exact_mod_cast g

lemma foil {f : P.EdgeL a b} (g : Gilt P f) (x : (stock P π).PacketL) :
    Foil P.U (P.stampMXL f.shoot x.val) := by
  have r := (Meter.ofMarked (k.stamp.1.marked (D := Idle))).clean
  have pre (i : P.VL) : Fresh P.U P.bill.stamp.batch (P.contextL i).pre.box := by
    unfold Fresh
    rw [Stamp.use]
    exact (k.stamp.2 _ (broad i).allowed (broad i).usage.spare).disjoint.mono fun _ d => d.symm
  have post (i : P.VL) := (broad i).stamped_fresh k.stamp.1 (k.fresh i x)
    (k.stamp.2 _ x.ok.allowed x.ok.usage.spare)
  exact (g.foil.wl r (pre a) (pre b)).wr x.ok.clean (post a) (post b)

lemma forwards {f : P.EdgeL a b} (g : Gilt P f)
    (h : (rollLL P π).live a x) : (rollLL P π).live b x := by
  suffices w : (P.plateL a x.val).tag.width = (P.plateL b x.val).tag.width from
    ⟨show P.F.White (P.plateL b x.val).tag.width from w ▸ (k.glint h).white, (k.foil g x).nn P.v.mask h.2⟩
  rw [width,width,g.width]

variable [FoilLaw]

lemma fit (h : (rollLL P π).live a x) : (stock P π).Fit (P.plateL a x.val) :=
  (k.torch π).bright (k.glint h)

lemma acts {f : P.EdgeL a b} (g : Gilt P f)
    (h : (rollLL P π).live a x) : IsIso ((rollLL P π).stroke f x) :=
  ⟨((k.foil g x).packets (k.torch π).dock (k.glint h)
    (k.glint (k.forwards g h)) (by rw [width,width,g.width])).see (k.fit h)⟩

lemma natural : (rollLL P π).Natural := by
  intro i j e x y f ax ay bx by'
  have v : e.shoot.mx.Uses (S).U P.H.region :=
    e.supports.mono fun _ t _ _ _ => t
  let left (a : P.VL) := ((S).bookL.rep f).wl (P.contextL a).sheet.box
  refine ((see_comp (k.fit ax) (k.fit ay) (k.fit by') (left i)
    (P.stampMXL e.shoot y.val)).trans ?_)
  symm
  refine ((see_comp (k.fit ax) (k.fit bx) (k.fit by')
    (P.stampMXL e.shoot x.val) (left j)).trans ?_)
  apply see_eq
  apply Null.same
  have u := uses (goL.mpr ((S).bookL.go_rep f))
  exact ((v.wl P.bill.stamp.batch).interchange u k.regions).mono
    fun _ t j => sub_eq_zero.mpr (t j)

lemma square {i j l r}
    {f : P.EdgeL i j} {g : P.EdgeL l r} {d : P.EdgeL i l} {e : P.EdgeL j r}
    (t : (f.shoot.mx.seq e.shoot.mx).Same P.U (d.shoot.mx.seq g.shoot.mx)) :
    StrokeSquare P f g d e := by
  intro π
  have v (a) := ((stock P π).testL.eventually_high_iff).mpr (k.tail a)
  filter_upwards [v i, v j, v l, v r] with x hi hj hl hr
  refine ((see_comp (k.fit hi) (k.fit hj) (k.fit hr)
    (P.stampMXL f.shoot x.val) (P.stampMXL e.shoot x.val)).trans ?_).trans
    (see_comp (k.fit hi) (k.fit hl) (k.fit hr)
      (P.stampMXL d.shoot x.val) (P.stampMXL g.shoot x.val)).symm
  apply see_eq
  apply Null.same
  have u := (t.wl P.bill.stamp.batch).wr x.val.box
  simp only [MX.wl_seq,MX.wr_seq] at u
  exact u.mono fun _ h j => sub_eq_zero.mpr (h j)

lemma ink (a) :
    (stock P π).testL.Ink ((rollLL P π).live a) ((rollLL P π).obj a) ((rollLL P π).map a) :=
  ⟨fun _ h => seeL_id (k.fit h),
   fun _ _ _ f g x y z => seeL_comp f g (k.fit x) (k.fit y) (k.fit z),
   fun _ _ f g _ _ => seeL_add (P.contextL a).sheet f g⟩

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Gilded seed shifts
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open CategoryTheory.Langlands

open PIT Supply Filter

variable {I : Type} {M : Machine I}

open scoped Ac

private lemma carry_right {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
    {V} (v : Mor (F (tUnit N)) (F V)) (X) :
    Payload.carry A v X ≫ₐ F.map (tBraid ..).hom =
      F.map (tRUnit _).inv ≫ₐ A.wl X v := by
  have t : (tLUnit X).inv ≫ₐ (tBraid ..).hom = (tRUnit X).inv := by
    apply (tRUnit X).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tBraid_tRUnit]
    simp
  rw [Payload.carry, Mor.seq_assoc, A.wr_braid, ← Mor.seq_assoc, ← F.map_seq,t]

variable {U : UFrame I} {x : Aglet I}

private def grainDial (a : Grain M.N) (i) :
    Dial M i (a.box i) (fun _ : Unit => a.w i) (fun _ => a.aux i) :=
  ⟨Equiv.refl _,fun _ => ⟨rfl,.refl _⟩⟩

lemma sowFoil (g : Coins M x.w) {a : Grain M.N} {y : Aglet I}
    (e : y = a.ag+x) (d : Aglet.Free U a.ag x)
    (mint : ∀ᶠ i in U.f, PIT.Mint M i _ (g i))
    (n : ∀ᶠ i in U.f, 0 ≤ x.year i) :
    Foil U (sow g a y).mx := by
  subst y
  filter_upwards [d,mint,n] with i f m h k
  refine GildUp.ofInk (a := grainDial a i) (b := grainDial (a.plus x) i)
    (v := fun _ => g i) (fun _ => h) (fun _ => m)
    ⟨fun _ => ⟨(Aglet.grade_add _ f).symm,?_⟩,
      fun ne => (ne (Subsingleton.elim ..)).elim⟩
  change _ = (sow g a (a.ag+x)).val i
  rw [sow_val (x := x) g _ (by rw [Aglet.grade_add _ f,add_sub_cancel_left])]
  unfold Posture.write
  congr 1
  unfold Posture.writeCar seedCar
  congr 1
  let F := (M.bench i).F
  let X := a.aux i
  change F.map (aid X) ≫ₐ Payload.carry (M.bench i).A (g i) X ≫ₐ
    F.map ((M.V i (x.w i) ◁ₐ aid X) ≫ₐ (tBraid _ _).hom) = _
  simp
  exact carry_right ..

lemma currency (s : ∀ i, Spigot.Supply (M.bench i).rank)
    {r : Region M} (u : BankZone U r) (mask : ∀ i, M.Mask i)
    {E : Type} [Finite E] {a b : E → Grain M.N} (f : ∀ e, Shoot M (a e) (b e)) (Y) :
    ∃ g : Coins M Y, fields U r g ∧
      (∀ᶠ i in U.f, PIT.Mint M i _ (g i)) ∧
      ∀ e, ∀ᶠ i in U.f, (M.bench i).A.Commute ((f e).val i).arr (g i) := by
  obtain ⟨b,z,h,l,d,t⟩ := subbank u (fun e => (f e).mx)
  let g : Coins M Y := fun i => Classical.epsilon fun v =>
    PIT.Mint M i (Y i) v ∧ (M.bench i).s.Supports (b i) v
  have k : ∀ᶠ i in U.f, PIT.Mint M i _ (g i) ∧ (M.bench i).s.Supports (b i) (g i) :=
    h.mono fun i h => Classical.epsilon_spec (mint_bank (s i) h _)
  refine ⟨g,k.mono (fun _ p => p.2.mono (l _)),k.mono (fun _ => And.left),fun e => ?_⟩
  filter_upwards [k,d,t e] with i p d f
  exact (f (mask i) () ()).commute p.2 d.symm

/-! ### Slack within any patch -/

open Turnip

lemma aglet {H : Hedge M} [H.st.U.CI] {A} (u : H.Using A)
    {q : Aglet I → Prop} (p : H.Patch q)
    {J : Type} [Finite J] {e : J → I → Qty} (f : ∀ j, Fee H.st (e j)) :
    ∃ x, H.Ready x ∧ q x ∧ x.width = 0 ∧
      (∀ᶠ i in H.st.U.f, Disjoint (A i) (x.w i)) ∧
      ∀ j, ∀ᶠ i in H.st.U.f, e j i ≤ x.year i := by
  obtain ⟨b,bs,bw,t,h⟩ := jumps H.st.F.supports_zero f
  choose X m red _ ok using fun n => p.fill u _ (bs n)
  obtain ⟨C,u,l⟩ := p.inflate.usage_cover (fun n => (red n).usage)
  obtain ⟨N,tN,k⟩ := (slow.often h).and ((slow.often ok).and
    ((slow.often l).and (slow.often fun n => (red n).after)))
  obtain ⟨n,tn,ln,okn⟩ := p.slack b N tN
  obtain ⟨hh,ev,sub,aft⟩ := k n tn ln
  let x := diag 0 X n
  have g : ∀ᶠ i in H.st.U.f, b (n i) = x.year i := ev.mono fun _ y => y.2.symm
  have hr : H.Ready x :=
    ⟨Usage.mono u sub,H.st.F.supports_zero,
      g.mono (fun i v => show H.st.F.supports (x.year i) from v ▸ bs _),
      g.mono (fun _ v => (bw _).trans_eq v),(t.comp tn).congr' g⟩
  refine ⟨x,hr,okn x hr ev,rfl,aft.mono (fun _ a => a.disjoint),fun j => ?_⟩
  filter_upwards [hh,g] with i v t
  simpa only [zero_add] using (v j).trans_eq t

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Seed shifts by strictifying pads
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Stock Supply DG Emission _root_.CategoryTheory Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ}
variable {π : (I → Tokens) → Prop}

structure Bandstand (P : Bonus.Port K T) : Prop extends Booth P where
  seed : BankZone P.U P.H.region
  supply (i) : Spigot.Supply (P.M.bench i).rank
  soil : P.H.Soil
  ci : P.U.CI

namespace Bandstand

open Aglet

def wear (a : P.VL) (i : I) :=
  (P.contextL a).pre.tag.year i - a.val.width

lemma fee (a : P.VL) : Fee P.H.st (wear a) :=
  fee_diff (Booth.broad a).approaches

lemma bill (a : P.VL) (i : I) : a.val.width ≤ a.val.ag.year i + wear a i := by
  rw [wear, ← add_sub_assoc, le_sub_iff_add_le, add_comm (a.val.ag.year i),
    ← sub_le_iff_le_add]
  exact le_sup_right

variable (k : Bandstand P)
include k

lemma tiny {q} (p : P.H.PatchL q) {J : Type} [Finite J] (v : J → P.VL) :
    ∃ x, P.H.Ready x ∧ q x ∧ x.width = 0 ∧
      ∀ j, Free P.U (v j).val.ag x ∧ P.H.Ready ((v j).val.ag + x) := by
  obtain ⟨A,u,z⟩ := p.inflate.usage_cover (fun j => (v j).property.usage)
  have : P.H.st.U.CI := k.ci
  obtain ⟨x,r,t,n,d,f⟩ := aglet u p.toPatch (fun j => fee (v j))
  refine ⟨x,r,t,n,fun j => ?_⟩
  let a := v j
  have g : Free P.U a.val.ag x := (d.and (z j)).mono fun _ h => h.1.mono_left h.2
  have y := a.property
  refine ⟨g, y.usage.union r.usage, y.supports.add r.width.supports, ?_, ?_,
    (y.tendsto.add r.width.tendsto).congr' (g.mono fun _ d => (year_add _ d).symm)⟩
  · filter_upwards [g,y.current,r.width.current] with i e h l
    change P.H.st.F.supports ((a.val.ag + x).year i)
    rw [year_add _ e]
    exact h.add l
  · filter_upwards [g,f j] with i e h
    change (a.val.ag + x).width ≤ (a.val.ag+x).year i
    rw [add_width,n,add_zero,year_add _ e]
    exact (bill a i).trans (add_le_add le_rfl h)

variable [FoilLaw]

theorem shift {q} (p : P.H.PatchL q) {J E : Type} [Finite J] [Finite E]
    (v : J → P.VL) (s t : E → J) (f : ∀ e, P.EdgeL (v (s e)) (v (t e)))
    (h : ∀ j, q (v j).val.ag) :
    ∃ (w : J → P.V), ∃ d : ∀ j, P.EdgeL (v j) (P.inclL.obj (w j)),
      (∀ j, q (w j).val.ag) ∧
      (∀ j, Gilt P (d j)) ∧
      ∀ e, ∃ g : P.Edge (w (s e)) (w (t e)),
        StrokeSquare P (f e) (P.inclL.map g) (d (s e)) (d (t e)) := by
  obtain ⟨x,r,ok,n,b⟩ := k.tiny p v
  -- Two shifts (one trivial) to use the sow-square lemma literally.
  let a j := (v j).val
  let z j := (a j).ag + x + 0
  have rz (j) : P.H.Ready (z j) := by rw [show z j = _ from add_zero _]; exact (b j).2
  let w (j) : P.V :=
    ⟨((a j).plus x).plus 0, (rz j).usage,(rz j).width,(v j).prop.bound⟩
  have y (j) : (w j).val.width = (a j).width := by
    change (z j).width = _
    rw [show z j = _ from add_zero _, add_width, n, add_zero]
    rfl
  have eq (j) : z j = (a j).ag + (0 + x) := by rw [show z j = _ from add_zero _,zero_add]
  have free (j) : Free P.U (a j).ag (0+x) := by rw [zero_add]; exact (b j).1
  obtain ⟨g,vv,m,c⟩ := currency k.supply k.seed P.v.mask (fun e => (f e).shoot) (0+x).w
  let d (j) : P.EdgeL (v j) (P.inclL.obj (w j)) :=
    ⟨sow g (a j) (z j),(y j).ge,vv.permitsSow.sow (eq j) (free j)⟩
  refine ⟨w,d,fun j => ?_,fun j => ⟨(y j).symm,sowFoil g (eq j) (free j) m ?_⟩,fun e => ?_⟩
  · change q ((a j).ag + x + 0)
    rw [add_zero]
    exact p.addL (v j).prop.toReadyL r (h j) ok (b j).1
  · rw [zero_add, ← n]
    exact r.width.le
  · refine ⟨⟨((f e).shoot.plus x).plus 0, by rw [y,y]; exact (f e).width, ?_⟩, k.square ?_⟩
    · refine permits.plus (G := Guard.ofRegion P.H.region) ?_
        (.symm (.zero ..)) (.symm (.zero ..))
      exact permits.plus (f e).supports (b _).1 (b _).1
    · rw [← Shoot.mx_seq, ← Shoot.mx_seq]
      exact ((f e).shoot.sow_square g (c e) (.symm (.zero ..)) (free _) (free _)).mx

theorem chords : Chords P where
  finite _ _ _ _ v s t f :=
    let ⟨_,d,_,g,e⟩ :=
      k.shift ⟨k.soil.patch, fun _ _ _ _ _ => trivial⟩ v s t f (fun _ => trivial)
    ⟨_,d,g,e⟩
  trim _ p i h :=
    let ⟨_,d,g,e,_⟩ := k.shift p (fun _ : Unit => i) Empty.elim Empty.elim
      (fun e => e.elim) (fun _ => h)
    ⟨_,g (),d (),e ()⟩

end Bandstand

lemma Chords.solo (h : Chords P) (i : P.VL) :
    ∃ j : P.V, ∃ f : P.EdgeL i (P.inclL.obj j), Gilt P f :=
  let ⟨_,d,g,_⟩ := h.finite Unit Empty (fun _ => i) Empty.elim Empty.elim (fun e => e.elim)
  ⟨_,d (),g ()⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
