module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Dispersion
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Crossing rulers

A synchronized pair of rulers at bare and paid years, both valid,
give a scan at the paid ruler with respect to the stencil on the bare
side. This is how, despite the width-only road having paid arrows,
we can hear *bare* prices on the bare-year seeds.

The match here goes in the direction opposite to the login
slides convention. On the door image lives agree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open _root_.CategoryTheory DG

section
variable {G : Graph} {A T : Type} [SmallCategory A] [SmallCategory T]
  {R S : Roll G T A}

def flipMatch (h : R.Match S) (l : ∀ i t, R.live i t → S.live i t) : S.Match R where
  live := l _ _
  iso i t u := (h.iso i t (l i t u)).symm
  test i _ _ k u v := by
    dsimp
    rw [← cancel_epi (h.iso i _ (l i _ u)).hom]
    rw [← h.test_assoc i k (l i _ u) (l i _ v)]
    simp
  edge e t u v := by
    dsimp
    rw [← cancel_epi (h.iso _ t (l _ t u)).hom]
    rw [← h.edge_assoc e t (l _ t u) (l _ t v)]
    simp

def viaMatch {K : Type} [SmallCategory K] (h : R.Match S) (f : K ⥤ T) :
    (R.via f).Match (S.via f) where
  live := h.live
  iso i _ := h.iso i _
  test i _ _ k := h.test i (f.map k)
  edge e _ := h.edge e _

end
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Rees Teller Wall Emission

set_option autoImplicit false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {r : Roster} {S : Wall.Shape r}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {p : x.Wide} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}

open DG _root_.CategoryTheory Lab
variable [Serre.Available.{0}] {w : Kiosk (x.machine m)}

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {l : Stencil σ F}
  {g : Ruler (x.machine m) Q.Yaw (Probe.Line ℚ d)}

abbrev bill (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  (x.stage U).bill F m

variable (D w g l) in
def Double :=
  ∃ a : Abacus (x.machine m) Idle (Probe.Line ℚ d),
    a.Valid (bill x U F m) l 1 (.id _) ∧
    ∃ e : AF (bill x U F m).reader.heart.C D.paint.bill.reader.heart.C,
      e.Scales 1 ∧ Nonempty
        (((a.roll (bill x U F m)).post e.inRoll).Match (crossedRoll D w g))

theorem Double.slice {τ : Type} [Fintype τ] {d' : τ → ℕ}
    {f : Probe.Line ℚ d' ⥤ Probe.Line ℚ d} [f.Additive] {s : Stencil τ F}
    (dbl : Double D w l g) (c : Slicing l s f) :
    Double D w s (rulerSlice f g) :=
  let ⟨_,valid,_,scales,⟨mat⟩⟩ := dbl
  ⟨_, valid_slice c valid,_, scales,⟨viaMatch mat f⟩⟩

theorem Double.scans [DayLaw] [Probe.PricingAPI] [Test.RFLaw] [CanvasLaw]
    [CastLaw] (dbl : Double D w l g) (h : D.Fits b j) :
    Scans D w g l := by
  obtain ⟨_,valid,_,scales,⟨mat⟩⟩ := dbl
  have z := (h.age.choose_spec.polished.feeds .direct valid).post scales one_pos
  rw [one_mul] at z
  exact z.restrict mat

variable [DepositLaw] [LoginLaw]

-- Use Dawn to compare sheets; here invoking the login directly
-- rather than depending on the counter-transit API.
theorem greeting (h : D.Fits b j) :
    Nonempty (Welcome (R := (x.machine m).R) (bill x U F m) D.paint.bill 0) := by
  obtain ⟨log⟩ := (LoginLaw.logins ..).dawn h.served.dawn
  refine ⟨⟨_, _, log, le_rfl, le_rfl, ?_, Playbill.awake _⟩⟩
  intro w _ hw
  change F.White w at hw
  exact h.healthy.live_hor hw.supports hw.nonneg (white_ne_zero h.one hw)

theorem slider_double [DayLaw] {a : Abacus (x.machine m) Idle (Probe.Line ℚ d)}
    {s : Stencil σ Q.ι} (h : D.Fits b j)
    (v : a.Valid (bill x U F m) l 1 (.id _))
    (u : (Abacus.mk w.left g).Valid D.paint.bill s 1 D.door)
    (z : Slider (R := (x.machine m).R) (bill x U F m) D.paint.bill 0 D.door
      a (Abacus.mk w.left g)) : Double D w l g := by
  obtain ⟨q⟩ := greeting h
  have p := h.age.choose_spec.polished
  have k := h.served.polished
  refine ⟨_,v,_,q.login.scales,⟨flipMatch (q.slides z p.basic k.basic
    (v.loaded p.toSetup) (u.loaded k.toSetup)) ?_⟩⟩
  intro i t alive
  change D.paint.bill.edict.head.Live
    ((Abacus.mk w.left g).plate D.paint.bill (D.door.obj i) t).tag at alive
  rw [← z.plate i t] at alive
  exact (k.basic.heading.bright alive).1

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open _root_.CategoryTheory DG Probe Lab

variable {σ : Type}

def stripe (z : Unit → ℚ) (i : Option σ) := i.elim (z ()) fun _ => 0

def tip (d : Option σ → ℕ) (_ : Unit) := d none

structure Spoke {d : Option σ → ℕ}
    (f : Line ℚ (tip d) ⥤ Line ℚ d) [f.Additive] : Prop where
  obj (t) : f.obj t = bundle d (stripe t.level)
  koszul (x i) {h : ℚ} (hh : 0 ≤ h) :
    ∃ y j, (cpx.map f).obj (ks (tip d) x i hh) = ks d y j hh

variable {ι : Type} [Fintype σ] {d : Option σ → ℕ}

theorem Spoke.slicing {f : Line ℚ (tip d) ⥤ Line ℚ d} [f.Additive]
    (h : Spoke f) (s : Stencil (Option σ) ι) :
    Slicing s ⟨s.origin,fun _ => s.dir none⟩ f where
  koszul := h.koszul
  label x := by
    rw [h.obj]
    simp [Stencil.label,Stencil.mat,Euler.columns_apply,Fintype.sum_option,stripe]

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Rees Teller Wall Emission

set_option autoImplicit false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {r : Roster} {S : Wall.Shape r}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {p : x.Wide} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}

open DG _root_.CategoryTheory Lab
variable [Serre.Available.{0}] {w : Kiosk (x.machine m)}

open Shuttle
variable [DayLaw] [TicketLaw] [MintLaw] [Probe.PricingAPI] [Test.RFLaw] [CanvasLaw]
  [CastLaw]

theorem of_fan {d : Option F → ℕ} {g : Ruler (x.machine m) Q.Yaw (Probe.Line ℚ d)}
    {l : Stencil (Option F) F} {s : Stencil (Option F) Q.ι}
    (h : D.Fits b j) (ph : ∀ i, 0 < H i)
    {f : Probe.Line ℚ (tip d) ⥤ Probe.Line ℚ d} [f.Additive] (j0 : Spoke f)
    (double : Double D w l g) (zero : l.origin = 0) (ho : l.dir none = H)
    (c : g.Calibrated D.layer s)
    (yaw : ∀ t, (g.tag t).yaw = 0)
    (wg : ∀ t, (g.tag t).width = fan (pod D H) t.level) :
    SunReady (pod D H) (seat x U F m w) (D.office.reader U) (x.chime U F m H) := by
  refine two_scan h ph (calibrated_slice (j0.slicing s) c) c
    (fun t => yaw (f.obj t)) yaw ?_ wg ?_ ?_ (double.scans h)
  · intro t
    change (g.tag (f.obj t)).width = _
    rw [wg,j0.obj,fan]
    change F.extend (fun i => (∑ j : Option F, stripe t.level j) * H i + stripe t.level (some i)) = _
    rw [← map_smul]
    simp [Fintype.sum_option,stripe,Pi.smul_def]
  · intro t
    exact (congrArg g.sheet (j0.obj t)).symm
  · simpa only [zero,ho] using (double.slice (j0.slicing l)).scans h

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT
set_option autoImplicit false

variable {F : Face}

def gust (H : F → ℚ) (j : Option F) : Qty :=
  F.extend (fun i => H i + if j = some i then 1 else 0)

lemma gust_pack (H : F → ℚ) : F.pack (gust H none) = H := by
  rw [gust,F.pack_extend]; simp

lemma gust_ok {H : F → ℚ} (p : ∀ i, 0 < H i) (h : F.HasOneSlot)
    (j : Option F) : F.Sunray (gust H j) := by
  have u (i) : 0 < H i + if j = some i then 1 else 0 :=
    add_pos_of_pos_of_nonneg (p i) (by split <;> simp)
  refine ⟨F.supports_extend _, Face.extend_nonneg (fun i => (u i).le), ?_⟩
  intro e
  obtain ⟨r,eF⟩ := h
  obtain ⟨a,ha,-⟩ := Finset.mem_image.mp (show r ∈ F.slots by simp [eF])
  let i : F := ⟨a,ha⟩
  exact (u i).ne' (by simpa [gust] using congrFun e i.val)

lemma sum_gust (H : F → ℚ) (t : Option F → ℚ) :
    ∑ j, t j • gust H j = F.extend (fun i => (∑ j, t j) * H i + t (some i)) := by
  simp only [gust, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Pi.smul_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul]

theorem gust_tag {I D : Type} [AddCommGroup D]
    (H : F → ℚ) (t : Option F → ℚ) :
    let z : Entry I D := 0 + ∑ j, (gust H j).path (t j)
    z.width = F.extend (fun i => (∑ j, t j) * H i + t (some i)) ∧ z.yaw = 0 := by
  dsimp only
  rw [zero_add]
  let w : Entry I D →+ Qty := ⟨⟨Entry.width,rfl⟩,fun _ _ => rfl⟩
  let y : Entry I D →+ D := ⟨⟨Entry.yaw,rfl⟩,fun _ _ => rfl⟩
  constructor
  · exact (map_sum w _ _).trans (sum_gust H t)
  · exact (map_sum y _ _).trans (Finset.sum_eq_zero fun _ _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
