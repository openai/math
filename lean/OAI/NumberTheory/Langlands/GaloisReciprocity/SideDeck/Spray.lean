module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Premium
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Pack
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Spray of source pairs at a single target and station

Given a fair side deck, this gives the `Gathers` bound of CameraAPI.
Given a target pair of cuts y ≤ x and active sources in apart slots, the
intersections with x are independent modulo specialized y (by orbital
masks of the source slots, switching panes on pairs). `spray` combines
this packing with transfer by auxiliary shuttle on the target aperture,
to charge the differences against a single-station specialization
premium at a width fitting just the target. We then sum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open Langlands

open Langlands.ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

variable {J : Type}

private theorem apartForm (s : Side) (h : U.Apart V) :
    ∀ᵐ z ∂K.κ, s.form U.thick z = 0 ∨ s.form V.thick z = 0 := by
  cases s
  · exact h
  · unfold Shape.Apart at h
    apply ((Measure.measurePreserving_inv K.κ).quasiMeasurePreserving.ae h).mono
    intro z hz
    rcases hz with l | l
    · exact .inl (by simp [Side.form_high, Profile.dual, l])
    · exact .inr (by simp [Side.form_high, Profile.dual, l])

private theorem commonBand (valid : k.Valid) (hd : d.Valid K)
    {U : J → Shape K} (hx : X.Short) (hu : ∀ j, (U j).Short)
    (area : ∀ j, d.area (U j) X ≠ 0) (s : Side) :
    ∃ a b, b-a < logPrime d.p ∧ ∀ j, InBand K (s.form (U j).thick) a b := by
  have low : ∃ a b, b-a < logPrime d.p ∧ ∀ j, InBand K (U j).thick a b := by
    obtain ⟨a, hx⟩ := hx
    refine ⟨_, _, ?_, fun j => valid.align (Y := U j) (d.valid_flip K |>.mpr hd) hx (hu j)
      (by simpa using area j)⟩
    linarith [tapeBandwidth_lt_logPrime d.p]
  cases s
  · exact low
  · obtain ⟨a,b,l,h⟩ := low
    exact ⟨-b, -a, by linarith, fun j => (h j).dual⟩

private theorem signal {p : Nat.Primes} {a b : ℝ}
    (G : J → Profile K.G) (band : ∀ j, InBand K (G j) a b) (l : b-a < logPrime p)
    (apart : Pairwise fun i j => ∀ᵐ z ∂K.κ, G i z = 0 ∨ G j z = 0) (i : J) :
    ∃ M : k.Mask p, k.Orbital p M ∧
      (∀ e, ∀ᵐ z ∂K.κ, G i z ≠ 0 → z ∈ M e) ∧
      (∀ j, j ≠ i → ∀ e, ∀ᵐ z ∂K.κ, G j z ≠ 0 → z ∉ M e) := by
  unfold InBand at band
  let u := {z : K.Z | G i z ≠ 0 ∧ z.1.toAdd ∈ Set.Icc a b}
  have mu : MeasurableSet u :=
    (measurableSet_eq_fun (G i).measurable measurable_const).compl.inter
      (measurableSet_Icc.preimage continuous_fst.toAdd.measurable)
  refine ⟨_, .shadow mu a b l (fun z hz => hz.2), fun e => ?_, fun j ne e => ?_⟩
  · filter_upwards [band i] with z hz nz
    exact ⟨0, by rw [hop_zero]; exact ⟨nz, hz nz⟩⟩
  · filter_upwards [band j, apart ne] with z hz dis nz yes
    obtain ⟨q, h, h'⟩ := yes
    rw [hop_time] at h'
    have eq : q = 0 := index_unique l (hz nz) (by simpa using h')
    rw [eq, hop_zero] at h
    exact h (dis.resolve_left nz)

namespace Ready

variable (r : D.Ready)
variable {W : ℝ} {Y : J → Shape K}
variable (hd : d.Valid K) (hx : X.Short) (hy : ∀ j, (Y j).Short)
variable (apart : Pairwise fun i j => (Y i).Apart (Y j))
variable (area : ∀ j, d.area (Y j) X ≠ 0)
variable (sets : ∀ j, d.Setting k s (Y j) X W t)
variable (z : ∀ j, (F.slot (Y j)).Cut A) (x y : (F.slot X).Cut A)
include r hd hx hy apart area sets

local notation "C" => b.r.tile A
local notation "Q" j:arg => D.pair d W t (z j) x
local notation "Zone" => k.Zoned C W d.p (-t) 0 (s.form X.thick)

private theorem mark (i : J) :
    ∃ m, (Q i) ≤ m ∧ (∀ j, j ≠ i → (Q j) ⊓ m = ⊥) ∧
      ∀ ⦃u v⦄, Zone u → Zone v → (u ⊔ v) ⊓ m = u ⊓ m ⊔ v ⊓ m := by
  obtain ⟨_,_,l,h⟩ := commonBand r.law.toValid hd hx hy area s
  obtain ⟨M,o,on,off⟩ := signal (k := k) _ h l
    (fun _ _ ne => apartForm s (apart ne)) i
  let m := k.pane C W d.p (-t) 0 (s.form X.thick) M
  have eq (j) : (Q j) ⊓ m =
      (Q j) ⊓ k.pane C W d.p (-t) 0 (s.form (Y j).thick) M := by
    symm
    apply (r.hall (sets j)).switch (fitsPair (sets j).broad.le) o
      (r.pair_le (sets j) _ _)
    rw [← pair_flip]
    exact r.pair_le (sets j).flip _ _
  refine ⟨m, inf_eq_left.mp ?_, fun j ne => ?_, ?_⟩
  · rw [eq, (r.hall (sets i)).pane_full _ _ _ o on,
      inf_eq_left.mpr (r.pair_le (sets i) _ _)]
  · rw [eq, (r.hall (sets j)).pane_empty _ _ _ o (off j ne), inf_bot_eq]
  · exact fun _ _ u v => (r.hall (sets i).flip).zone_sup u v o

variable [Fintype J]

theorem spray {q} (sh : k.Shuttle C q w W d.p (s.form X.thick))
    (hw : (s.form X.thick).mass < w)
    (v : k.Ecut C w) (meet : v ⊓ D.read x w = D.read y w)
    (catcher : ∀ j, k.rad C q w W (D.read (z j) W) ≤ v) :
    ∑ j, (rk (Q j) - rk (D.pair d W t (z j) y)) ≤
      k.premium d.p t v (D.read x w) := by
  have hp := r.law.retained hd.1
  have hW := hw.trans_le sh.le
  have yx : y ≤ x := (r.deck.read_apply_le r.slot hw).mp (meet ▸ inf_le_right)
  let B := D.sp d.p W t y
  let L := k.radWin C q w W d.p (-t) 0
  let T := k.sp C w d.p (-t) 0 v
  let U := D.sp d.p W t x ⊓ k.radBack C q w W d.p (-t) 0 T
  have f := sh.fast (-t) 0
  have adj := f.gc.galois
  have bx : B ≤ D.sp d.p W t x := r.sp_mono hp yx
  have mx : L (D.sp d.p W t x) = D.sp d.p w t x :=
    sh.sp_read _ _ (r.deck.normal x).read hw
  have mb : L B = D.sp d.p w t y :=
    sh.sp_read _ _ (r.deck.normal y).read hw
  have st := sh.station
  have mono := st.sp_mono C w (-t) 0
  have bu : B ≤ U := le_inf bx ((adj _ _).mp
    (mb.trans_le (mono (meet ▸ inf_le_left))))
  have qu (j) : (Q j) ≤ U := le_inf inf_le_right <| inf_le_left.trans <|
    (adj _ _).mp ((st.rad_sp _ _ _ _ _ _ _).trans (mono (catcher j)))
  have pack := pack (P := Zone) (fun _ _ a b => a.sup b)
    (fun j => r.zone_pair_right (sets j) _ _) (r.zone_sp hp hW y) qu bu
    (mark r hd hx hy apart area sets z x)
  have slice (j) : (Q j) ⊓ B = D.pair d W t (z j) y :=
    (inf_assoc _ _ _).trans (congrArg (_ ⊓ ·) (inf_eq_right.mpr bx))
  change ∑ j, (rk (Q j) - rk ((Q j) ⊓ B)) ≤ rk U - rk B at pack
  simp_rw [slice] at pack
  apply pack.trans
  have uv : L U ≤ T ⊓ D.sp d.p w t x :=
    le_inf ((adj _ _).mpr inf_le_right) ((f.mono inf_le_left).trans_eq mx)
  have small : U ≤ k.aper C W d.p (-t) 0 (s.form X.thick) :=
    inf_le_left.trans (r.sp_le hp hW x)
  rw [premium, meet, ← f.rank_eq small, ← f.rank_eq (bu.trans small)]
  exact sub_le_sub (rk_mono uv) (congrArg rk mb.symm).le

end Ready

theorem Ready.gathers (r : D.Ready) (fair : D.Fair) : D.Gathers := by
  classical
  intro X hx rx ι J _ _ d hd inj Y hy ry apart A x y z fz w hw v meet cap
  let h := k.ht (b.r.tile A) w
  by_cases fin : h v + h (D.read x w) = ⊤
  · exact le_top.trans_eq fin.symm
  have fin' := (r.law.unpaid v (D.read x w)).trans_lt (Ne.lt_top fin)
  rw [meet] at fin'
  have fx := (r.paid_iff rx hw x).mp
    ((EReal.add_ne_top_iff_ne_top₂ (ht_ne_floor _) (ht_ne_floor _)).mp fin).2
  have fy := (r.paid_iff rx hw y).mp
    ((EReal.add_ne_top_iff_ne_top₂ (ht_ne_floor _) (ht_ne_floor _)).mp fin'.ne).2
  have hp (i) := r.law.retained (hd i).1
  let e i j := F.hit (d i) (z i j) x - F.hit (d i) (z i j) y
  suffices g : ∀ᶠ t in atTop, ∀ i, ∑ j, e i j ≤ k.premium (d i).p t v (D.read x w) by
    obtain ⟨t,gt⟩ := g.exists
    have l := r.law.pays _ hp inj t _ _ _ gt
    rw [meet] at l
    exact l
  apply eventually_all.mpr
  intro i
  let active j := (d i).area (Y i j) X ≠ 0
  let I := Subtype active
  have width : ∀ᶠ W in atTop, ∀ j : I,
      ∀ᶠ t in atTop, (d i).Setting k s (Y i j) X W t := eventually_all.mpr fun j =>
    (r.law.aims (hd i) (hy i j) hx j.2).eventually_wide
  obtain ⟨W,c,wide,le⟩ := (cap.and (width.and (eventually_ge_atTop w))).exists
  obtain ⟨q,hq,grab,make⟩ := (r.law.frequently_retained.and_eventually
    (c.and (r.law.cof_shuttle (b.r.tile A) (hp i) (s.form X.thick)))).exists
  filter_upwards [eventually_all.mpr wide] with t ht
  have spray := r.spray (J := I) (hd i) hx (Y := fun j => Y i j) (fun _ => hy _ _)
    (fun _ _ ne => apart i (ne ∘ Subtype.ext)) (fun j => j.2) ht (fun j => z i j) x y
    (make hq hw.le le) hw v meet (fun _ => grab hq i _)
  refine le_trans (le_of_eq ?_) spray
  calc
    _ = ∑ j : I, e i j := by
      symm
      apply Fintype.sum_of_injective _ Subtype.val_injective
      · intro j off
        have zero : (d i).area (Y i j) X = 0 := by
          by_contra ne
          exact off ⟨⟨j, ne⟩, rfl⟩
        simp [e, Surface.hit, zero]
      · exact fun _ => rfl
    _ = _ := Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· - ·) (fair (ht j) (ry _ _) rx _ _ (fz _ _) fx)
        (fair (ht j) (ry _ _) rx _ _ (fz _ _) fy)

end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
