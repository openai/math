module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.RControl
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.BUP.Assemble
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Tilt recovery

Window-control estimates for a functor at any tilted approach angle descend
through limits as closed inequalities. Use the book to have actual prices
at the limit, so taking both tilt limits implies a display there.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt

open Langlands
open Langlands.DG _root_.Filter Topology CategoryTheory

variable {I ι : Type} {U : UFrame I} {C D : DGCat.{0}} [Stable C] [Stable D]

private def power (U : UFrame I) (P : Price C.triCat) (f : C.Obj → Fare) :
    BUP U (fun _ => C) where
  Bulk X := (∃ a b, ∀ᶠ i in U.f, P.Ioc a b (X i)) ∧ (∃ k, ∀ᶠ i in U.f, (f (X i)).m ≤ k)
  Neg X := Tendsto (fun i => (f (X i)).m) U.f (𝓝 0)

private def Reads (U : UFrame I) (P : Price C.triCat) (f : C.Obj → Fare) :=
  let K := power U P f
  K.Valid ∧ ∃ R : Price K.cat.triCat, R.Complete ∧
    ∀ X : K.pre.Obj, Tendsto (fun i => f (X.1 i)) U.f (𝓝 (R.fare (K.ob X)))

private theorem ordinary [BUP.Law] [U.CI] (P : Price C.triCat) :
    Reads U P P.fare := by
  have m : (power U P P.fare).MatchesNow (fun _ => P) :=
    ⟨True.intro, fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩, fun _ _ => .rfl⟩
  refine ⟨m.valid, _, m.complete, fun X => ?_⟩
  have b := m.bulk.mp X.2
  apply Fare.tendsto_mk
  · rw [Price.fare_m, m.mass]; exact b.tendsto_mass
  · rw [Price.fare_Z, m.charge]; exact b.tendsto_Z
  · intro p
    rw [Price.fare_r, m.r]
    exact b.tendsto_r _

private theorem boundary [BookLaw] [U.CI] [Finite ι]
    {L : Lab ι} {P : L.Chart C.triCat} {d z} (h : P.Bench d) (hz : z ∈ L.ctube) :
    Reads U (P.price L.base) (P.fare z) := by
  let B : Catalog U L :=
    ⟨fun _ => ι, fun _ => L, fun _ => { C, P }, fun _ => Route.const ι z, fun _ => 1⟩
  have bid : B.bid L.base = fun _ => P.fare z :=
    funext fun _ => funext fun _ => one_smul ℝ _
  have g : B.InPrint d (Press.ofBUP (power U (P.price L.base) (P.fare z))) := by
    refine ⟨⟨inferInstance,inferInstance,.of_forall fun _ =>
      ⟨inferInstanceAs (Finite ι),h,Route.safe_const L hz,zero_lt_one⟩⟩, ⟨?_,?_⟩⟩
    · intro X
      constructor
      · exact fun j => ⟨j.1,by rw [bid]; exact j.2⟩
      · intro j
        have k := j.mass
        rw [bid] at k
        exact ⟨j.band,k⟩
    · intro X _
      rw [Catalog.Neg, bid]
      rfl
  refine ⟨g.valid, _, g.complete L.base_mem, fun X => ?_⟩
  have t := g.fare (L.tube_subset_ctube L.base_mem) X
  rw [bid, g.bench.fare_eq L.base_mem] at t
  exact t

open Langlands.Probe

private def Slip (e : ℕ) (τ : ℂ) (k : ℝ) (a b : Fare) : Prop :=
  b.m ≤ k * a.m ∧ Price.RControl (e * angle τ 0) (e * (1-angle τ 0)) k a.r b.r

private theorem slip_lim {e τ k} {l : Filter I} [l.NeBot] {f g} {a b : Fare}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, Slip e τ k (f i) (g i)) :
    Slip e τ k a b :=
  ⟨le_of_tendsto_of_tendsto hg.fare_m (hf.fare_m.const_mul k) (h.mono fun _ h => h.1),
    Price.RControl.lim (tendsto_pi_nhds.mpr hf.fare_r) (tendsto_pi_nhds.mpr hg.fare_r)
      (h.mono fun _ h => h.2)⟩

private theorem reflect {P : Price C.triCat} {Q : Price D.triCat}
    {G : C.triCat ⥤ D.triCat} {e : ℕ} (r : P.Regular) (ex : TriCat.Exact G)
    (charge : ∀ X, Q.Z (G.obj X) = P.Z X)
    (s : ∀ τ : ℂ, 0 < τ.im → ∃ k, ∀ X, Slip e τ k (P.fare X) (Q.fare (G.obj X))) (X) :
    Q.fare (G.obj X) = P.fare X := by
  suffices P.Display Q G from Fare.ext (this.mass _) (this.charge _) (fun _ => this.r _ _)
  obtain ⟨k,t⟩ := s Complex.I (by simp)
  refine (Price.Sends.strict_of_regular (K := k) ?_ ex r (fun X => (t X).1)).display ex charge
  have lim (x : ℝ) : Tendsto (Complex.mk x) (𝓝[>] 0) (𝓝 ↑x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (show Continuous (Complex.mk x) by
        rw [show Complex.mk x = (fun y : ℝ => x + y * Complex.I) by
          funext y; apply Complex.ext <;> simp]
        fun_prop).continuousAt
  have pos (x : ℝ) : ∀ᶠ y in 𝓝[>] 0, 0 < (Complex.mk x y).im :=
    self_mem_nhdsWithin
  constructor
  · intro p Y h
    rw [Q.ge_iff_r]
    intro q hq
    have v := ((angle_lim_right (lim 1) (x := 0) (by norm_num)).const_mul (e:ℝ)).const_sub p
    rw [mul_zero] at v
    obtain ⟨y,hy,l⟩ := ((pos 1).and (v.eventually (lt_mem_nhds hq))).exists
    obtain ⟨_,g⟩ := s _ hy
    exact Q.ge_iff_r.mp ((g Y).2.ge h) q l
  · intro p Y h
    rw [Q.low_iff_r]
    intro q hq
    have v := (((angle_lim_left (lim (-1)) (x := 0) (pos _) (by norm_num)).const_sub 1).const_mul
      (e:ℝ)).const_add p
    rw [sub_self, mul_zero] at v
    obtain ⟨y,hy,l⟩ := ((pos (-1)).and (v.eventually (gt_mem_nhds hq))).exists
    obtain ⟨_,g⟩ := s _ hy
    exact Q.low_iff_r.mp ((g Y).2.low h) q l

private theorem recover {P : Price C.triCat} {f : C.Obj → Fare}
    {Q : Price D.triCat} (F : Strict C D)
    {e : ℕ} (src : Reads U P f) (tgt : Reads U Q Q.fare)
    (band : ∀ a b, ∃ c d, ∀ X, P.Ioc a b X → Q.Ioc c d (F.obj X))
    (charge : ∀ X, Q.Z (F.obj X) = (f X).Z)
    (s : ∀ τ : ℂ, 0 < τ.im → ∃ k, 0 ≤ k ∧ ∀ X, Slip e τ k (f X) (Q.fare (F.obj X)))
    (W) : Q.fare (F.obj W) = f W := by
  let K := power U P f
  let L := power U Q Q.fare
  obtain ⟨hK,A,rA,vA⟩ := src
  obtain ⟨hL,B,-,vB⟩ := tgt
  obtain ⟨k,hk,m⟩ := s Complex.I (by simp)
  -- Assemble F descends to G
  let fam (i) := (F.comp (K.eval i)).enh
  have bulk (X : K.pre.Obj) : L.Bulk (fun i => (fam i).ob X) := by
    obtain ⟨⟨a,b,y⟩,⟨n,z⟩⟩ := X.2
    obtain ⟨c,d,t⟩ := band a b
    exact ⟨⟨c,d,y.mono fun _ => t _⟩,
      k*n, z.mono fun i hi => (m (X.1 i)).1.trans (mul_le_mul_of_nonneg_left hi hk)⟩
  let H := L.assemble fam bulk
  have kill (X) (hx : K.kernel X) : Limits.IsZero ((L.q.comp H).ob X) := by
    rw [DGCat.Obj.comp_ob]
    apply (hL.verdier.isZero_iff (X := H.ob X)).mpr
    unfold H
    rw [BUP.assemble_ob]
    change Tendsto (fun i => (Q.fare (F.obj (X.1 i))).m) U.f (𝓝 0)
    change Tendsto (fun i => (f (X.1 i)).m) U.f (𝓝 0) at hx
    exact squeeze_zero (fun i => Q.mass_nonneg _) (fun i => (m _).1)
      (by simpa using hx.const_mul k)
  obtain ⟨G,⟨g⟩⟩ := hK.verdier.desc (L.q.comp H) kill
  have lim (X : K.pre.Obj) :
      Tendsto (fun i => Q.fare (F.obj (X.1 i))) U.f (𝓝 (B.fare (G.ob (K.ob X)))) := by
    let i : G.ob (K.ob X) ≅ L.ob (H.ob X) := (vert L.cat X).h.mapIso g
    rw [B.fare_iso i]
    have t := vB (H.ob X)
    conv at t =>
      arg 1
      unfold H
      rw [BUP.assemble_ob]
    exact t

  -- Limit functor has sharp phases and cost
  have eq (X) : B.fare (G.h.obj X) = A.fare X := by
    refine reflect (e := e) rA.regular G.exact ?_ ?_ X
    · intro Y
      obtain ⟨Z,⟨i⟩⟩ := hK.exists_rep Y
      rw [← A.Z_iso i, ← B.Z_iso (G.h.mapIso i)]
      exact tendsto_nhds_unique_of_eventuallyEq (lim Z).fare_Z (vA Z).fare_Z
        (.of_forall fun _ => charge _)
    · intro τ hτ
      obtain ⟨k,-,m⟩ := s τ hτ
      refine ⟨k,fun Y => ?_⟩
      obtain ⟨Z,⟨i⟩⟩ := hK.exists_rep Y
      rw [← A.fare_iso i, ← B.fare_iso (G.h.mapIso i)]
      exact slip_lim (vA Z) (lim Z) (.of_forall fun _ => m _)
  obtain ⟨a,b,p⟩ := P.bounded W
  let w : K.pre.Obj :=
    ⟨fun _ => W, ⟨a,b,.of_forall fun _ => p⟩, (f W).m, .of_forall fun _ => le_rfl⟩
  calc
    _ = B.fare (G.h.obj (K.ob w)) := tendsto_nhds_unique tendsto_const_nhds (lim w)
    _ = A.fare (K.ob w) := eq _
    _ = _ := tendsto_nhds_unique (vA w) tendsto_const_nhds

public theorem law [BookLaw] [Price.InitialAPI] [BUP.Law] : TiltLaw where
  fare {ι} _ {L C D} _ _ {P d e Q F z b} h t X := by
    have inTube {τ : ℂ} (ht : 0 < τ.im) : τ • rc b ∈ L.tube := by
      rw [mem_tube, im_smul, im_rc, re_rc, smul_zero, zero_add]
      exact t.pos.smul ht
    refine recover (U := UFrame.omega) (e := e) F (boundary h t.mem)
      (ordinary Q) ?_ (fun Y => (t.charge Y).trans (h.fare_Z t.mem Y).symm) ?_ X
    · have ht : 0 < Complex.I.im := by simp
      have i := h.disp L.base_mem (show z + Complex.I • rc b ∈ L.tube by
        rw [add_comm]
        exact add_mem_tube (inTube ht) t.mem)
      intro p q
      refine ⟨p - 4*d - e * angle Complex.I 0 - 1, _, fun Y y =>
        ⟨?_, t.low ht (i.low y.2)⟩⟩
      exact (t.ge ht (i.ge ((P.price L.base).high_ge y.1))) (by simp)
    intro τ ht
    obtain ⟨c,hc⟩ := exists_gt (|τ.re| / τ.im)
    obtain ⟨k,hk,u⟩ := t.cost c (lt_of_le_of_lt (by positivity) hc)
    refine ⟨k,hk,fun Y => ?_⟩
    apply slip_lim ((h.tendsto_fare t.mem Y).comp (tendsto_lift t.mem (inTube ht)))
      tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hs' : 0 < ((s:ℂ)*τ).im := by simpa using mul_pos hs ht
    have cost := u _ hs' (by
      simp [abs_mul, abs_of_pos hs]
      rw [mul_left_comm c s]
      exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ ht).mp hc).le hs.le)
    rw [Function.comp_apply, ← Complex.coe_smul s (τ • rc b), ← mul_smul]
    refine ⟨cost Y, ?_⟩
    rw [← angle_scale τ hs 0, mul_zero]
    exact Price.rControl _ _ (by rw [← mul_add, add_sub_cancel]; positivity)
      hk F.exact (fun _ _ => t.ge hs') (fun _ _ => t.low hs') cost Y

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt
