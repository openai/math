module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Stamper

/-!
# The take rack

* uniforms through all years;
* arithmetic realization after lag;
* safety from ordinary coverage and routed pricing coverage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Rates _root_.Filter
open Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type}

structure Rack (z : I → Badge → ℕ) (A : Badges) where
  take : Take
  reserve : Reserve
  split : take.Splits A ⊤ reserve
  m : I → Micro
  uniform i : take.Uniform (lens (z i)) (m i)

namespace Rack

open CategoryTheory.Langlands

variable {z : I → Badge → ℕ} {A : Badges} (r : Rack z A)
  {B : Backdrop} {T : I → WireSys B.N}

abbrev stock (i) := r.take.stock Badge.chip (r.m i)

abbrev gate (S : FieldSetup F) (B : Backdrop) (i) :=
  r.split.gate B.rates S.chassis Badge.chip (r.uniform i)

abbrev Tour (S : FieldSetup F) (f : Face) :=
  ∀ i, Gallery S f (r.stock i)

variable {f : Face} {t : Tuner}
  (g : r.Tour S f) (φ : ∀ i, Broadcast S B (T i) f t)

def send : ∀ i, B.Cuts S (T i) (A.withZoom (z i)) :=
  fun i => (g i).send (φ i) (r.gate S B i)

variable [GenericKit.{0}] [VelocityKit.{0}]
  (p : Notary.Claim S T)

abbrev Conductor :=
  ∀ j : p.run.Log, Optic p.o S (r.stock j.1)

variable {p}

abbrev reveal (a : r.Conductor p) (j : p.run.Log) :
    Camera (p.o.bundle S (A.withZoom (z j.1))) :=
  (a j).addOn (p.o.rep.solder (r.gate S B j.1))

abbrev tracks (p : Notary.Claim S T) (j : p.run.Log) :=
  r.split.tracks (p.run.land p.limit z) j (r.m j.1)

abbrev Booth (p : Notary.Claim S T) (f : Face) :=
  ∀ j, (p.run.site j).Center f → Prop

variable (U : UFrame I) (H : Booth p f)

def Plays (a : r.Conductor p) (t : Tuner) :=
  ∀ᶠ j in (p.run.during U).f,
    ∃ c, H j c ∧ (g j.1).Prudent t c (a j) ∧ (g j.1).Shows t c (a j)

def Booth.Screen (z₀ : ℝ) :=
  ∀ᶠ i in U.f, ∃ c, (φ i).Screen (p.run i) c z₀ ∧ ∀ᶠ j in (p.run i).U.f, H ⟨i,j⟩ (c j)

def Fits (B : Backdrop) (t : Tuner) (z₀ : ℝ) :=
  ∀ᶠ i in U.f, ∀ q ∈ g i, q.Fits B t z₀

variable {r g φ U H}

lemma plays {z₀} (s : H.Screen φ U z₀) (e : r.Fits g U B t z₀) :
    ∃ a, r.Plays g U H a t ∧
      p.run.Takes U (r.send g φ) (fun j => (r.reveal a j).cut) := by
  let Good (i) (a : (p.run i).I → Optic p.o S (r.stock i)) :=
    (p.run i).Shadow (r.send g φ i)
      (fun j => ((a j).addOn (p.o.rep.solder (r.gate S B i))).cut) ∧
    ∀ᶠ j in (p.run i).U.f, ∃ c, H ⟨i,j⟩ c ∧ (g i).Prudent t c (a j) ∧ (g i).Shows t c (a j)
  have h : ∀ᶠ i in U.f, ∃ a, Good i a := by
    filter_upwards [s,e] with i hi he
    obtain ⟨c,hc,hh⟩ := hi
    obtain ⟨a,h,ha⟩ := (g i).plays hc he (r.gate S B i)
    exact ⟨a, h, (hh.and ha).mono fun _ q => ⟨_,q⟩⟩
  choose! a ha using fun i (h : ∃ a, Good i a) => h
  exact ⟨fun j => a j.1 j.2,
    U.eventually_bind.mpr <| h.mono fun i hi => (ha i hi).2,
    h.mono fun i hi => (ha i hi).1⟩

variable (p z A)

abbrev full := p.run.cap p.limit z A
abbrev sites := (p.run.land p.limit z).poses A

variable {z A} (r)
abbrev rest :=
  (p.run.land p.limit z).capsule (fun _ => p.o.vox) B.gears r.reserve A


lemma mass (j) : (full z A p).mass j = (r.stock j.1).bill * (r.rest p).mass j := by
  dsimp only [full,Mission.Run.cap,Terrain.cap,rest,Station.capsule]
  rw [← mul_assoc]
  exact congrArg (· * _) (r.split.mass Badge.chip (r.uniform _))

lemma unit (j) : (full z A p).unit j = (r.stock j.1).bill * (r.rest p).unit j :=
  r.split.unit _ _ _ (r.uniform _)

lemma cut (j) (X) :
    (full z A p).cut j X =
      ((gen p.o.C).map (p.o.rep.solder (r.gate S B j.1)).hom).push
        (((r.stock j.1).coupon p.o.vox (r.tracks p j X)).tensor ((r.rest p).cut j X)) :=
  (r.split.solder (R := B.rates) ⟨_,_,p.o.choir,p.o.rep,p.o.vocal⟩
    (p.run.land p.limit z) j (r.uniform _) X).symm

variable {r p}

lemma leak (a : r.Conductor p) (j) (X) (d) :
    rk ((r.reveal a j).push d (genRed d ((full z A p).cut j X))) =
      rk (Optic.image (a j) d (r.tracks p j X)) * rk ((r.rest p).cut j X) := by
  rw [r.cut]
  exact Camera.addOn_leak ..


open _root_.Topology

variable (r g U)

def Thin :=
  Tendsto (fun i => (g i).card * super (r.m i)) U.f (𝓝 0)

def Guards (t : Tuner) (H : Booth p f) :=
  ∀ b > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ j in (p.run.during U).f,
    ∀ c, H j c → ∀ D ≥ b, ∀ X ∈ (p.lease z A).area j D,
      ∀ q ∈ g j.1, ∀ a : Optic p.o S (r.stock j.1), q.Acts t c a →
        rk (Optic.image a (p.u*D) (r.tracks p j X)) ≤ (r.stock j.1).toll (C * D)

variable {r g U}

lemma Plays.shades {a}
    (h : r.Plays g U H a t) (e : r.Thin g U) (w : r.Guards g U t H)
    (v : (r.rest p).Valid (p.run.during U))
    {b : ℝ} (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in (p.run.during U).f,
      ∀ D ≥ b, ∀ X ∈ (p.lease z A).area j D,
        rk ((r.reveal a j).push (p.u*D) (genRed _ ((full z A p).cut j X))) ≤
          ε * (full z A p).mass j * D := by
  obtain ⟨k,k0,hk⟩ : ∃ k ≥ (0:ℝ), ∀ᶠ j in (p.run.during U).f,
      ∀ X, rk ((r.rest p).cut j X) ≤ k * (r.rest p).mass j := by
    obtain ⟨k,hk⟩ := v.cut_le
    exact ⟨max k 0,le_max_right ..,hk.mono fun j hj X => (hj X).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ((r.rest p).mass_pos j).le)⟩
  obtain ⟨C,hC,vv⟩ := w b hb
  have m := (p.run.down U).tendsto.eventually
    ((Tendsto.mul_const (C*k) e).eventually (ge_mem_nhds (by rw [zero_mul]; exact he)))
  filter_upwards [vv,h,hk,m] with j h1 h2 h3 h4 D hd X hx
  change (g j.1).card * super (r.m j.1) * (C*k) ≤ ε at h4
  obtain ⟨c,hc,pd,-⟩ := h2
  have z := pd _ _ _ (h1 c hc D hd X hx)
  rw [leak]
  refine (mul_le_mul z (h3 X) (rk_nonneg _) ((rk_nonneg _).trans z)).trans ?_
  rw [Stock.toll]
  have hd' := hb.trans_le hd
  calc
    _ = ((g j.1).card * super (r.m j.1) * (C*k)) *
        ((r.stock j.1).target * (r.rest p).mass j) * D := by ring
    _ ≤ _ := by
      rw [r.mass]
      have ht := (r.rest p).mass_pos j
      gcongr
      exact Stock.target_le_bill _

variable (z A p U)

def Tiered :=
  ∀ b > (0:ℝ), ∃ n, ∀ᶠ j in (p.run.during U).f,
    ∀ D ≥ b, ∀ X ∈ (p.lease z A).area j D, X.Tier n

variable {z A p U}

lemma Plays.safe {a} (h : r.Plays g U H a t)
    (e : r.Thin g U) (w : r.Guards g U t H)
    (v : (r.rest p).Valid (p.run.during U))
    (pos : 0 < p.u) (tier : Tiered z A p U)
    {x} (hits : p.run.Hits U p.limit z A x) :
    (p.lease z A).job.Safe (p.run.during U) p.u
      (fun j => (r.reveal a j).sieve (x j)) := by
  intro b hb ε he
  obtain ⟨n,hn⟩ := tier b hb
  filter_upwards [hn,hits n (ε/2/p.u) (by positivity),h.shades e w v hb (half_pos he)]
    with j ht hh hs D hd
  rintro _ ⟨X,hx,rfl⟩
  have hi := hh ((full z A p).cut j X) ⟨X,⟨ht D hd X hx,hx.2⟩,rfl⟩
  change _ ≤ ε/2/p.u * (full z A p).mass j at hi
  have pw := (mul_pos pos (hb.trans_le hd)).le
  refine (Camera.guard ..).trans ((add_le_add
    ((PointJob.scaledGap _ _ pw).trans (mul_le_mul_of_nonneg_left hi pw))
    (hs D hd X hx)).trans_eq ?_)
  change _ = ε * (full z A p).mass j * D
  field_simp; ring
