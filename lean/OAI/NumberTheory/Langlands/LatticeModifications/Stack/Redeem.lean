module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Wide
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Compose

/-!
# Jets at actual point plaques

Using the crossing and remarking compatibility, read `Displays` at one
play giving the kernel test *with* occupancy on the actual returns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter MGL

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {f : Fleet R p} {E : Type*}
  {μ : E → f.Single}
  [HaveLocale] [ShellAPI]

section

variable {y : ℕ → S.QuakeShape} {r : Station I l y} {A : Badges} {k : ℕ}

/-- A jet/the subobject giving a quotient, representing the point
tickets at the given price and plaque+center (on each year's fleck we
use only that year's coordinate). -/
structure Redeemed (μ : E → f.Single) (r : Station I l y) (A : Badges)
    (U : UFrame I) (z : I → Fleck r.v k) (q : ℝ) (P : (pages r A μ).Pages) : Prop where
  occupied : ∃ wage, (pages r A μ).Occupied (U := U) (bird r A z q) P wage
  moored : ∀ g : Gauge U, ∃ n, ∀ᶠ i in U.f, ∀ x m, ⟨i,x⟩ ∈ bird r A z q g m → r.Quay A n i x

private lemma redeemSpot
    (hk : l.Kinematics) (hd : l.Detection)
    (ok : ∀ e, (μ e).D.choir.Valid)
    {U} (hr : r.Valid U A)
    (slots : A.slots = {k})
    (ord : (y k).Ordinary)
    {x z : Fleck r.v k} {s : I → Plaque S}
    {d : I → AutoSpace S.n F}
    (sp : ∀ᶠ i in U.f, ∃ w u, Remark.Splice w u (here r z (d i)) (recut x (s i)) i)
    (bounded : ∃ O, IsCompact O ∧ ∀ᶠ i in U.f, d i ∈ O)
    (nat : S.clock.Native p ((y k).order false) z.blot.w)
    {root} (light : z.FirstLight U root)
    {q : ℝ} (pos : 0 < q)
    {P wage} (occ : (pages r A μ).Occupied (U := U) (flit r A x q s) P wage) :
    Redeemed μ r A U (fun i => here r z (d i)) q P := by
  constructor
  · refine ⟨wage, occupancy_splice hk hd ok hr (x := fun i => recut x (s i)) ?_ occ⟩
    exact sp.mono fun _ ⟨_,_,h⟩ => ⟨_,_,h.symm⟩
  intro g
  obtain ⟨O,cp,mem⟩ := bounded
  obtain ⟨b,hb,th⟩ := g.thick
  obtain ⟨n,hn⟩ := quay_here r light nat ord (mul_pos hb (inv_pos.mpr pos)) slots cp
  refine ⟨n, ?_⟩
  filter_upwards [mem, th, hn] with i hi t h
  intro x m hx
  apply h _ hi
  exact r.spot_down A (here r z (d i)) i nat
    (mul_le_mul_of_nonneg_right t (by positivity)) hx

end

variable {a : S.QuakeShape} {b : Banner l a} {n : Bower l a}
  {m : Mode n} {Ω : Plaque S} {k : Card b m Ω} {e : Episode I l a}

abbrev reviseFare (v : Speeds S) (J : ℝ) (φ : Fare → Fare)
    {V : I → Venue l (fun _ => a)} (P : b.Plaint V) :
    (atSpeed b v J).Plaint V := ⟨P.port, φ P.q, P.c⟩

/-- A play (for `Run.recovery` or `Report.recovery`) after matched
requests return at moved addresses. Each jet used in its bill is
itself a representative at those actual point tests.

For `Law` take `v, J` unchanged and `φ` identity; for `Wide` take `v, J`
as used in the episode and `φ` the scaling in `inflate`. -/
theorem Displays.redeem
    (hk : l.Kinematics) (hdet : l.Detection)
    (ok : ∀ i, (μ i).D.choir.Valid)
    (hr : e.r.Valid e.U e.A)
    (root : b.root = n.ref)
    (ord : a.Ordinary)
    (same : ∀ᶠ i in e.U.f, b.Same (e.r.v i))
    (ht : b.Timed m k.H e.U e.r.v)
    (v : Speeds S) (J : ℝ) (φ : Fare → Fare)
    (nat : S.clock.Native p (a.order false) v)
    (good : ∀ P : b.Plaint e.r.v, P.Good e.U Ω → (reviseFare v J φ P).Good e.U Ω)
    {D : Duet (atSpeed b v J) e.r e.X e.Y μ}
    {part t} (di : Displays (e := e) part D Ω t)
    {d d'} (hd : ∀ j : k.requests, d j ∈ j.1.origins)
    {c : k.requests → b.Centers e.r.v}
    (hc : Meets k e.U c)
    (rect : Rectified k e.U d d' c)
    (bd : ∀ j, ∃ O, IsCompact O ∧ ∀ᶠ i in e.U.f, d' j i ∈ O) :
    ∃ s : k.requests → b.Stall e.r.v, k.Play e.U s ∧
      ∀ j : k.Index k.requests,
        let P := reviseFare v J φ (k.plaint s j)
        let port i := j.1.1.port (d' j.1 i)
        Redeemed μ e.r e.X e.U
          (fun i => (atSpeed b v J).left (port i) (c j.1)) P.q.1 (D.leftPage P) ∧
        Redeemed μ e.r e.Y e.U
          (fun i => (atSpeed b v J).right (port i) (c j.1)) P.q.2 (D.rightPage P) := by
  obtain ⟨c₀,g,r,sp⟩ := rect
  refine ⟨r.stall, r.play, ?_⟩
  intro j P port
  let b' := atSpeed b v J
  let R := j.1
  let home := R.1.port (d R)
  have reads : b'.Reads home := R.1.reads _ (hd R)
  have near : b'.Nears e.U (c R) := (k.good R R.2).nears k.pos k.margin root ht
    (s := ⟨home, c R⟩) (hc R)
  have G : P.Good e.U Ω := good _ (r.play.good j)
  have eq : P.c = c₀ R := r.center R
  constructor
  · have valid := hr.region part.cat.left (partition_region part)
    have mark := di.left.mark _ (G.reads.left G.nears) rfl _ G.fits.left _
      (r.follows_left R)
    refine redeemSpot hk hdet ok valid part.left ord (d := d' R)
      (z := b'.left home (c R)) ?_ (bd R) nat (reads.left near) G.fits.left.1 mark
    filter_upwards [sp R] with i hi
    obtain ⟨w,u,h,_⟩ := hi
    rw [eq]
    exact ⟨w,u,h.hw,rfl,h.masks,h.addr,h.center⟩
  · have valid := hr.region part.cat.right (partition_region part.symm)
    have mark := di.right.mark _ (G.reads.right same G.nears) rfl _ G.fits.right _
      (r.follows_right R)
    refine redeemSpot hk hdet ok valid part.right ord (d := d' R)
      (z := b'.right home (c R)) ?_ (bd R) nat (reads.right same near) G.fits.right.1 mark
    filter_upwards [sp R] with i hi
    obtain ⟨w,u,_,h⟩ := hi
    rw [eq]
    exact ⟨w,u,h.hw,rfl,h.masks,h.addr,h.center⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
