module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Seller
public import OAI.NumberTheory.Langlands.LatticeModifications.Fanfare
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Gel
import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Deal

/-!
# Static packet

At an accepted day, the seller can be fed matching geometric
economics in this form. Hidden the step choosing a Fanfare Motet
to cash out: only need backing on Arrived touches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}
namespace Day
open Crochet Insertion
variable (d : h.Day)

abbrev θ := d.D.A.depth
abbrev Bir := d.D.A.Birch
abbrev book (n : d.Bir) := n.album d.k.epoch d.D.A.D.crownMass
abbrev Piano (n : d.Bir) := n.Piano d.k.epoch d.D.A.D.crownMass


def Aroma (X : d.D.Rig) (m : Panes h) (c : ℝ)
    (x : Σ i, h.pose i) (z : X.Fingers) : Prop :=
  ∃ r : h.q.Pair, NearPair r x.2 ∧ m.Hit (d.θ*c) r ∧
    ∃ y : (h.g.scene h.g.base h.z).Framed,
      y.strings = Rise.strings (g := h.g) (z := h.z) h.g.base (fun _ => r) ∧
      ∃ a t, ∃ ht : X.M.Arrived X.r d.D.stamp.t y.pilot a t,
        z = ht.touch d.D.A.positive

structure Packet where
  X : d.D.Rig
  on : d.k.on X
  e : X.Notes
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  [ne : Nonempty I]
  w : Bean X.Fingers Unit I
  r : Riff X
  prize : ℝ
  P : ℝ
  spread : ℝ
  M : X.Chord

attribute [instance] Packet.fin Packet.ord Packet.ne

variable {d}
variable [Serre.Available.{0}]

structure Packet.Live (a : d.Packet) (x : h.Blaze) (n : d.Bir)
    (v B : ℝ) : Prop where
  high : v < h.σ * a.prize
  hearth : d.Hearth a.on x.Q a.M a.e B
  works : a.r.Works (d.book n) a.w (fun _ => a.M) (d.H a.X)
  kit : Kit a.r (d.book n) a.w (d.L a.on x.Q) a.e a.P a.spread a.prize
  sell {m : Panes h} (clear : m.Clear) {b : Baste a.I} (sound : b.Sound a.w a.spread)
      {H ε} (pos : 0 < H) (err : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), b.Trial a.w a.P c →
      Serves x a.w d.θ c (d.Aroma a.X m c) b H ε

private lemma serves_aroma
    {X : d.D.Rig} {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    {w : Bean X.Fingers Unit I} {x : h.Blaze} {c b H ε}
    {m : Panes h} {P} (ok : Serves x w d.θ c P b H ε)
    (g : ∀ x z, d.Aroma X m c x z → P x z) :
    Serves x w d.θ c (d.Aroma X m c) b H ε := by
  intro k D E Δ t
  refine ok k D E Δ ⟨t.home,t.sub,fun s hs _ ep => ?_⟩
  filter_upwards [t.flavor s hs _ ep] with y
  rintro ⟨z,p,q⟩; exact ⟨z,g y z p,q⟩

variable {n : d.Bir}

omit [Serre.Available] in
lemma paidCrop {a} (hp : d.Piano n a) : PaidCrop (d.book n) :=
  ⟨hp.detailed,d.k.epoch.paid.dim,fun e => d.k.epoch.paid.gross e.move⟩

omit [Serre.Available] in
private lemma point {X : d.D.Rig} {a} (hp : d.Piano n a)
    {M} (pos : 0 < h.σ * (d.k.crop X).gross M) :
    Nonempty X.farm.special.space.Pt := by
  have ne : Nonempty (d.k.crop X).ι := by
    by_contra! em
    simp [Farm.Crop.gross] at pos
  let z := (d.k.crop X).row ne.some
  have day : X.farm.Day _ := hp.day X
  obtain ⟨pt,-⟩ := day.sees (VDivR.eff_scalar _)
    ((z.center_mem day.good.toRegular (VDivR.eff_scalar _)).mpr (by simp))
  exact ⟨pt⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma leeway {v s m : ℝ} (h : v < s*m) :
    ∃ ε, 0 < ε ∧ v < s * (m-ε) := by
  have c : Continuous fun ε => s * (m-ε) := by fun_prop
  have := (c.tendsto 0).eventually (lt_mem_nhds (by simpa using h))
  exact (eventually_mem_nhdsWithin.and
    (this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))).exists

lemma packet (seller : SellerLaw f l) (kit : KitLaw (h.g.shape h.g.base))
    {c : Census} (fan : c.Fanfare l) (yes : c.accept d.k)
    {a} (hp : d.Piano n a) {x : h.Blaze} (flash : h.Flash x.Q) {v B}
    (hv : v < h.wage x.W) (nv : 0 ≤ v) (hB : 0 < B) :
    ∃ p : d.Packet, p.Live x n v B := by
  obtain ⟨D,b,_,deal,meter,-⟩ := exists_deal l
  obtain ⟨_,on₀⟩ := d.k.nonempty
  obtain ⟨X,-,hx,u',mot⟩ := fan.motet yes on₀ deal x.ss
  obtain ⟨y,wide,pos,exactly,high⟩ := tune mot (d.k.epoch.paid.honest X) hv
  let χ := x.G.hope p y
  let M := Pie.tally u'.horiz χ
  obtain ⟨score,sell⟩ := seller x meter y wide pos
  obtain ⟨I,fin,ord,π,range,hπ,anti⟩ :=
    mot.valid.spin _ (fun _ _ _ _ h => score.strict.monotone h) score.injective.injOn
  have ne : Nonempty I := by
    have := mot.valid.nonempty (point hp (nv.trans_lt high))
    rw [← range] at this
    obtain ⟨_,i,-⟩ := this
    exact ⟨i⟩
  obtain ⟨lace,weave⟩ :=
    mot.valid.weave π (fun _ : Unit => χ) range hπ (fun _ => pos) (fun _ => exactly)
  obtain ⟨w,ins,dim,sings⟩ := hp.perform weave.valid
  obtain ⟨r,works⟩ := sings (h.g.shape h.g.base).valid_principal
  have horiz : lace.horiz = fun _ => M := funext weave.horiz
  rw [horiz] at works
  obtain ⟨η,hη,del⟩ := weave.delivers ins
  obtain ⟨P,hP,s,serve⟩ := sell π anti w ins.toLaw _ d.D.A.positive η hη
  obtain ⟨e,heat⟩ := d.hearth hx flash (stroke mot χ) hB
  obtain ⟨ε,hε,high'⟩ := leeway high
  have k := kit (paidCrop hp) hp.toKlavier ins.toLaw dim works heat.toThermal hP s ε hε
  let j : d.Packet := {
    X := X
    on := hx
    e := e
    I := I
    w := w
    r := r
    prize := (d.k.crop X).gross M - ε
    P := P
    spread := s
    M := M
  }
  refine ⟨j,high',heat,works,k,?_⟩
  intro m clear b sound H ε hH hε
  filter_upwards [serve m clear b sound H hH ε hε] with _ price trial
  refine serves_aroma (price trial) ?_
  rintro _ _ ⟨r,near,hit,y,eq,_,_,ht,rfl⟩
  refine ⟨r,near,hit,fun gauges => ?_⟩
  exact del _ _ (mot.requests d.fits (fun _ => r) y eq ht gauges)

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
