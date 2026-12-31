module

public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Tube
import OAI.NumberTheory.Langlands.LatticeModifications.Net
import OAI.NumberTheory.Langlands.LatticeModifications.Cased
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-!
# Receipts seen at link pressure

When the printer is legitimate, a receipt (at fare q) gives
a tube contained in link pressure at displacement rate j,
in any macro view. The guaranteed tube depth is the relative
contact depth times the fare room.

We give the statement and some geometry of the domain:
Cartesian spots of a good plaint are in the link domain.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter
open scoped Ac
namespace Anchor

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {a : S.QuakeShape}
variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}

def Stage.Vocally [VelocityKit.{0}] (g : Stage R p I) : Prop :=
  ∀ i, ∃ q : Vocalist R p (g.C i), q.vox = g.D i

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Round.vocally [VelocityKit.{0}] {f : Fleet R p}
    (hf : f.Rigorous) (T : f.Round I) : (T.stage S).Vocally := by
  intro i
  obtain ⟨q,e,_⟩ := hf.represented (T.has i)
  exact ⟨q,e⟩

namespace Printer

variable [Serre.Available.{0}] (P : Printer b g r X Y)
variable {U : UFrame I}

def Grills (part : Partition b.x b.z X Y A) (hc : g.Valid r U A) : Prop :=
  ∀ {d : b.Plaint r.v} {Ω}, d.Good U Ω → ∀ {v : Viewport U}, v.Macro →
    let c := g.cap r A
    (∃ rate, (c.sound v).Rate (P.sale part d) rate) ∧
    ∀ {j t h : ℝ}, j < b.j → d.q.Fits j → 0 < t → h ≤ (j-d.q.1-d.q.2)*t →
    ∀ {G}, (c.book hc v).book.surface.Covers G
      (r.inlet A v (r.Home U A) b.x b.z b.w t Ω) (fun _ => j*t) →
    (c.sound v).tube v.W (P.sale part d) h ≤ G

end Printer

def GrillTheorem [VelocityKit.{0}] [Serre.Available.{0}] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {b : Banner l a} {K : LabelKit} {R : RateAtlas K}
    {I : Type} {g : Stage R p I} [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
    [∀ i, Subsingleton (Eval (g.C i))]
    {r : Station I l (fun _ => a)} {X Y A : Badges}
    {P : Printer b g r X Y} {U : UFrame I} [U.CI],
    a.Ordinary → b.Native → g.Vocally → P.Issues U →
    ∀ (part : Partition b.x b.z X Y A) (hc : g.Valid r U A), P.Grills part hc

end Anchor

open Tags.String FieldSetup _root_.Topology

namespace FieldSetup.Scope.Quake.Pair

variable {q : l.Quake} {k n : ℕ} {x : q.Pair}

def Ready (x : q.Pair) (n : ℕ) : Prop :=
  x.Tier n ∧ x.Anchored ((n:ℝ)+1)⁻¹ n

lemma Ready.mono (h : x.Ready k) (e : k ≤ n) : x.Ready n :=
  ⟨h.1.mono e,h.2.mono (inv_anti₀ (by positivity) (by gcongr)) e⟩

private lemma anchored_of_false {d : ℝ} (h : q.shape.Ordinary)
    (c : (x.string false).Anchored d n) : x.Anchored d n := by
  intro s
  have e := ordinary_pair h x s false
  constructor
  · intro i
    have b : i.val < (q.profile false).word.length+1 := by
      rw [← word_length_eq q q s false]
      exact i.isLt
    rw [e.lat i ⟨_,b⟩ rfl]
    exact c.1 _
  · intro i
    rw [e.aux i]
    exact c.2 _

end FieldSetup.Scope.Quake.Pair

lemma Fleck.FirstLight.ready {v : I → Venue l y} {j : ℕ}
    {f : Fleck v j} {x} {U : UFrame I} (h : f.FirstLight U x)
    (nat : S.clock.Native p ((y j).order false) f.blot.w) (ord : (y j).Ordinary)
    {d : ℝ} (hd : 0 < d) :
    ∃ n, ∀ᶠ i in U.f, ∀ z ∈ f.zone i d, z.Ready n := by
  obtain ⟨k,hk⟩ := h.cased nat
  obtain ⟨δ,hδ,near⟩ := h.near
  let w := ((y j).arr false).boxSpeed p f.blot.w
  have speed := ((((y j).arr false).boxSpeed_fast p.2.pos nat).scale hd).toNative
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, e ≤ w i * d :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (speed.pos i))
  obtain ⟨e,we,eδ⟩ := (small.and (Ioc_mem_nhdsGT hδ)).exists
  have := Scope.tilt_separable p
  obtain ⟨n,kn,xn,rn⟩ := ((eventually_ge_atTop k).and ((often_anchor x e).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds eδ.1)))).exists
  use n
  filter_upwards [near,hk] with i hi ki z zi
  refine ⟨(ki d hd z zi).mono kn, ?_⟩
  obtain ⟨u,uc,hu⟩ := hi
  rw [f.zone_of uc] at zi
  have d' : Synch e u (z.string false) := (link_iff.mpr zi.1).mono we
  have du : Synch e x (z.string false) := Synch.trans (hu.mono eδ.2) d'
  apply Scope.Quake.Pair.anchored_of_false ord
  exact (du.anchor_iff.mp xn).mono (by simpa [one_div] using rn) le_rfl

namespace Anchor.Banner

variable {a : S.QuakeShape} {b : Banner l a}
variable {p₀ : Portico S} {Ω : Plaque S}

private lemma link_of {s s' : S.clock.Panel → StringTag p}
    (e : s = s') {c : Option (Days l a s)}
    {x : (⟨a,s⟩ : l.Quake).Pair} {z : (⟨a,s'⟩ : l.Quake).Pair}
    (g : p₀.Inside Ω) {t : ℝ}
    (hx : ∃ y ∈ c, x ∈ (p₀.left b.w).spot y t)
    (hz : ∃ y ∈ move e c, z ∈ (p₀.right b.w).spot y t) :
    ∃ i ∈ Ω, x.Link z b.w t i := by
  subst s'
  obtain ⟨y,rfl,hx,hxu⟩ := hx
  obtain ⟨y',h,hz,hzu⟩ := hz
  have hy : y = y' := Option.some.inj h
  subst y'
  obtain ⟨i,hi,r⟩ := g.rel hxu hzu
  exact ⟨i,hi,Scope.Quake.Pair.link_iff.mpr ⟨r,Contact.trans (Contact.symm hx) hz⟩⟩

variable {r : Station I l (fun _ => a)} {A : Badges}

lemma linked_of (g : p₀.Inside Ω) {i : I} (s : b.Same (r.v i))
    {c : b.Centers r.v} {P : r.poses A i} {t : ℝ}
    (hx : (b.left p₀ c).Zone i t P) (hz : (b.right p₀ c).Zone i t P) :
    P.Linked b.x b.z b.w t Ω := by
  obtain ⟨ex,hx⟩ := hx
  obtain ⟨ez,y,ey,hz⟩ := hz
  have ey' : y ∈ move s (c i) := by
    rw [← b.centerZ_eq _ s]
    exact ey
  exact ⟨ex,ez,link_of (b := b) s g hx ⟨y,ey',hz⟩⟩

namespace Plaint

variable (A) {U : UFrame I}

/-- The rectangle in the target station. -/
def twin (d : b.Plaint r.v) (v : Viewport U) (t : ℝ) :
    Set (Σ i, r.poses A i) :=
  {z | z.2.Inside r.x (r.micro z.1) A ∧
       (b.left d.port d.c).Zone z.1 (v.width z.1 * t) z.2 ∧
       (b.right d.port d.c).Zone z.1 (v.width z.1 * t) z.2}

variable {A} {d : b.Plaint r.v} {v : Viewport U} {t : ℝ}

lemma Good.twin (g : d.Good U Ω) (ord : a.Ordinary) (nat : b.Native)
    (same : ∀ᶠ i in U.f, b.Same (r.v i)) (slots : A.slots = {b.x,b.z})
    (vm : v.Macro) (ht : 0 < t) :
    U.sees (d.twin A v t) ⊆ r.inlet A v (r.Home U A) b.x b.z b.w t Ω := by
  obtain ⟨w,hw,wei⟩ := vm
  obtain ⟨n,hn⟩ := (g.reads.left g.nears).ready nat ord (mul_pos hw ht)
  obtain ⟨m,hm⟩ := (g.reads.right same g.nears).ready nat ord (mul_pos hw ht)
  intro P hP
  have zones : ∀ᶠ z in P.f, z ∈ d.twin A v t := hP
  constructor
  · refine Station.mem_home.mpr ⟨max n m,?_⟩
    filter_upwards [zones,P.tendsto.eventually hn,P.tendsto.eventually hm,
      P.tendsto.eventually wei] with z h x y wz
    have rd : ∀ j, (z.2.pair j).Ready (max n m) := by
      rintro ⟨j,hj⟩
      have dwn := mul_le_mul_of_nonneg_right wz ht.le
      have : j = b.x ∨ j = b.z := by simpa [slots] using hj
      rcases this with rfl|rfl
      · obtain ⟨_,hx⟩ := h.2.1.down nat dwn
        exact (x _ hx).mono (le_max_left ..)
      · obtain ⟨_,hy⟩ := h.2.2.down nat dwn
        exact (y _ hy).mono (le_max_right ..)
    exact ⟨⟨fun j => (rd j).1,h.1⟩,fun j => (rd j).2⟩
  · change ∀ᶠ z in P.f, z.2.Linked b.x b.z b.w (v.width z.1 * t) Ω
    filter_upwards [zones,P.tendsto.eventually same] with z h s
    exact linked_of g.inside s h.2.1 h.2.2

end Plaint
end Anchor.Banner

end OAI.NumberTheory.Langlands.LatticeModifications
