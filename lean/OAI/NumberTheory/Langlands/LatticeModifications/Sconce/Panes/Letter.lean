module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Seller
public import OAI.NumberTheory.Langlands.LatticeModifications.Hopper
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.LatticeModifications.Net
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flurry
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Shift

/-!
# Through the hopper

After changing the marking, a hit on fixed panes occurs in the hopper.
Here we use ordinary shape to prevent any loss on the other side,
even at arbitrarily small depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Panes

open FieldSetup Scope Scope.Quake Wall Filter _root_.Topology Tags.String MGL

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}

private abbrev wire (m : Panes h) (j : Fin m.n) := l.field.radio (m.y j ())

private lemma snip [HaveLocale]
    {m : Panes h} {k : Set (AutoSpace S.n F)}
    (lev : ∀ j, ∀ d ∈ m.U j, d () ∈ k)
    {i} {r : h.q.Pair} {x : h.pose i} (g : NearPair r x)
    {t : ℝ} (hit : m.Hit t r) (le : m.τ * t ≤ 1) :
    ∃ w : l.Window, w.1 = 1 ∧
      let y := h.pair (x.reframe w)
      ∃ j, y.label ∈ k ∧ Synch (m.τ * t) (y.string false) (wire m j) := by
  let := (l.setting Unit).action
  let := l.action
  obtain ⟨j,a,lab,box⟩ := hit
  let w : l.Window := (1,a (),1)
  refine ⟨w,rfl,j,?_,?_⟩
  · change l.view (h.pair x).label w ∈ _
    unfold view
    unfold w
    rw [← g.label,l.geometry_OK.as_smul]
    exact lev _ _ lab
  · refine Synch.trans (y := (r.window w).string false) ?_ ?_
    · have p := (g.sync false).symm.mono le
      exact ⟨fun i => (p.lat i).smul (.refl ..),p.aux⟩
    · have : (m.τ * t) • (m.basin j).w = Shape.Depths.const (m.τ * t) := by
        funext i j
        exact mul_one _
      rw [this] at box
      exact ⟨box.lat (), box.aux ()⟩

variable {m : Panes h}

def Sent (m : Panes h) (n : ℕ) (t : ℝ) : Prop :=
  ∀ {i} {r : h.q.Pair} {x : h.pose i},
    x.Inside h.r.x (h.r.micro i) h.A → NearPair r x → m.Hit t r →
    ∃ w : l.Window, w.1 = 1 ∧ h.r.Hop h.A n (m.τ*t) i (x.reframe w)

lemma Clear.sent [HaveTrajectory] [HaveLocale]
    (ho : (h.y h.j).Ordinary) (hc : m.Clear) :
    ∃ n, ∀ᶠ t in 𝓝[>] (0:ℝ), m.Sent n t := by
  obtain ⟨K,k,H,roof⟩ := hc.roof
  obtain ⟨n₀,lev⟩ := S.levels.exists_superset_of_isCompact (S.roofs.compact k H)
  let tail j : S.Lat0 p := (wire m j).lat (Fin.last _)
  obtain ⟨n₁,t₀,tp,fc⟩ := Flurry.forecast l (h.y h.j) (Set.finite_range tail)
  have a : ∀ᶠ n : ℕ in atTop, ∀ j, (wire m j).Anchored 1 n ∧ (wire m j).Bounded n := by
    let := Scope.tilt_separable p
    refine eventually_all.mpr fun j => (often_anchor ..).and ?_
    obtain ⟨t,h⟩ := (wire m j).exists_bounded
    exact (eventually_ge_atTop t.toNat).mono fun _ hn => h.weaken (by omega)
  obtain ⟨n,lvl,safe,anc⟩ := ((eventually_ge_atTop n₀).and ((eventually_ge_atTop n₁).and a)).exists
  refine ⟨n,?_⟩

  filter_upwards [Ioc_mem_nhdsGT (div_pos (lt_min one_pos tp) hc.pos)] with t ht
  obtain ⟨le,lt⟩ := le_min_iff.mp ((le_div_iff₀' hc.pos).mp ht.2)
  intro i r x inx near hit
  obtain ⟨w,we,j,lab,sy⟩ := snip roof near hit le
  let y := h.pair (x.reframe w)
  have bd s : (y.string s).Anchored (m.τ*t) n ∧ (y.string s).Bounded n := by
    have anchor := sy.anchor_iff.mpr ((anc j).1.mono le le_rfl)
    have bdd := (sy.bounded_iff (mul_pos hc.pos ht.1)).mpr (anc j).2
    have eq := ordinary_pair (q := h.venue i) ho y s false
    have len := word_length_eq (h.venue i) (h.venue i) s false
    refine ⟨⟨fun a => ?_, fun a => ?_⟩,?_⟩
    · rw [eq.lat a (Fin.cast (congrArg Nat.succ len) a) rfl]
      exact anchor.1 _
    · rw [eq.aux]
      exact anchor.2 _
    · rw [Bounded,eq.lat _ (Fin.last _) len]
      exact bdd
  have e (z : h.A.slots) : z = h.seat :=
    Subtype.ext (Finset.mem_singleton.mp (h.slots ▸ z.property))
  refine ⟨w,we,⟨?_,inx⟩,?_,?_⟩
  · intro z
    rw [e z]
    exact ⟨S.levels.subset lvl (lev lab),fun s => (bd s).2⟩
  · intro z s
    rw [e z]
    exact (bd s).1
  · intro z s
    rw [e z]
    refine (fc _ (Set.mem_range_self j) _ lt s (y.site s).plate ?_).mono safe
    rw [Plate.lat,Site.plate,((h.venue i).presents_plate ..).vertex]
    change Coset.Close _ _ ((y.string s).lat _)
    rw [y.lat0_symm]
    exact sy.symm.lat _


variable [Serre.Available.{0}] [ShellAPI] [HaveTrajectory]

lemma Sent.bears {n t} (sent : m.Sent n t)
    {P} {a} {H : ℝ}
    (courier : (h.tone P).Covers a (h.r.hopper u.U h.A n (m.τ*t)) (fun _ => H))
    (s : h.sky) (hs : s ∈ h.home)
    (hit : ∀ᶠ y in s.f, ∃ r : h.q.Pair, NearPair r y.2 ∧ m.Hit t r) :
    (h.tone P).bears a s H := by
  let D : Set (Σ i, h.pose i) := {y | y.2.Inside h.r.x (h.r.micro y.1) h.A ∧
    ∃ r : h.q.Pair, NearPair r y.2 ∧ m.Hit t r}
  obtain ⟨_,stay⟩ := Station.mem_home.mp hs
  have see : s ∈ u.U.sees D := (stay.mono fun y g => g.1.inside).and hit
  refine SaleBook.covers_of_matching courier ?_ s see
  filter_upwards [h.valid.keeps_strict] with i hi y hy
  obtain ⟨inY,r,g,hitY⟩ := hy
  obtain ⟨w,we,hw⟩ := sent inY g hitY
  refine ⟨_,hw,?_,rfl⟩
  have eq : (h.capsule P).cut i (y.reframe w) = (h.capsule P).cut i y :=
    h.r.cut_reframe l.kinematics l.detection we (u.member i).choir P h.A i y hi
  rw [Capsule.book_item,Capsule.book_item,eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Panes
