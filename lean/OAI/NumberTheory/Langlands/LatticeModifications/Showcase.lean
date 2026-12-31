module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Stool.Wood
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.Fr.FramedAPI

import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFire
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares

/-!
# Show at marked seats

Window invariance for screens. Transfer `Hot` using the trajectory
change of window, then invariance of detectors using song rigidity.
We take a possibly higher agency cutoff, to ensure messages are valid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup EN Rates Supply _root_.Filter Tori MGL

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} [HaveLocale]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {f : Face}

omit [HaveLocale] in
private lemma shoe {q : l.Quake} {s} (x : q.Site s) (g) :
    x.offset g = x.window (g,1,1) := by
  apply Scope.Quake.Site.ext
  · simp [Scope.Quake.Site.window, Scope.Quake.Site.offset]
  · exact (l.viewArch _ _).symm

private lemma back (δ : l.Detection) {t : Terrain l y} {c c' : t.Center f}
    (w : l.Window) (hw : w.1 = 1) (h : ∀ s, c' s = (c s).window w)
    (r : Trigger S f) (b) :
    (r.path c' b).Fully (r.path c b) 1 := by
  have e : (r.site c').window w⁻¹ = r.site c := by
    rw [Trigger.site, Trigger.site, h, shoe, shoe]
    change (((((c _).site _).window w).window (r.offset,1,1)).window w⁻¹) = _
    have : w * ((r.offset,1,1) * w⁻¹) = (r.offset,1,1) := by ext <;> simp [hw]
    rw [← Scope.Quake.Site.window_mul, ← Scope.Quake.Site.window_mul, this]
  have k := δ.window (r.site c') w⁻¹ (r.dial t) b r.shift
  rw [e] at k
  simp only [Prod.fst_inv, hw, inv_one, map_one] at k
  exact k


variable [ShellAPI] {R : Reel S.clock}

private lemma fresh (δ : l.Detection) [Fr.DegreeAPI p] {t : Terrain l y}
    {c c' : t.Center f} (w : l.Window) (hw : w.1 = 1) (h : ∀ s, c' s = (c s).window w)
    {K : LabelKit} {A : RateAtlas K} {G : Geo K} {Q : Choir A G p} (q : Q.Valid)
    (n : NetCmd S f R) (g : R.Groups) (a : g.Color)
    {b : Band S.chassis R} {m cap L} (e : b.Ready m cap L) (u : n.Hot g a c' L) :
    n.Hot g a c L ∧ n.net b Q g a c' = n.net b Q g a c := by
  have bx (i) (j : R.Slot) : (n.film c' i j).Fully (n.film c i j) 1 :=
    back δ w hw h (n.trig i j) _
  have ht : n.Hot g a c L :=
    fun i j => (bx i j.val).hot ((n.trig i j.val).step c _) (u i j)
  refine ⟨ht,?_⟩
  unfold NetCmd.net
  refine congrArg (fun r => Net.mk n.Idx r n.loss) ?_
  funext i
  unfold Band.echo
  apply congrArg
  funext j
  unfold Band.note
  rw [q.sing_eq _ (e.ripe j.val).valid (u i j).1 (ht i j).1 (bx i j.val)]

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {o : Outpost B} {l₀ : S.Scope o.p} {W : WireSys B.N} {t : Tuner}
  {x : Mission W o l₀ y}

variable [∀ p : Nat.Primes, Fr.DegreeAPI p.val]

private lemma Mission.Reads.change (δ : l₀.Detection) (q : o.choir.Valid)
    {c c' : x.Seat f}
    (w : l₀.Window) (hw : w.1 = 1) (h : ∀ i s, c' i s = (c i s).window w)
    {b : Band S.chassis R} {g : R.Groups} {m} {z : Stock m}
    {M : b.Layout B.rates g z} {cap L} {a : M.Prep o.vox} {k n p}
    (e : b.Ready m cap L) (u : x.Reads c b cap L a k n p) :
    x.Reads c' b cap L a k n p where
  receives := u.receives
  encloses := by
    filter_upwards [u.encloses] with i hi j hj
    obtain ⟨h',r⟩ := fresh δ w hw (h i) q _ _ _ e hj
    rw [r]
    exact hi j h'

namespace Camp

variable [AgencyAPI] {I J : Type} {X : I → WireSys B.N}
    {r : Camp S X J} {U : UFrame I}
    {ban : Finset Nat.Primes} {M : S.Maple J}
    {L : ∀ i, Cafe.Lobby S B (X i) f t}

private lemma seated (δ : r.l.Detection) (q : r.o.choir.Valid)
    (h : Cafe.Hears r U ban M L)
    (s : I → Stool r.l) (x : I → S.Ink)
    (hx : ∀ᶠ i in U.f,
      S.Writable ban (x i) ∧ (s i).ink = diag (r.rig.multiplier M i) * x i)
    (A) :
    r.Seated U A s (fun i => (L i (x i) A).toBroadcast) := by
  let v : Fleet B.rates r.o.p := {
    tuner := t
    lam _ := 1
    lam_pos _ := one_pos
    lam_bdd := ⟨_,one_pos,by simp⟩
    has _ := False
  }
  have g : v.Rigorous := ⟨fun h => False.elim h,fun h => False.elim h⟩
  obtain ⟨C,hC⟩ := eventually_atTop.mp (eventually_comap.mp (g.priceLaw.raw S.chassis))
  obtain ⟨H,hH⟩ := eventually_atTop.mp (g.priceLaw.heat S.chassis)
  obtain ⟨D,hD⟩ := h
  refine ⟨max (max D C) H,?_⟩
  filter_upwards [hx,hD] with i hi h
  let c : (r.run i).Seat f :=
    (r.run i).center r.ready (r.rig.label M i (x i)) A
  have hs : ∀ j k, r.seats A s i j k = (c j k).window (s i).window := by
    intro j k
    unfold seats Stool.sit
    rw [hi.2]
    rfl
  have l := (h _ hi.1 A).screen
  refine ⟨l.valid,l.tuner,?_,?_⟩
  · intro m z R k a lb fits
    rw [max_le_iff,max_le_iff] at lb
    obtain ⟨M,j,t,f⟩ := l.raw lb.1.1 fits
    refine ⟨M,j,t,fun n => (f n).imp fun _ u => ?_⟩
    exact u.change δ q _ (s i).fixed hs ((hC _ lb.1.2 m rfl).ready fits)
  · intro a k lb fits
    rw [max_le_iff,max_le_iff] at lb
    obtain ⟨M,j,t,f⟩ := l.heat lb.1.1 fits
    refine ⟨M,j,t,fun n => (f n).imp fun _ u => ?_⟩
    exact u.change δ q _ (s i).fixed hs ((hH _ lb.2).ready fits)

end Camp

theorem cafePlayhouse [Fit] [AgencyAPI]
    (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (h : ∀ o l, good o l → l.Detection ∧ o.choir.Valid) :
    Cafe.Playhouse S B good where
  carve _ d z _ R A n e hr := Stool.carve z R A n e d hr
  carved {I J X p U b M f t L s} g hears hs A := by
    refine Camp.seated (h _ _ g).1 (h _ _ g).2 hears s _ ?_ A
    filter_upwards [hs] with i hi
    refine ⟨fun v _ => ?_, by rw [mul_inv_cancel_left]⟩
    rw [map_mul, map_inv, eval_diag]
    exact diag.range.mul_mem (diag.range.inv_mem ⟨_,rfl⟩) (hi v (by simp))
  twinsAt {I J X p q U b M f t L} gp gq hp hq share d z z' r R A A' eq hr := by
    obtain ⟨d',δ,s,s',x,t,e⟩ := Stool.pair share d z z' R A A' p.ready q.ready hr
    refine ⟨d',δ,s,s',_,t,
      Camp.seated (h _ _ gp).1 (h _ _ gp).2 hp s x
        (e.mono fun _ e => ⟨e.1.1,e.1.2.1⟩) A,
      ?_,e.mono fun _ e => e.2⟩
    simp_rw [eq]
    exact Camp.seated (h _ _ gq).1 (h _ _ gq).2 hq s' x
      (e.mono fun _ e => ⟨e.1.1,e.1.2.2⟩) A'

end OAI.NumberTheory.Langlands.LatticeModifications
