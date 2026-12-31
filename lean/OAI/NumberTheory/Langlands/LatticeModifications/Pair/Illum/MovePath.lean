module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MovieLaw.Movie
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Visit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pinned
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Panning through walks and the exit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section
open Travel
variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable (f : Starlight) (U : UFrame I) (F : Face) (c : Seal.Mode) (s : ℕ → ℕ)
local notation "D" => bareDepot f.K c
local notation "Y" => f.years I
local notation "O(" m ")" => f.bare U F m c
local notation "V(" m ")" => Lab.Venue.C (Depot.Venue D U Y F m)
local notation "A(" m ")" => StarFinder f U F m c

/-- Visit (`Visit`), at the level of enhanced maps rather than frames. -/
structure Tour (m n : f.records I) (d : V(m) ⟶ V(n)) : Prop where
  src : Daytime f U F m c s
  tgt : Daytime f U F n c s
  seen : ∀ (a : A(m)) (b : A(n))
    (i : O(m).all.Eye) (j : O(n).all.Eye),
    i.w = j.w → (a.focus.gaze i.p).code = d ≫ (b.focus.gaze j.p).code

namespace Tour
variable {f U F c s} {m n k : f.records I}
variable {d : ((bareDepot f.K c).Venue U (f.years I) F m).C ⟶
    ((bareDepot f.K c).Venue U (f.years I) F n).C}
local notation "R" => Tour f U F c s

lemma seq {e : V(n) ⟶ V(k)} (h : R m n d) (l : R n k e) : R m k (d ≫ e) := by
  refine ⟨h.src, l.tgt, ?_⟩
  intro a z i j w
  obtain ⟨b⟩ := h.tgt.find
  have ok : O(n).all.Allows i.w i.fee := ⟨i.ok.live, trivial⟩
  obtain ⟨u, e, _⟩ := (h.tgt.movie b).wide ok
  erw [Category.assoc, h.seen a b i u e.symm, l.seen b z u j (e.trans w)]

lemma back [inst : IsIso d] (h : R m n d) : R n m (inv d) := by
  refine ⟨h.tgt, h.src, fun a b i j w => ?_⟩
  erw [h.seen b a j i w.symm, IsIso.inv_hom_id_assoc]

variable [CoreLaw] [Gear.Gels] [PanLaw] {p : (f.years I).Buttons}
variable (bf : f.W.Inert)
include bf

lemma incl (h : (Y).Incl U p s F m n 1) : R m n ((D).incl U Y F m n) := by
  let r : Crossing f U :=
    ⟨F, m, F, n, p, s, c, _, _, h.src.choose_spec, h.tgt.choose_spec, h.aug, (h.tgt.gate D).admits⟩
  obtain ⟨p, hm⟩ := PanLaw.entry r
  refine ⟨CoreLaw.day bf r.old c, CoreLaw.day bf r.new c, ?_⟩
  intro a b i j w
  obtain ⟨δ, _, _, g, _⟩ := hm a b i j _ w rfl
  have h := g.code
  rw [Gear.seq_code r.through, Crossing.through, Gear.ofMap_code r.go] at h
  exact h

lemma step (h : (D).Step U Y p s F m n k d) : R m n d := by
  have := h.iso
  have v := (incl bf h.left).seq (incl (c := c) bf h.right).back
  rwa [← h.eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at v

variable (l : (bareDepot f.K c).BasicLaw)
include l

lemma refl (h : (Y).Grown U p s F m) : R m m (𝟙 _) := by
  rw [← l.base.enter_id h]
  exact incl bf h.refl

variable [Theme.GrowLaw]
variable {β : TempoBand U} {A : (f.S.theme I).Patch} {G : Face}
variable {i j : (f.S.theme I).Pad U}

lemma walk (h : (Y).Ground β p s A F G) (hi : A.Fits β F G i) (hj : A.Fits β F G j)
    (a : i.tempo ≤ j.tempo) :
    R i.data j.data ((D).walk Y A F G i j) := by
  refine Tram.Road.rec (motive := fun u v e _ => R u.data v.data e)
    (refl := fun hi => refl bf l (h.grown hi))
    (edge := ?_) (symm := ?_) (trans := ?_) ((h.tracks l).road hi hj a)
  · intro _ _ _ t
    rw [← (h.tracks l).edge t]
    exact step bf (h.step l t)
  · intro _ _ _ e _ _ v
    exact v.back (inst := e)
  · exact fun _ _ v w => v.seq w

end Tour

end

open Probe

private lemma gear_ice_strip_code {σ : Type} {d : σ → ℕ} {C : DGCat.{0}} {M : Metal}
    (j : Light C M d) (t) :
    (Gear.strip j t).code = j ≫ (vert _ ((spec ℚ d).corner t)).arr := by
  rw [Gear.strip, Gear.seq_code, Gear.ofMap_code]
  rfl

section
variable [Gear.Gels]
open Lab

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable [Db.Law] [PackLaw] [U.CI]
variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι}
variable {A : Scene L} {m : Seal.Mode}
variable {B : Catalog U L}
variable {G : Graph} {S : I → Graph} {f : G.Map A.seed}
variable {H : Heart} {Z : I → Heart}
variable {E : AF H.C (Heart.step U Z).C}
variable {h : ∀ i, G.Dap (S i)}
variable {R : Roll G (Line ℚ d) H.C}
variable {r : ∀ i, Roll (S i) (Line ℚ d) (Z i).C}
variable {W : ∀ i, Roll G (Line ℚ d) (Z i).C}
variable {y : ∀ i, (S i).Rep (B.C i).Obj}

variable {F : (A.sec m).C ⟶ B.book.C}
variable {j : Light (A.sec m).C H.coin.metal d}
variable {k : ∀ i, Light (B.C i) (Z i).coin.metal d}

/-- Playback (`Playback`), keeping the stack action at enhanced evaluations. -/
private lemma playIce [SealLaw] [PrismLaw] [ComparisonAPI]
    {s : Stencil σ ι} {b n : ℕ}
    (ha : A.Ready) (ab : (A.sec m).P.Bench b) (cover : s.Covers L) (stock : B.Stock n)
    (res : (A.gen m).Resolves f)
    (a : B.Echoes (A.sec m) ((A.gen m).pre f) (fun i => (h i).fill (y i)) F)
    (panes : Fenestration U E h R r W) (high : R.High)
    (u : H.coin.Tails) (c : Currency u (Heart.stepTails U Z) E)
    (s₁ : j.Shines L s (A.sec m).P.price 1)
    (s₂ : Light.Arrayed B k s 1)
    (x₁ : j.Frame (R.post H.coin.up) ((A.gen m).pre f))
    (draw : ∀ i, (k i).Draws ((r i).post (Z i).coin.up) (y i)) (t) :
    ∃ g : B.book.C ⟶ (Heart.stepCoin U Z).metal.C,
      B.bup.Via (Metal.bup U fun i => (Z i).coin.metal) id
        (fun i => (Gear.strip (k i) t).code) g ∧
      (Gear.strip j t).code ≫ c.post = F ≫ g := by
  let Y := Heart.stepCoin U Z
  let K := Light.pack B.bup k
  have spin : Light.Spin B.bup k K := s₂.spin stock.inPrint cover
  have v : Y.Tails := Heart.stepTails ..
  refine ⟨(Gear.strip K t).code, ?_, ?_⟩
  · simp only [gear_ice_strip_code]
    exact spin.atV _

  have p := panes.splice (stack_valid U Z) (Filter.Eventually.of_forall draw)
  obtain ⟨x₂⟩ := p.draws spin a.issues
  have hi : (R.post (us E)).High := fun i => high i
  obtain ⟨_, g⟩ := Gear.Gels.square ha v.metal res (F := F) (Iso.refl _)
    (hi.positive Y) (c.forward x₁) x₂ cover (s₁.post u.metal c.shows)
    ((s₂.shines stock.inPrint).comp (fun _ hw =>
      a.shows ab stock.inPrint.bench hw (.self hw)))
  have e := ((g t).trans (Gear.Gels.tracePost ..)).symm.code
  rw [Gear.seq_code, Gear.ofMap_code, Gear.seq_code (Gear.ofMap F), Gear.ofMap_code F] at e
  exact e

end

namespace Relay
variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}

variable (r : Relay f U)

variable [Gear.Gels] [PanLaw] [CoreLaw] [BareLaw]

lemma peers_agree (bf : f.Bright) (a : r.H) {s : r.home.Scope} (i : s.Eye)
    (j : r.home.all.Eye) (h : i.w = j.w) :
    (a.focus.gaze i.p).code = (a.focus.gaze j.p).code := by
  have k := Tour.refl bf.inert (bareLaw f.K r.c).toBasicLaw r.slow.again.src
  have e := k.seen a a (Objective.Scope.widen s.top i) j h
  erw [Category.id_comp] at e
  exact e

lemma tour [Theme.GrowLaw] (bf : f.Bright) :
    Tour f (Loop.two U) r.F r.c r.s r.slow.n r.fast.n r.walk :=
  Tour.walk bf.inert (bareLaw f.K r.c).toBasicLaw r.ring.twice
    (r.ring.slow_fits r.fits) (r.ring.fast_fits r.fits) (Loop.cross r.fits r.fits)

variable [U.CI] [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
  [Bare.Hand] [EdenLaw] [PackLaw]

omit [PanLaw] [CoreLaw] in
private lemma screen_exit (a : r.H) (b : r.R) (q : r.Truss)
    (c : Currency b.ready.tails (f.vault_tails U) q.E) (t) :
    ∃ g : r.cat.book.C ⟶ (f.vault U).metal.C,
      r.cat.bup.Via (f.bankvault U) id (fun _ => (Gear.strip (r.pier.lamp a) t).code) g ∧
      (Gear.strip (r.stop.lamp b) t).code ≫ c.post = r.exit ≫ g := by
  have y := r.stop.age.choose_spec.prod.valid
  let p := r.choir.panes (a := r.stop.raw) q r.stop.valid
  exact playIce y.ready (y.bench _) r.F.window_covers r.stock
    (r.choir.refuge _).resolves r.emulates p
    (fun i => r.stop.high (r.forget.obj i))
    b.ready.tails c
    (r.stop.shines b) (r.arrayed a)
    ((r.stop.bridge b).fpre r.forget) (fun _ => ⟨r.pier.bridge a⟩) t

/-- At exit, the comparison out to the stack, at any peer in the original venue.
Compare `Relay/Sample`. -/
lemma to_exit (bf : f.Bright) (a : r.H) (b : r.R) {s : r.home.Scope} (i : s.Eye)
    (h : r.F.White i.w) (q : r.Truss) (c : Currency b.ready.tails (f.vault_tails U) q.E) :
    ∃ g : r.cat.book.C ⟶ (f.vault U).metal.C,
      r.cat.bup.Via (f.bankvault U) id (fun _ => (a.focus.gaze i.p).code) g ∧
      (b.focus.gaze (r.stop.eye h).p).code ≫ c.post = r.exit ≫ g := by
  rw [r.peers_agree bf a i _ (r.pier.width h).symm]
  let t := Pier.path r.F r.s i.w
  have i₁ : (Gear.strip (r.pier.lamp a) t).code = (a.focus.gaze (r.pier.eye h).p).code :=
    (Gear.Gels.lampTrace _ _ _ _ _).code
  have i₂ : (Gear.strip (r.stop.lamp b) t).code = (b.focus.gaze (r.stop.eye h).p).code :=
    (Gear.Gels.lampTrace _ _ _ _ _).code
  rw [←i₁, ←i₂]
  exact r.screen_exit a b q c t

end Relay

variable [Gear.Gels] [PanLaw] [CoreLaw] [BareLaw] [Theme.GrowLaw]
  [CanvasLaw] [CastLaw] [Test.RFLaw] [Bare.Hand] [EdenLaw] [PackLaw]

theorem movieLaw : MovieLaw where
  path := by
    intro I _ _ f U _ _ _ _ r bf a b d s i h q c
    refine ⟨r.peers_agree bf a i _ (r.slow.start.width h).symm, ?_⟩
    obtain ⟨k, v, e⟩ := r.to_exit bf a d i h q c
    refine ⟨k, v, ?_⟩
    have t := (r.tour bf).seen b d _ _
      ((r.slow.stop.width h).trans (r.stop.width h).symm)
    erw [t, Category.assoc, Category.assoc, e]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
