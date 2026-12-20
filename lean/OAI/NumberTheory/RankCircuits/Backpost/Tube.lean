/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Solo
public import OAI.NumberTheory.RankCircuits.Backpost.Track

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Dynamo

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}
namespace Track

variable (t : Track V W)

def tariff : Tariff V where
  rate x c := ∃ y, t.Ticket x y c
  nonneg h := h.choose_spec.nonneg
  zero := ⟨_,t.zero⟩
  shift h a := ⟨_,t.shift h.choose_spec a⟩
  seg h k _ p q := by
    obtain ⟨b,l,m⟩ := h.choose_spec.seg k.choose_spec p q
    exact ⟨b,⟨_,l⟩,m⟩
  sort h k := by
    obtain ⟨b,e,l,r,m⟩ := t.sort h.choose_spec k.choose_spec
    exact ⟨b,e,⟨_,l⟩,⟨_,r⟩,m⟩

/-- Optimal ticket with input x. -/
structure Best (x u : V.Pt) (y : W.Pt) (c : g.R) : Prop where
  ticket : t.Ticket u y c
  le {v z a} : t.Ticket v z a → c + u.d x ^ 2/2 ≤ a + v.d x ^ 2/2

namespace Best

variable {t} {x u : V.Pt} {y : W.Pt} {c : g.R} (h : t.Best x u y c)
include h

theorem best : t.tariff.Best .unary (fun _ => x) u c :=
  ⟨⟨_,h.ticket⟩,fun k => by simpa using h.le k.choose_spec⟩

theorem unique {u' y' c'} (k : t.Best x u' y' c') : u = u' ∧ y = y' ∧ c = c' :=
  let ⟨a,b⟩ := h.best.unique k.best
  ⟨a,(h.ticket.eq_iff k.ticket).mp a,b⟩

end Best

/-- Optimization over legal families. No legality predicate on the track relation itself. -/
def Runs {I : NSA.Obj} {v : I → A.Obj} {w : I → B.Obj}
    (f : ∀ i, Track (v i) (w i)) (x : ∀ i, (v i).Pt) :=
  ∃ (u : ∀ i, (v i).Pt) (y : ∀ i, (w i).Pt) (c : I → g.R),
    Legal u ∧ Legal y ∧ Legal c ∧ ∀ i, (f i).Best (x i) (u i) (y i) (c i)

def Open := ∀ (I : Probe) (x : I → V.Pt), Legal x → Runs (fun _ => t) x

theorem Open.exists_best {t : Track V W} (h : t.Open) (x : V.Pt) : ∃ u y c, t.Best x u y c := by
  let I : Probe := .solo
  obtain ⟨_,_,_,_,_,_,k⟩ := h I (fun _ : I => x) (by legal)
  exact ⟨_,_,_,k (std .unit)⟩

/-- Optimal cost preserves penalty plots. -/
def Pays {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → B.Obj}
    (f : ∀ i, Track (v i) (w i)) (x : ∀ i, (v i).Pt) :=
  ∀ (u : ∀ i, (v i).Pt) (y : ∀ i, (w i).Pt) (c : I → g.R),
    (∀ i, (f i).Best (x i) (u i) (y i) (c i)) →
    Penalty (fun i => c i + (u i).d (x i)^2/2)

def Ready := ∀ (I : NSA.Obj.{3}) (x : I → V.Pt), Richly x → Pays (fun _ => t) x

end Track

/-- Track open both ways. -/
structure Tube (V : A.Obj) (W : B.Obj) extends Track V W where
  forward : toTrack.Open
  backward : toTrack.symm.Open
  pays : toTrack.Ready
  pays' : toTrack.symm.Ready

namespace Tube
variable (t : Tube V W)

def symm : Tube W V := ⟨t.toTrack.symm,t.backward,t.forward,t.pays',t.pays⟩

@[simp] theorem symm_symm : t.symm.symm = t := rfl

theorem exists_issue (x : V.Pt) :
    ∃ r : V.Pt × W.Pt × g.R, t.Best x r.1 r.2.1 r.2.2 :=
  let ⟨_,_,_,h⟩ := t.forward.exists_best x; ⟨(_,_,_),h⟩

/-- Optimal ticket, as data. -/
def issue (x : V.Pt) := (t.exists_issue x).choose

theorem issue_best (x : V.Pt) : t.Best x (t.issue x).1 (t.issue x).2.1 (t.issue x).2.2 :=
  (t.exists_issue x).choose_spec

/-- Tube legality through optimal maps both ways. -/
def logSpace (A B : Arena g) :=
  (A.ptSpace.hom (A.ptSpace.prod (B.ptSpace.prod (Space.witness (internalSpace Dyn.{0}))))).prod
  (gates (fun p : Σ V : A.Obj, Σ W : B.Obj, Tube V W => p.1) (penaltyClub g) (fun p x =>
    (p.2.2.issue x).2.2 + (p.2.2.issue x).1.d x ^ 2/2))

def space (A B : Arena g) := (logSpace A B).prod (logSpace B A)

instance : Law (Tube V W) (space A B) where
  code t := ((Law.code t.issue, ⟨_,_,t⟩), (Law.code t.symm.issue, ⟨_,_,t.symm⟩))

@[legal] theorem legal_issue : Legal (@issue _ A B) := by
  legal_intro I v _lv w _lw t ht
  exact ht.1.1

@[legal] theorem legal_symm : Legal (@symm _ A B) := by
  legal_intro I v _lv w _lw t ht
  exact ⟨ht.2,ht.1⟩

/-- To check a plot of tubes, test runs both ways. -/
theorem plot {I : Probe} {v : I → A.Obj} {w : I → B.Obj}
    (f : ∀ i, Tube (v i) (w i))
    (go : ∀ (J : Probe) (r : J ⟶ᵢ I) (x : ∀ j, (v (r j)).Pt), Legal x →
      Track.Runs (fun j => (f (r j)).toTrack) x)
    (back : ∀ (J : Probe) (r : J ⟶ᵢ I) (y : ∀ j, (w (r j)).Pt), Legal y →
      Track.Runs (fun j => (f (r j)).symm.toTrack) y)
    (gp : ∀ (J : NSA.Obj.{3}) (r : J ⟶ᵢ I) (x : ∀ j, (v (r j)).Pt), Richly x →
      Track.Pays (fun j => (f (r j)).toTrack) x)
    (bp : ∀ (J : NSA.Obj.{3}) (r : J ⟶ᵢ I) (y : ∀ j, (w (r j)).Pt), Richly y →
      Track.Pays (fun j => (f (r j)).symm.toTrack) y) : Plot f := by
  have p {A B : Arena g} {v : I → A.Obj} {w : I → B.Obj} (f : ∀ i, Tube (v i) (w i))
      (go : ∀ (J : Probe) (r : J ⟶ᵢ I) (x : ∀ j, (v (r j)).Pt), Legal x →
        Track.Runs (fun j => (f (r j)).toTrack) x) : Plot (fun i => (f i).issue) := by
    refine plot_fun fun J r x hx => ?_
    obtain ⟨u,y,c,lu,ly,lc,k⟩ := go J r x hx.asLegal
    rw [show (fun j => (f (r j)).issue (x j)) = (fun j => (u j,y j,c j)) from funext fun j =>
      let e := ((f (r j)).issue_best _).unique (k j); Prod.ext e.1 (Prod.ext e.2.1 e.2.2)]
    legal
  refine ⟨⟨p f go, ?_⟩, ⟨p (fun i => (f i).symm) back, ?_⟩⟩
  · rintro J _ ⟨r,rfl⟩ x hx
    exact gp J r x hx _ _ _ (fun j => (f (r j)).issue_best _)
  · rintro J _ ⟨r,rfl⟩ x hx
    exact bp J r x hx _ _ _ (fun j => (f (r j)).symm.issue_best _)

instance : AllLegal (Tube V W) :=
  ⟨fun t _ => plot (fun _ => t) (fun J _ => t.forward J) (fun J _ => t.backward J)
    (fun J _ => t.pays J) (fun J _ => t.pays' J)⟩

def envelope : Envelope V where
  P x := (t.issue x).1
  rent x := (t.issue x).2.2
  lp := by legal
  lr := by legal
  penalty J x hx := t.pays J x hx _ _ _ (fun _ => t.issue_best _)
  rep := ⟨t.tariff,fun x => (t.issue_best x).best⟩

def ship (x : V.Pt) := (t.issue x).2.1

@[legal] theorem legal_envelope : Legal (@envelope _ A B) := by
  legal_intro I v hv w hw t ht
  apply Envelope.plot hv <;> dsimp only [envelope]
  · legal
  · legal
  · intro J r; exact ht.1.2 J r (by is_internal)

@[legal] theorem legal_ship : Legal (@ship _ A B) := by unfold ship; legal


variable (x z : V.Pt)

theorem best : t.Best x (t.envelope.P x) (t.ship x) (t.envelope.rent x) :=
  t.issue_best x

theorem ticket : t.Ticket (t.envelope.P x) (t.ship x) (t.envelope.rent x) :=
  (t.best x).ticket

theorem gap {u y c} (h : t.Ticket u y c) :
    t.envelope.D x + (t.envelope.P x).d u ^ 2/2 ≤ c + u.d x ^ 2/2 := by
  rw [t.envelope.D_eq]
  simpa using (t.best x).best.gap ⟨_,h⟩

theorem D_le {y c} (h : t.Ticket x y c) : t.envelope.D x ≤ c := by
  have := t.gap x h
  rw [x.d_self] at this; cash

theorem link_iff (y) : t.Link x y ↔ t.envelope.D x = 0 ∧ t.ship x = y := by
  have k (e : t.envelope.D x = 0) : t.Link x (t.ship x) := by
    have f := t.envelope.fixed_of_zero x e
    have r : t.envelope.rent x = 0 := by cash [t.envelope.D_eq x]
    simpa only [f,r] using t.ticket x
  constructor
  · intro h
    have e := le_antisymm (t.D_le x h) (t.envelope.D.nonneg _)
    exact ⟨e,(k e).unique h⟩
  · rintro ⟨e,rfl⟩
    exact k e

theorem link (e : t.envelope.D x = 0) : t.Link x (t.ship x) :=
  (t.link_iff ..).mpr ⟨e,rfl⟩

@[simp] theorem ship_const (a) : t.ship (V.const a) = W.const a :=
  ((t.link_iff ..).mp (t.const a)).2

@[simp] theorem ship_zero : t.ship 0 = 0 := t.ship_const 0

@[simp] theorem ship_shift (a) : t.ship (x.shift a) = (t.ship x).shift a :=
  ((t.ticket _).eq_iff ((t.ticket x).shift a)).mp (t.envelope.P_shift x a)

theorem ship_mono : Monotone t.ship :=
  fun _ _ h => ((t.ticket _).le_iff (t.ticket _)).mp (t.envelope.mono h)

@[simp] theorem ship_tr : (t.ship x).tr = x.tr := by rw [← (t.ticket x).tr,t.envelope.tr]

theorem ship_box {x : V.Pt} {a} (h : x.box a) : (t.ship x).box a :=
  ((t.ticket x).box_iff _).mp (t.envelope.box h)

theorem ship_d : (t.ship x).d (t.ship z) ≤ x.d z := by
  rw [← (t.ticket x).d (t.ticket z)]
  exact t.envelope.d ..

theorem ship_owe (a) : (t.ship x).owe (t.ship z) a ≤ x.owe z a := by
  rw [← (t.ticket x).owe (t.ticket z)]
  exact t.envelope.owe ..

theorem ship_tail (a) : (t.ship x).tail (t.ship z) a ≤ x.tail z a := by
  rw [← (t.ticket x).tail (t.ticket z)]
  exact t.envelope.tail ..

theorem ship_d₁ : (t.ship x).d₁ (t.ship z) ≤ x.d₁ z := by
  rw [← (t.ticket x).d₁ (t.ticket z)]
  exact t.envelope.d₁ ..

end Tube
end OAI.NumberTheory.RankCircuits.Arena
