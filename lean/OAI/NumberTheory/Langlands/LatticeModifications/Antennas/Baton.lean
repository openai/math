module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stand
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Channel

/-! # Music under a yoke

`music` produces recital(s) with stern carriers on the exact gates.
* `Backed`: yoke matches gate on requested beats (vertices only).
* Pin receptions through exact carrier isos (`Apt`, using `Clear.channel`).
* Translate reception into strict tours through `Fit`, preserving calibration.
* Therefore all requested gate fees are read through the exact carriers.
 -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {α : house x U F m ⟶ house y V F n}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {a : Pole x U F m d s H} {b : Pole y V F n d s H}

section

variable {G : Graph} {u : G.Map (net x U F m)} {r : Signal G (net y V F n)}

/-- Beats authorized by a yoke. -/
inductive Licensed (z : r.Yoke (a.log.pre u) b.log) :
    ∀ (v : (net x U F m).Obj) (w : (net y V F n).Obj),
      (a.rate v.val ≅ b.rate w.val) → Prop where
 | ok (p) (i)
   (h : ∀ᶠ t in atTop, ∀ h k,
     Germs.rep i.hom t = (z.iso p (bundle d t) h k).hom) :
   Licensed z (u.obj p) (r.v p) i

def Backed (z : r.Yoke (a.log.pre u) b.log) (g : Beat a b) : Prop :=
  ∀ v w i, g v.val w.val i → Licensed z v w i

variable {o : Organ (house y V F n) d H}

def Apt (z : r.Yoke (a.log.pre u) b.log)
    (c : r.Carry (((pos x U F m).pre u).post α.h) (pos y V F n))
    (P : Standby o α a) (Q : Standby o (𝟙 _) b) : Prop :=
  ∀ p, (P.pinAt (u.obj p)).Tuned (Q.pinAt (r.v p))
    ((c.iso p).hom ≫ (DMap.objId _ _).inv)
    (fun t h k => o.i.up.map (z.iso p (bundle d t) h k).hom)

lemma apt [PricingAPI] [PrismLaw]
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α)
    (res : (pos x U F m).Resolves u)
    (full : r.Full) (z : r.Yoke (a.log.pre u) b.log)
    (c : r.Carry (((pos x U F m).pre u).post α.h) (pos y V F n))
    (Q : Standby o (𝟙 _) b) :
    ∃ P, Apt z c P Q := by
  obtain ⟨w,hw⟩ : (upper (ι := σ)).Nonempty := ⟨fun _ => Complex.I,fun _ => by simp⟩
  have hz := e.maps (show w ∈ (Lab.orthant σ).tube from hw)
  have g := o.good
  obtain ⟨d⟩ := hx.draw (pa.good g)
  obtain ⟨l,f⟩ := ((pa.glow g e hx).clear g.metal hw hz).channel (v := .id _)
    ((pb.glow g e hy).clear g.metal hw hz) (h hz)
    (Cord.small (hx.cord hz) res) full (z.post o.i.up) c
    (a.seen hx.cast _ d) Q.picture (DMap.hId _) Q.peer
  exact ⟨⟨l,hx.cast,d⟩,f⟩

end

section

section strict

variable {Z : DGCat.{0}} {o : Organ Z d H}
variable {l : Permit (x.machine m)} {w : Permit (y.machine n)}
variable {L : house x U F m ⟶ Z} {R : house y V F n ⟶ Z}
variable {A : Tour o.band L (a.flute l)} {P : Standby o L a}
variable {D : Tour o.band R (b.flute w)} {Q : Standby o R b}

/-- Lift tuned fee observations to a reading. -/
lemma Fit.reads (h : Fit A P) (k : Fit D Q) {v y'}
    {f : A.obj v ⟶ D.obj y'} {g : a.rate v.val ⟶ b.rate y'.val}
    {ν : ∀ t, a.log.live v (bundle d t) → b.log.live y' (bundle d t) →
      (a.log.obj v (bundle d t) ⟶ b.log.obj y' (bundle d t))}
    (p : (P.pinAt v).Tuned (Q.pinAt y') f (fun t i j => o.i.up.map (ν t i j)))
    (e : ∀ᶠ t in atTop, ∀ i j, Germs.rep g t = ν t i j) :
    A.Reads D f g := by
  refine e.mono fun t he i j => ?_
  rw [h,k]
  exact (p t i j).trans (congrArg (fun z => _ ≫ o.i.up.map z) (he i j).symm)

lemma Fit.strict (h : Fit A P) (hl : Honest x U F m l) :
    StrictTour A := by
  refine ⟨@hl,fun e => ?_⟩
  apply h.reads h (ν := fun t _ _ => a.log.stroke e (bundle d t))
    (pin_edge P.peer P.picture e)
  exact (Germs.rep_of _).mono fun t h _ _ => h

end strict

variable {o : Organ (house y V F n) d H} {lic₁ : Permit (x.machine m)} {lic₂ : Permit (y.machine n)}
variable {C : Carriers α} {A : Tour o.band α (a.flute lic₁)}
variable {D : Tour o.band (𝟙 _) (b.flute lic₂)}
variable {P : Standby o α a} {Q : Standby o (𝟙 _) b}
variable {G : Graph} {u : G.Map (net x U F m)} {r : Signal G (net y V F n)}

lemma apt_stern (z : r.Yoke (a.log.pre u) b.log)
    (c : r.Carry (((pos x U F m).pre u).post α.h) (pos y V F n))
    (hc : ∀ p, C _ _ (c.iso p)) (p : Apt z c P Q)
    (l : Honest x U F m lic₁) (l' : Honest y V F n lic₂)
    (h : Fit A P) (k : Fit D Q)
    (g : Beat a b) (e : Backed z g) :
    Stern C A D (g.gate lic₁ lic₂) := by
  refine ⟨h.strict l,k.strict l', fun v w i hi => ?_⟩
  cases e v w i hi with
  | ok j _ hj =>
    exact ⟨_,hc j,h.reads k (ν := fun t h k => (z.iso j _ h k).hom) (p j) hj⟩

lemma Stern.gives_bridge {g : Beat a b}
    (h : Stern C A D (g.gate lic₁ lic₂)) : A.Bridge D (g.gate lic₁ lic₂) :=
  ⟨fun _ _ e he => ⟨_,h.left.reads ⟨e,h.left.legal e he⟩⟩,
   fun _ _ e he => ⟨_,h.right.reads ⟨e,h.right.legal e he⟩⟩,
   fun _ _ _ he => let ⟨_,_,t⟩ := h.fee _ _ _ he; ⟨_,t⟩⟩

end

variable [MintLaw] [PricingAPI] [ScannerLaw]

private lemma seat_right (hy : Powered y V F n) (e : Sunny s) (pb : b.Lit)
    (w : LengthComplete H.C) :
    ∃ o, Nonempty (Standby o (𝟙 _) b) := by
  obtain ⟨i,g⟩ := MintLaw.rich H
  obtain ⟨j,t,⟨p⟩⟩ := pb.headset hy e g.toGood
  exact ⟨⟨i,j,w,g.toGood,t⟩,
    ⟨⟨fun _ => Functor.isoWhiskerRight (DMap.hId _) _ ≪≫ p.peer _,p.cast,p.draw⟩⟩⟩

variable [PrismLaw]
variable {G : Graph} {u : G.Map (net x U F m)} {r : Signal G (net y V F n)} {C : Carriers α} {g : Beat a b}

theorem music
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α) (w : LengthComplete H.C)
    (res : (pos x U F m).Resolves u)
    (full : r.Full) (z : r.Yoke (a.log.pre u) b.log)
    (c : r.Carry (((pos x U F m).pre u).post α.h) (pos y V F n))
    (hc : ∀ p, C _ _ (c.iso p))
    (hg : Backed z g) :
    Music α C g := by
  intro a' b' ha hb
  obtain ⟨o,⟨Q⟩⟩ := seat_right hy e pb w
  obtain ⟨P,p⟩ := apt e hx hy pa pb h res full z c Q
  obtain ⟨A,k⟩ := perform (o := a') hx pa e P
  obtain ⟨D,l⟩ := perform (o := b') hy pb e Q
  have v := apt_stern z c hc p ha hb k l g hg
  exact ⟨⟨o,A,D,v.gives_bridge⟩,v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
